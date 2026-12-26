import fn.BZ2_bzDecompress.CountParser
import fn.BZ2_decompress.Spec

/-!
# `BZ2_bzDecompress`: how often the loop runs

The loop of `BZ2_bzDecompress` (`bzlib.c:817-853`) is the Oracle's `Decompress.loop`. This module
is about that loop and a counter; no memory and no lifted code. `pass` is one pass of the loop
(`loop_succ`), and `Passes k` is `k` passes that each go on.

* **A block takes input** (`CountParser.lean`): `parser_block_80`, a call of the parser from
  `blkhdr1` that ends with a block takes at least 80 bits; `parser_bits_le`, no call gives bits
  back. Only the first call of the parser in a `BZ2_bzDecompress` call can be from another label:
  `passes_parsing_blkhdr1`.
* **The fuel is enough**: `passBound s` falls on every pass that goes on (`pass_bound`) and is
  below `stepAt`'s fuel at the start (`passBound_start`), for any parser state with fewer than 80
  bits in its buffer (the invariant of the parser has fewer than 32, `passBound_start_of_inv`).
  So every configuration a call reaches has fuel left (`stepAt_never_out`); `loop_induction` is
  the induction over the passes.
* **`currBlockNo` stays small** (`decompress.c:237`): `Room n s`, with `n` the value of
  `currBlockNo`, is kept by every pass (`room_next`, `room_passes`) and gives, before each call
  of the parser, what `BZ2_decompress`'s `Spec` asks (`room_spec`, `spec_before_each_call`).
  `tick` is what one pass does to `currBlockNo`, as `CallPost` says it
  (`tick_needInput`, `tick_block`, `tick_streamEnd`). After the call, `credit` has gone up by at
  most 8 per byte consumed (`stepAt_credit`), which gives `Room` for the next call
  (`room_of_credit`); a first call has it for any `avail_in` below `2^32` (`room_init`).
  `loop_last` says that `stepTick` is the `currBlockNo` carried through `Passes` to the last pass.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Bridge.Fn.BZ2_decompress (idx bump Inv)
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)

/-! ## One pass -/

/-- One pass of the `while (True)` of `BZ2_bzDecompress` (`bzlib.c:817-853`): on the left the
call's result, if the pass ends the call; on the right the state, the room and the bytes reported
for the next pass. -/
def pass (s : Decompress.State) (avail : Nat) (produced : ByteArray) :
    (Status × Decompress.State × ByteArray) ⊕ (Decompress.State × Nat × ByteArray) :=
  match s.stage with
  | .halted status => .inl (status, s, produced)
  | .idle => .inl (.sequenceError, s, produced)
  | .output =>
    let r := Output.run s.parser.small s.out avail
    let produced := produced ++ r.bytes
    let s := { s with out := r.state }
    if r.corrupt then .inl (.dataError, s.halt .dataError, produced)
    else if r.state.finished then
      let crc := Crc.finalise r.state.crc
      if crc != r.state.storedCrc then .inl (.dataError, s.halt .dataError, produced)
      else
        .inr
          ({ s with
              stage := .parsing, combinedCrc := Crc.combine s.combinedCrc crc,
              parser := { s.parser with pc := .blkhdr1 } }, r.avail, produced)
    else .inl (.ok, s, produced)
  | .parsing =>
    let p := Parser.run s.parser
    let s := { s with parser := p.2 }
    match p.1 with
    | .needInput => .inl (.ok, s, produced)
    | .block o => .inr ({ s with stage := .output, out := o }, avail, produced)
    | .streamEnd =>
      let s := { s with stage := .idle }
      if s.combinedCrc != s.parser.storedCombinedCRC then .inl (.dataError, s, produced)
      else .inl (.streamEnd, s, produced)
    | .dataError => .inl (.dataError, s.halt .dataError, produced)
    | .dataErrorMagic => .inl (.dataErrorMagic, s.halt .dataErrorMagic, produced)
    | .memError => .inl (.memError, s.halt .memError, produced)

/-- `loop` is `pass`, again and again. -/
theorem loop_succ (fuel : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray) :
    loop (fuel + 1) s avail produced =
      match pass s avail produced with
      | .inl r => r
      | .inr x => loop fuel x.1 x.2.1 x.2.2 := by
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage
  case parsing =>
    simp only [loop, pass]
    rcases Parser.run parser with ⟨ret, p⟩
    cases ret <;> try rfl
    simp only
    split <;> rfl
  case output =>
    simp only [loop, pass]
    split
    · rfl
    split
    · split <;> rfl
    · rfl
  case idle => rfl
  case halted => rfl

/-- The two passes that go on: a block written out, with the parser then at `blkhdr1`, or a block
parsed. -/
theorem pass_next {s : Decompress.State} {avail : Nat} {produced : ByteArray}
    {x : Decompress.State × Nat × ByteArray} (h : pass s avail produced = .inr x) :
    (s.stage = .output ∧ x.1.stage = .parsing ∧ x.1.parser = { s.parser with pc := .blkhdr1 }) ∨
    (s.stage = .parsing ∧ x.1.stage = .output ∧ x.1.parser = (Parser.run s.parser).2 ∧
      ∃ o, (Parser.run s.parser).1 = .block o) := by
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage
  case parsing =>
    simp only [pass] at h
    rcases hr : Parser.run parser with ⟨ret, p⟩
    rw [hr] at h
    cases ret <;> simp only at h
    case block o =>
      cases h
      exact Or.inr ⟨rfl, rfl, rfl, o, rfl⟩
    case streamEnd => split at h <;> cases h
    all_goals cases h
  case output =>
    simp only [pass] at h
    split at h
    · cases h
    split at h
    · split at h <;> cases h
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases h
  case idle => cases h
  case halted => cases h

/-! ## The fuel -/

/-- A bound on the passes still to come that go on: two for each block the bits there are can
hold, one more for a block that is being written out, and two more if the parser is inside a
block already. -/
def passBound (s : Decompress.State) : Nat :=
  match s.stage with
  | .output => 2 * (bits s.parser / 80) + 2
  | .parsing => 2 * (bits s.parser / 80) + if s.parser.pc = .blkhdr1 then 1 else 3
  | .idle => 0
  | .halted _ => 0

/-- **The measure falls on every pass that goes on.** -/
theorem pass_bound {s : Decompress.State} {avail : Nat} {produced : ByteArray}
    {x : Decompress.State × Nat × ByteArray} (h : pass s avail produced = .inr x) :
    passBound x.1 < passBound s := by
  rcases pass_next h with ⟨hs, hx, hp⟩ | ⟨hs, hx, hp, o, ho⟩
  · have hb : bits x.1.parser = bits s.parser := by rw [hp]; rfl
    have hpc : x.1.parser.pc = .blkhdr1 := by rw [hp]
    simp only [passBound, hs, hx, hb, hpc, ↓reduceIte]
    omega
  · have run : Parser.run s.parser = (.block o, x.1.parser) := by rw [hp, ← ho]
    have le := parser_bits_le run
    simp only [passBound, hs, hx]
    split
    · rename_i hpc
      have := parser_block_80 hpc run
      omega
    · omega

/-- With more fuel than the measure, more fuel changes nothing. -/
theorem loop_fuel : ∀ (f f' : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray),
    passBound s < f → passBound s < f' → loop f s avail produced = loop f' s avail produced
  | 0, _, _, _, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, _, _, _, h => absurd h (by omega)
  | f + 1, f' + 1, s, avail, produced, h, h' => by
    rw [loop_succ, loop_succ]
    rcases hp : pass s avail produced with r | x
    · rfl
    · have := pass_bound hp
      exact loop_fuel f f' _ _ _ (by omega) (by omega)

/-- The state `stepAt` hands to `loop`: the call's input and allocator in the parser. -/
def startCall (s : Decompress.State) (buf : ByteArray) (start avail : Nat) (a : Alloc) :
    Decompress.State :=
  { s with
    parser :=
      { s.parser with
        inp := buf, pos := start, inEnd := min (start + avail) buf.size, alloc := a } }

/-- The fuel `stepAt` gives `loop`. -/
def stepFuel (buf : ByteArray) (start avail : Nat) : Nat :=
  2 * (min (start + avail) buf.size - start) + 4

/-- `stepAt` on a state that has not halted is `loop` on `startCall`, with `stepFuel`. -/
theorem stepAt_eq {s : Decompress.State} (hs : ∀ status, s.stage ≠ .halted status)
    (buf : ByteArray) (start avail availOut : Nat) (a : Alloc) :
    stepAt s buf start avail availOut a =
      (let r := loop (stepFuel buf start avail) (startCall s buf start avail a) availOut
          ByteArray.empty
       ({ status := r.1, consumed := r.2.1.parser.pos - start, produced := r.2.2,
          allocs := r.2.1.parser.alloc.live },
        { r.2.1 with
          parser :=
            { r.2.1.parser with inp := ByteArray.empty, pos := 0, inEnd := 0, alloc := {} } },
        r.2.1.parser.alloc)) := by
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage
  case halted status => exact absurd rfl (hs status)
  all_goals rfl

/-- **At the start of a call the measure is below the fuel.** -/
theorem passBound_start {s : Decompress.State} (h : s.parser.bsLive < 80) (buf : ByteArray)
    (start avail : Nat) (a : Alloc) :
    passBound (startCall s buf start avail a) < stepFuel buf start avail := by
  have hb : bits (startCall s buf start avail a).parser =
      s.parser.bsLive + 8 * (min (start + avail) buf.size - start) := rfl
  unfold passBound stepFuel
  split
  · rw [hb]; omega
  · rw [hb]; split <;> omega
  · omega
  · omega

/-- The same from the parser's invariant, at whatever label it holds. -/
theorem passBound_start_of_inv {s : Decompress.State} {pc : Pc}
    (h : Inv pc s.parser) (buf : ByteArray) (start avail : Nat) (a : Alloc) :
    passBound (startCall s buf start avail a) < stepFuel buf start avail :=
  passBound_start (by have := h.bsLive; omega) buf start avail a

/-! ## `currBlockNo` -/

/-- What a pass does to `s->currBlockNo`, which is `n` before it: a call of the parser adds
`bump` (`fn/BZ2_decompress/Run.lean`; `decompress.c:237`). -/
def tick (n : BitVec 32) (s : Decompress.State) : BitVec 32 :=
  match s.stage with
  | .parsing => n + bump s.parser.pc (Parser.run s.parser).2.pc
  | _ => n

/-- `tick` as `CallPost`'s `needInput` case says it. -/
theorem tick_needInput (n : BitVec 32) {s : Decompress.State} (h : s.stage = .parsing) :
    tick n s = n + bump s.parser.pc (Parser.run s.parser).2.pc := by
  simp only [tick, h]

/-- `tick` as `CallPost`'s `block` case says it. -/
theorem tick_block (n : BitVec 32) {s : Decompress.State} (h : s.stage = .parsing)
    {o : Output.State} (ho : (Parser.run s.parser).1 = .block o) :
    tick n s = n + bump s.parser.pc .mtf1 := by
  have run : Parser.run s.parser = (.block o, (Parser.run s.parser).2) := by rw [← ho]
  have hpc := parser_block_pc run
  have h26 : idx Pc.mtf1 = 26 := rfl
  have : bump s.parser.pc (Parser.run s.parser).2.pc = bump s.parser.pc .mtf1 := by
    rw [bump_eq, bump_eq]
    unfold bumpN
    congr 1
    refine if_congr ?_ rfl rfl
    omega
  rw [tick_needInput n h, this]

/-- `tick` as `CallPost`'s `streamEnd` case says it: unchanged. -/
theorem tick_streamEnd (n : BitVec 32) {s : Decompress.State} (h : s.stage = .parsing)
    (ho : (Parser.run s.parser).1 = .streamEnd) : tick n s = n := by
  have run : Parser.run s.parser = (.streamEnd, (Parser.run s.parser).2) := by rw [← ho]
  have h40 : idx Pc.ccrc4 = 40 := rfl
  have : bumpN s.parser.pc (Parser.run s.parser).2.pc = 0 := by
    rw [parser_streamEnd_pc run]
    unfold bumpN
    rw [ite_eq_right (by omega)]
  rw [tick_needInput n h, bump_eq, this]
  exact BitVec.add_zero _

/-- `owed` of the label the parser goes on at, seen from between passes; 0 once halted, when
there is no further call. -/
def owedStage (s : Decompress.State) : Nat :=
  match s.stage with
  | .parsing => owed s.parser.pc
  | .output => 32
  | .idle => 32
  | .halted _ => 0

/-- The state a pass leaves. -/
def after (r : (Status × Decompress.State × ByteArray) ⊕ (Decompress.State × Nat × ByteArray)) :
    Decompress.State :=
  Sum.elim (fun r => r.2.1) (fun x => x.1) r

/-- 80 for each block, and the bits that are owed or left to read. -/
def potential (n : BitVec 32) (s : Decompress.State) : Nat :=
  80 * n.toNat + owedStage s + bits s.parser

theorem toNat_add_bump (n : BitVec 32) (pc pl : Pc) :
    (n + bump pc pl).toNat ≤ n.toNat + bumpN pc pl := by
  have : bumpN pc pl ≤ 1 := by unfold bumpN; split <;> omega
  rw [bump_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := bumpN pc pl) (by omega)]
  exact Nat.mod_le _ _

/-- A pass takes bits of the input only forward: the parser after it is the parser before it
with `u` bits taken (and, after a block is written out, the label `blkhdr1`). -/
theorem pass_took (s : Decompress.State) (avail : Nat) (produced : ByteArray) :
    ∃ u, Took u s.parser (after (pass s avail produced)).parser := by
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage
  case parsing =>
    rcases hr : Parser.run parser with ⟨ret, p⟩
    obtain ⟨u, t, -⟩ := parser_counts hr
    have : (after (pass ⟨.parsing, parser, out, cc⟩ avail produced)).parser = p := by
      simp only [pass, hr]
      cases ret <;> try rfl
      simp only
      split <;> rfl
    exact ⟨u, this.symm ▸ t⟩
  case output =>
    refine ⟨0, ?_⟩
    simp only [pass]
    split
    · exact Took.refl _
    split
    · split
      · exact Took.refl _
      · exact took_same rfl rfl rfl
    · exact Took.refl _
  case idle => exact ⟨0, Took.refl _⟩
  case halted => exact ⟨0, Took.refl _⟩

/-- **A pass does not raise the potential.** -/
theorem pass_potential (n : BitVec 32) (s : Decompress.State) (avail : Nat)
    (produced : ByteArray) :
    potential (tick n s) (after (pass s avail produced)) ≤ potential n s := by
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage
  case parsing =>
    rcases hr : Parser.run parser with ⟨ret, p⟩
    obtain ⟨u, t, pays⟩ := parser_counts hr
    have hbits := t.bits_add
    have htick : (tick n ⟨.parsing, parser, out, cc⟩).toNat ≤ n.toNat + bumpN parser.pc p.pc := by
      simp only [tick, hr]
      exact toNat_add_bump _ _ _
    have hp : (after (pass ⟨.parsing, parser, out, cc⟩ avail produced)).parser = p := by
      simp only [pass, hr]
      cases ret <;> try rfl
      simp only
      split <;> rfl
    have ho : owedStage (after (pass ⟨.parsing, parser, out, cc⟩ avail produced)) ≤ owed p.pc := by
      simp only [pass, hr]
      cases ret
      case needInput => exact le_refl _
      case block o =>
        have := parser_block_pc hr
        have : owed p.pc = 32 := by
          unfold owed
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        show 32 ≤ owed p.pc
        omega
      case streamEnd =>
        have : owed p.pc = 32 := by rw [parser_streamEnd_pc hr]; rfl
        simp only
        split
        · show 32 ≤ owed p.pc
          omega
        · show 32 ≤ owed p.pc
          omega
      all_goals exact Nat.zero_le _
    have before : owedStage ⟨.parsing, parser, out, cc⟩ = owed parser.pc := rfl
    simp only [potential, hp, before]
    omega
  case output =>
    have key : owedStage (after (pass ⟨.output, parser, out, cc⟩ avail produced)) ≤ 32 ∧
        bits (after (pass ⟨.output, parser, out, cc⟩ avail produced)).parser = bits parser := by
      simp only [pass]
      split
      · exact ⟨Nat.zero_le _, rfl⟩
      split
      · split
        · exact ⟨Nat.zero_le _, rfl⟩
        · exact ⟨le_refl 32, rfl⟩
      · exact ⟨le_refl 32, rfl⟩
    have before : owedStage ⟨.output, parser, out, cc⟩ = 32 := rfl
    have htick : tick n ⟨.output, parser, out, cc⟩ = n := rfl
    simp only [potential, htick, before, key.2]
    omega
  case idle => exact le_refl _
  case halted => exact le_refl _

/-- `currBlockNo = n` at the state `s` is small enough for all the input there is: the
hypothesis on a call. -/
def Room (n : BitVec 32) (s : Decompress.State) : Prop :=
  potential n s ≤ 80 * (BitVec.intMax 32).toNat

/-- A pass that goes on keeps `Room`. -/
theorem room_next {n : BitVec 32} {s : Decompress.State} {avail : Nat} {produced : ByteArray}
    {x : Decompress.State × Nat × ByteArray} (h : Room n s) (hp : pass s avail produced = .inr x) :
    Room (tick n s) x.1 := by
  have := pass_potential n s avail produced
  rw [hp] at this
  exact Nat.le_trans this h

/-- So does the pass that ends the call: the `currBlockNo` it leaves is in range. -/
theorem room_last {n : BitVec 32} {s : Decompress.State} {avail : Nat} {produced : ByteArray}
    {r : Status × Decompress.State × ByteArray} (h : Room n s)
    (hp : pass s avail produced = .inl r) : Room (tick n s) r.2.1 := by
  have := pass_potential n s avail produced
  rw [hp] at this
  exact Nat.le_trans this h

/-- **What `BZ2_decompress`'s `Spec` asks of `currBlockNo`**, from `Room`. -/
theorem room_spec {n : BitVec 32} {s : Decompress.State} (h : Room n s) (hs : s.stage = .parsing) :
    idx s.parser.pc ≤ 9 → n ≠ BitVec.intMax 32 := by
  intro h9 e
  subst e
  have : 32 ≤ owed s.parser.pc := by
    unfold owed
    split
    · omega
    · rw [ite_eq_right (by omega)]
  simp only [Room, potential, owedStage, hs] at h
  omega

/-! ## The passes of a call -/

/-- `k` passes that each go on, from the state `s` with `currBlockNo = n`. -/
inductive Passes (s : Decompress.State) (avail : Nat) (produced : ByteArray) (n : BitVec 32) :
    Nat → Decompress.State → Nat → ByteArray → BitVec 32 → Prop where
  | zero : Passes s avail produced n 0 s avail produced n
  | succ {k s' avail' produced' n' x} :
      Passes s avail produced n k s' avail' produced' n' → pass s' avail' produced' = .inr x →
      Passes s avail produced n (k + 1) x.1 x.2.1 x.2.2 (tick n' s')

section
variable {s s' : Decompress.State} {avail avail' k : Nat} {produced produced' : ByteArray}
  {n n' : BitVec 32}

/-- `loop` goes through the passes. -/
theorem loop_passes (h : Passes s avail produced n k s' avail' produced' n') (fuel : Nat) :
    loop (fuel + k) s avail produced = loop fuel s' avail' produced' := by
  induction h generalizing fuel with
  | zero => rfl
  | @succ k s' avail' produced' n' x _ hp ih =>
    rw [show fuel + (k + 1) = (fuel + 1) + k by omega, ih, loop_succ, hp]

theorem passes_bound (h : Passes s avail produced n k s' avail' produced' n') :
    passBound s' + k ≤ passBound s := by
  induction h with
  | zero => omega
  | succ _ hp ih =>
    have := pass_bound hp
    omega

theorem room_passes (h : Passes s avail produced n k s' avail' produced' n') (hr : Room n s) :
    Room n' s' := by
  induction h with
  | zero => exact hr
  | succ _ hp ih => exact room_next ih hp

/-- **Before each call of the parser in the loop, its `Spec`'s bound on `currBlockNo` holds.** -/
theorem spec_before_each_call (h : Passes s avail produced n k s' avail' produced' n')
    (hr : Room n s) (hs : s'.stage = .parsing) :
    idx s'.parser.pc ≤ 9 → n' ≠ BitVec.intMax 32 :=
  room_spec (room_passes h hr) hs

/-- After a pass, a parser call is from `blkhdr1`: a call from another label happens at most
once in a `BZ2_bzDecompress` call, as its first pass. -/
theorem passes_parsing_blkhdr1 (h : Passes s avail produced n (k + 1) s' avail' produced' n')
    (hs : s'.stage = .parsing) : s'.parser.pc = .blkhdr1 := by
  cases h with
  | succ _ hp =>
    rcases pass_next hp with ⟨-, -, hx⟩ | ⟨-, hx, -, -⟩
    · rw [hx]
    · rw [hx] at hs
      cases hs

theorem potential_passes (h : Passes s avail produced n k s' avail' produced' n') :
    potential n' s' ≤ potential n s := by
  induction h with
  | zero => exact le_refl _
  | @succ k s' avail' produced' n' x _ hp ih =>
    have := pass_potential n' s' avail' produced'
    rw [hp] at this
    exact Nat.le_trans this ih

end

/-- **A call never reaches `loop`'s fuel-0 case**: after any number of passes that go on, there
is fuel left. -/
theorem stepAt_never_out {s : Decompress.State} (h : s.parser.bsLive < 80) {buf : ByteArray}
    {start avail availOut k avail' : Nat} {a : Alloc} {s' : Decompress.State}
    {produced produced' : ByteArray} {n n' : BitVec 32}
    (hp : Passes (startCall s buf start avail a) availOut produced n k s' avail' produced' n') :
    k < stepFuel buf start avail := by
  have := passes_bound hp
  have := passBound_start h buf start avail a
  omega

/-- **Induction over the passes** of `loop` with enough fuel, with `Room` at each: `done` for the
pass that ends the call, `next` for one that goes on. -/
theorem loop_induction
    {P : Decompress.State → Nat → ByteArray → BitVec 32 →
      Status × Decompress.State × ByteArray → Prop}
    (done : ∀ s avail produced n r, Room n s → pass s avail produced = .inl r →
      P s avail produced n r)
    (next : ∀ s avail produced n x r, Room n s → pass s avail produced = .inr x →
      P x.1 x.2.1 x.2.2 (tick n s) r → P s avail produced n r) :
    ∀ (fuel : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray) (n : BitVec 32),
      passBound s < fuel → Room n s → P s avail produced n (loop fuel s avail produced)
  | 0, _, _, _, _, h, _ => absurd h (by omega)
  | fuel + 1, s, avail, produced, n, h, hr => by
    rw [loop_succ]
    rcases hp : pass s avail produced with r | x
    · exact done _ _ _ _ _ hr hp
    · have := pass_bound hp
      exact next _ _ _ _ _ _ hr hp
        (loop_induction done next fuel _ _ _ _ (by omega) (room_next hr hp))

/-! ## After the call, and the next one -/

/-- `currBlockNo` after `loop`, `n` before it: `tick` at each pass. -/
def loopTick : Nat → Decompress.State → Nat → ByteArray → BitVec 32 → BitVec 32
  | 0, _, _, _, n => n
  | fuel + 1, s, avail, produced, n =>
    match pass s avail produced with
    | .inl _ => tick n s
    | .inr x => loopTick fuel x.1 x.2.1 x.2.2 (tick n s)

theorem loop_potential : ∀ (fuel : Nat) (s : Decompress.State) (avail : Nat)
    (produced : ByteArray) (n : BitVec 32),
    potential (loopTick fuel s avail produced n) (loop fuel s avail produced).2.1 ≤ potential n s
  | 0, _, _, _, _ => le_refl _
  | fuel + 1, s, avail, produced, n => by
    have hp' := pass_potential n s avail produced
    rw [loop_succ]
    simp only [loopTick]
    rcases hp : pass s avail produced with r | x
    · rw [hp] at hp'
      exact hp'
    · rw [hp] at hp'
      exact Nat.le_trans (loop_potential fuel _ _ _ _) hp'

theorem loop_took : ∀ (fuel : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray),
    ∃ u, Took u s.parser (loop fuel s avail produced).2.1.parser
  | 0, _, _, _ => ⟨0, Took.refl _⟩
  | fuel + 1, s, avail, produced => by
    obtain ⟨u, t⟩ := pass_took s avail produced
    rw [loop_succ]
    rcases hp : pass s avail produced with r | x
    · rw [hp] at t
      exact ⟨u, t⟩
    · rw [hp] at t
      obtain ⟨v, t'⟩ := loop_took fuel x.1 x.2.1 x.2.2
      exact ⟨u + v, t.trans t'⟩

/-- `currBlockNo` after one `BZ2_bzDecompress` call, `n` before it. -/
def stepTick (n : BitVec 32) (s : Decompress.State) (buf : ByteArray)
    (start avail availOut : Nat) (a : Alloc) : BitVec 32 :=
  match s.stage with
  | .halted _ => n
  | _ =>
    loopTick (stepFuel buf start avail) (startCall s buf start avail a) availOut ByteArray.empty n

/-- The end of a call: with `k` passes that go on and then one that ends it, `loop` with more than
`k` fuel returns that pass's result, and `loopTick` is `tick` of the last pass. -/
theorem loop_last {s s' : Decompress.State} {avail avail' k fuel : Nat}
    {produced produced' : ByteArray} {n n' : BitVec 32}
    {r : Status × Decompress.State × ByteArray}
    (h : Passes s avail produced n k s' avail' produced' n')
    (hp : pass s' avail' produced' = .inl r) (hk : k < fuel) :
    loop fuel s avail produced = r ∧ loopTick fuel s avail produced n = tick n' s' := by
  have walk : ∀ {k s' avail' produced' n'},
      Passes s avail produced n k s' avail' produced' n' →
      ∀ f, loopTick (f + k) s avail produced n = loopTick f s' avail' produced' n' := by
    intro k s' avail' produced' n' h
    induction h with
    | zero => exact fun _ => rfl
    | @succ k s' avail' produced' n' x _ hp ih =>
      intro f
      rw [show f + (k + 1) = (f + 1) + k by omega, ih]
      simp only [loopTick, hp]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = (f + 1) + k := ⟨fuel - k - 1, by omega⟩
  rw [loop_passes h, walk h, loop_succ]
  simp only [loopTick, hp, and_self]

/-- What is kept between calls: 80 for each block, and the bits owed or in the buffer. -/
def credit (n : BitVec 32) (s : Decompress.State) : Nat :=
  80 * n.toNat + owedStage s + s.parser.bsLive

/-- **`currBlockNo` after a call**: `credit` goes up by at most 8 for each byte consumed. So
after any number of calls from `Init` it is at most 32 plus 8 per byte consumed
(`credit_init`). -/
theorem stepAt_credit (n : BitVec 32) (s : Decompress.State) (buf : ByteArray)
    (start avail availOut : Nat) (a : Alloc) :
    credit (stepTick n s buf start avail availOut a) (stepAt s buf start avail availOut a).2.1 ≤
      credit n s + 8 * (stepAt s buf start avail availOut a).1.consumed := by
  by_cases hs : ∀ status, s.stage ≠ .halted status
  · have ht : stepTick n s buf start avail availOut a =
        loopTick (stepFuel buf start avail) (startCall s buf start avail a) availOut
          ByteArray.empty n := by
      unfold stepTick
      split
      · rename_i status h
        exact absurd h (hs status)
      · rfl
    rw [ht, stepAt_eq hs]
    have pot := loop_potential (stepFuel buf start avail) (startCall s buf start avail a) availOut
      ByteArray.empty n
    obtain ⟨u, t⟩ := loop_took (stepFuel buf start avail) (startCall s buf start avail a) availOut
      ByteArray.empty
    have w := t.window
    have p := t.pos
    have e := t.inEnd
    have before : potential n (startCall s buf start avail a) =
        80 * n.toNat + owedStage s +
          (s.parser.bsLive + 8 * (min (start + avail) buf.size - start)) := rfl
    have hstart : (startCall s buf start avail a).parser.pos = start := rfl
    have hend : (startCall s buf start avail a).parser.inEnd = min (start + avail) buf.size := rfl
    rw [before] at pot
    rw [hstart] at w p
    rw [hend] at w e
    dsimp only
    generalize loop (stepFuel buf start avail) (startCall s buf start avail a) availOut
      ByteArray.empty = r at pot w p e ⊢
    generalize loopTick (stepFuel buf start avail) (startCall s buf start avail a) availOut
      ByteArray.empty n = n' at pot ⊢
    change 80 * n'.toNat + owedStage r.2.1 + r.2.1.parser.bsLive ≤
      80 * n.toNat + owedStage s + s.parser.bsLive + 8 * (r.2.1.parser.pos - start)
    simp only [potential, bits] at pot
    omega
  · obtain ⟨status, h⟩ : ∃ status, s.stage = .halted status := by
      by_contra c
      exact hs fun status e => c ⟨status, e⟩
    have h1 : stepTick n s buf start avail availOut a = n := by simp only [stepTick, h]
    have h2 : (stepAt s buf start avail availOut a).2.1 = s := by simp only [stepAt, h]
    rw [h1, h2]
    omega

/-- `credit` after `Init`, where `currBlockNo` is 0. -/
theorem credit_init {small : Bool} {a a' : Alloc} {s : Decompress.State}
    (h : init small a = (.ok, some s, a')) : credit 0 s = 32 := by
  unfold init at h
  split at h
  · cases h
  · cases h
    rfl

/-- `Room` for a call, from `credit` and the call's input. -/
theorem room_of_credit {n : BitVec 32} {s : Decompress.State} {buf : ByteArray}
    {start avail : Nat} {a : Alloc}
    (h : credit n s + 8 * (min (start + avail) buf.size - start) ≤
      80 * (BitVec.intMax 32).toNat) :
    Room n (startCall s buf start avail a) := by
  have : potential n (startCall s buf start avail a) =
      credit n s + 8 * (min (start + avail) buf.size - start) := by
    show 80 * n.toNat + owedStage s +
      (s.parser.bsLive + 8 * (min (start + avail) buf.size - start)) = _
    unfold credit
    omega
  unfold Room
  omega

/-- **A first call meets `Room`**, with any `avail_in` below `2^32`. -/
theorem room_init {small : Bool} {a a' a'' : Alloc} {s : Decompress.State}
    (h : init small a = (.ok, some s, a')) {buf : ByteArray} {start avail : Nat}
    (ha : avail < 2 ^ 32) : Room 0 (startCall s buf start avail a'') := by
  refine room_of_credit ?_
  have hi : (BitVec.intMax 32).toNat = 2147483647 := by decide
  rw [credit_init h, hi]
  omega

end Bzip2.Bridge.Fn.BZ2_bzDecompress

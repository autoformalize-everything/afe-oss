import Bzip2.Proofs.StreamInvariance.Resume
import Bzip2.Proofs.StreamInvariance.Output
import fn.BZ2_bzDecompress.CallOracle

/-!
# `BZ2_bzRead`: what one call of the decompressor does, on any data

No memory and no lifted code: facts about the Oracle's `Decompress.step` that the loop of
`BZ2_bzRead` (`bzlib.c:1187-1217`) needs, on corrupt data too.

* `StepEnds.progress`: a call that ends with `BZ_OK` has used all its input or filled its room. So
  a pass of the loop that goes on has emptied `buf`, and the next one reads from the file. It is
  what makes the loop end.
* `StepEnds.live`: a call that ends with `BZ_OK` or `BZ_STREAM_END` has not halted the decompressor.
* `StepEnds.parserOk`: `ParserOk` (`proofs/Bzip2/Proofs/StreamInvariance/Resume.lean`), under which
  the parser's fuel is enough to reach the end of the input, holds again after a call.
* `StepEnds.header`: a call that ends inside the stream header has made no allocation.

`step_ends` proves the four for every call, from `loop_ends` and `loop_header`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Bridge.Fn.BZ2_decompress (idx kept kept_fields kept_of_arm late_of_arm)
open Bzip2.Bridge.Fn.BZ2_bzDecompress
open Bzip2.Proofs.StreamInvariance.Resume (ParserOk parserOk_run parserOk_blkhdr1 parserOk_win)
open Bzip2.Proofs.StreamInvariance.Resume.Run (go_zero go_succ go_need run_iff)
open Bzip2.Proofs.StreamInvariance.Output (rem write_eq smallLoop_succ afterRun readRun_spec cost
  cost_le fastLoop_newRun regs0 run_spec)

/-- A call of the parser that runs out of input has taken all of it. -/
theorem parser_need {p p' : Machine.State} (ok : ParserOk p p.pc) (le : p.pos ≤ p.inEnd)
    (h : Parser.run p = (.needInput, p')) : p'.pos = p'.inEnd := by
  obtain ⟨h1, h2⟩ := go_need _ _ _ ok (by omega) le (run_iff.1 h)
  omega

/-! ## The output loops -/

/-- How an output loop on a block of `nb` bytes may return without finding it corrupt: with no
room left, or at the end of the block. -/
def Stops (nb : Nat) (res : Output.Regs × Bool) : Prop :=
  res.2 = false → res.1.avail = 0 ∨ (res.1.walk.used = nb + 1 ∧ res.1.len = 0)

theorem smallLoop_stops (tt : Array UInt32) (rnd : Bool) (nb fuel : Nat) :
    ∀ r : Output.Regs, nb + 2 ≤ fuel + r.walk.used → 0 < fuel →
      Stops nb (Output.smallLoop tt rnd nb fuel r) := by
  induction fuel with
  | zero => intro r _ h; omega
  | succ fuel ih =>
    intro r hf _
    obtain ⟨-, -, wl, wa, -, -, ww⟩ := write_eq r (min r.len r.avail)
    rw [smallLoop_succ]
    generalize r.write (min r.len r.avail) = r1 at wl wa ww
    dsimp only
    by_cases h1 : r1.avail = 0
    · rw [ite_eq_left (by simp [h1])]
      exact fun _ => Or.inl h1
    rw [ite_eq_right (by simp [h1])]
    by_cases h2 : r1.walk.used = nb + 1
    · rw [ite_eq_left (by simp [h2])]
      exact fun _ => Or.inr ⟨h2, by dsimp only; omega⟩
    rw [ite_eq_right (by simp [h2])]
    by_cases h3 : r1.walk.used > nb + 1
    · rw [ite_eq_left h3]
      exact fun h => by cases h
    rw [ite_eq_right h3]
    have used : r1.walk.used < (afterRun tt rnd nb r1).walk.used :=
      (readRun_spec tt rnd nb r1.walk r1.k0).1
    have : r1.walk.used = r.walk.used := by rw [ww]
    exact ih _ (by omega) (by omega)

theorem fastLoop_stops (tt : Array UInt32) (nb fuel : Nat) :
    ∀ (e : Output.Entry) (r : Output.Regs), 3 * (nb + 1 - r.walk.used) + cost e ≤ fuel →
      Stops nb (Output.fastLoop tt nb fuel e r) := by
  induction fuel with
  | zero =>
    intro e r hf
    cases e <;> simp [cost] at hf
  | succ fuel ih =>
    intro e r hf
    cases e with
    | top =>
      simp only [Output.fastLoop]
      by_cases hl : r.len > 0
      · rw [ite_eq_left hl]
        obtain ⟨-, -, -, -, -, -, ww⟩ := write_eq r (min (r.len - 1) r.avail)
        generalize r.write (min (r.len - 1) r.avail) = r1 at ww
        by_cases ha : r1.avail = 0
        · rw [ite_eq_left (by simp [ha])]
          exact fun _ => Or.inl ha
        rw [ite_eq_right (by simp [ha])]
        exact ih .oneLeft r1 (by rw [ww]; simp only [cost] at hf ⊢; omega)
      · rw [ite_eq_right hl]
        exact ih .newRun r (by simp only [cost] at hf ⊢; omega)
    | oneLeft =>
      simp only [Output.fastLoop]
      by_cases ha : r.avail = 0
      · rw [ite_eq_left (by simp [ha])]
        exact fun _ => Or.inl ha
      rw [ite_eq_right (by simp [ha])]
      exact ih .newRun _ (by simp only [cost] at hf ⊢; omega)
    | newRun =>
      by_cases hg : r.walk.used > nb + 1
      · simp only [Output.fastLoop]
        rw [ite_eq_left hg]
        exact fun h => by cases h
      by_cases he : r.walk.used = nb + 1
      · simp only [Output.fastLoop]
        rw [ite_eq_right hg, ite_eq_left (by simp [he])]
        exact fun _ => Or.inr ⟨he, rfl⟩
      obtain ⟨e, r', hrun, -, -, -, hlt, -⟩ := fastLoop_newRun tt nb fuel r (by omega)
      rw [hrun]
      have := cost_le e
      exact ih e r' (by simp only [cost] at hf; omega)

/-- A call of the output loop that does not find the block corrupt: the bytes it writes and the
room it leaves are the room it got, and it leaves none if it does not finish the block. -/
theorem output_room (small : Bool) (o : Output.State) (avail : Nat)
    (h : (Output.run small o avail).corrupt = false) :
    (Output.run small o avail).bytes.size + (Output.run small o avail).avail = avail ∧
    ((Output.run small o avail).state.finished = false →
      (Output.run small o avail).bytes.size = avail) := by
  obtain ⟨h1, -, -, h4, -⟩ := run_spec small o avail h
  have hs : (Output.run small o avail).bytes.size = min avail (rem o).1.length := by
    have : ∀ b : ByteArray, b.size = b.toList.length := fun b => by
      rw [Bzip2.Proofs.Rle.Split.toList_eq]
      simp [← ByteArray.size_data]
    rw [this, h1, List.length_take]
  refine ⟨by omega, fun hf => ?_⟩
  suffices (Output.run small o avail).avail = 0 by omega
  have key : ∀ r : Output.Regs, Stops o.nblock (r, false) → (o.save r).finished = false →
      r.avail = 0 := by
    intro r st fin
    rcases st rfl with z | ⟨u, z⟩
    · exact z
    · have : (o.save r).finished = true := by
        dsimp only at u z
        simp only [Output.State.finished, Output.State.save, u, z, beq_self_eq_true,
          Bool.and_self]
      rw [this] at fin
      cases fin
  have hr0 :
      ({ len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
         avail, out := ByteArray.empty } : Output.Regs) = regs0 o avail := rfl
  simp only [Output.run, hr0] at h hf ⊢
  by_cases hs : (small || o.randomised) = true
  · have st := smallLoop_stops o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o avail)
      (by simp only [regs0]; omega) (by omega)
    simp only [hs, ↓reduceIte] at h hf ⊢
    generalize Output.smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o avail) = x
      at st h hf ⊢
    obtain ⟨r, c⟩ := x
    cases (h : c = false)
    exact key r st hf
  · have st := fastLoop_stops o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o avail)
      (by simp only [cost]; omega)
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h hf ⊢
    generalize Output.fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o avail) = x
      at st h hf ⊢
    obtain ⟨r, c⟩ := x
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact key r st hf
    · simp at h

/-! ## One call -/

/-- What the loop of a call of the decompressor (`bzlib.c:817-853`) comes to. -/
structure LoopEnds (avail : Nat) (produced : ByteArray)
    (r : Status × Decompress.State × ByteArray) : Prop where
  progress : r.1 = .ok → r.2.1.parser.pos = r.2.1.parser.inEnd ∨
    r.2.2.size = produced.size + avail
  live : r.1 = .ok ∨ r.1 = .streamEnd → ∀ status, r.2.1.stage ≠ .halted status
  parserOk : ParserOk r.2.1.parser r.2.1.parser.pc

theorem loop_ends : ∀ (fuel : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray),
    passBound s < fuel → ParserOk s.parser s.parser.pc → s.parser.pos ≤ s.parser.inEnd →
    (∀ status, s.stage ≠ .halted status) →
    LoopEnds avail produced (loop fuel s avail produced)
  | 0, _, _, _, h, _, _, _ => absurd h (by omega)
  | fuel + 1, s, avail, produced, h, ok, le, live => by
    have bound := @pass_bound s avail produced
    obtain ⟨u, took⟩ := pass_took s avail produced
    rw [loop_succ]
    rcases s with ⟨stage, parser, out, cc⟩
    cases stage
    case halted status => exact absurd rfl (live status)
    case idle =>
      exact ⟨by simp [pass], by simp [pass], ok⟩
    case parsing =>
      rcases hr : Parser.run parser with ⟨ret, p⟩
      have ok' := parserOk_run ok hr
      cases ret
      case needInput =>
        simp only [pass, hr]
        exact ⟨fun _ => Or.inl (parser_need ok le hr), by simp, ok'⟩
      case block o =>
        have b := bound (x := (⟨.output, p, o, cc⟩, avail, produced)) (by simp only [pass, hr])
        have t : p.pos ≤ p.inEnd := by
          obtain ⟨u, t, -⟩ := parser_counts hr
          have := t.window
          have := t.pos
          have := t.inEnd
          have le : parser.pos ≤ parser.inEnd := le
          omega
        simp only [pass, hr]
        exact loop_ends fuel _ _ _ (by dsimp only at b; omega) ok' t (by simp)
      case streamEnd =>
        simp only [pass, hr]
        by_cases hq : (cc != p.storedCombinedCRC) = true <;>
          simp only [hq, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by simp, by simp, ok'⟩
      all_goals
        simp only [pass, hr]
        exact ⟨by simp, by simp, ok'⟩
    case output =>
      simp only [pass] at bound ⊢
      by_cases hc : (Output.run parser.small out avail).corrupt = true
      · simp only [hc, ↓reduceIte]
        exact ⟨by simp, by simp, ok⟩
      have hc' : (Output.run parser.small out avail).corrupt = false := by simpa using hc
      obtain ⟨room, full⟩ := output_room parser.small out avail hc'
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at bound ⊢
      by_cases hf : (Output.run parser.small out avail).state.finished = true
      · simp only [hf, ↓reduceIte] at bound ⊢
        by_cases hcrc : (Crc.finalise (Output.run parser.small out avail).state.crc !=
            (Output.run parser.small out avail).state.storedCrc) = true
        · simp only [hcrc, ↓reduceIte]
          exact ⟨by simp, by simp, ok⟩
        · simp only [hcrc, Bool.false_eq_true, ↓reduceIte] at bound ⊢
          have b := bound rfl
          dsimp only at b
          have e := loop_ends fuel _ (Output.run parser.small out avail).avail
            (produced ++ (Output.run parser.small out avail).bytes)
            (Nat.lt_of_lt_of_le b (Nat.le_of_lt_succ h)) (parserOk_blkhdr1 ok) le (by simp)
          have hs : (produced ++ (Output.run parser.small out avail).bytes).size +
              (Output.run parser.small out avail).avail = produced.size + avail := by
            simp only [ByteArray.size_append]
            omega
          exact ⟨hs ▸ e.progress, e.live, e.parserOk⟩
      · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
        have := full hf'
        simp only [hf', Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ => Or.inr ?_, by simp, ok⟩
        simp only [ByteArray.size_append]
        omega

/-! ## The stream header -/

/-- A call of the parser that runs out of input inside the header has allocated nothing: the
arrays come with the header's last byte (`decompress.c:211-220`). From a later label it does not
come back to the header. -/
theorem go_header {p' : Machine.State} : ∀ (f : Nat) (pc : Pc) (p : Machine.State),
    ParserOk p pc → Bzip2.Proofs.StreamInvariance.Resume.Read.bits p + 1 ≤ f → p.pos ≤ p.inEnd →
    (Parser.go f pc).run.run p = (.error .needInput, p') → idx p'.pc ≤ 3 →
    idx pc ≤ 3 ∧ p'.alloc = p.alloc
  | 0, _, _, _, hf, _, _, _ => absurd hf (by omega)
  | f + 1, pc, p, ok, hf, le, h, hd => by
    rw [go_succ] at h
    rcases ha : (Parser.arm pc).run.run p with ⟨e | q, p1⟩
    · rw [ha] at h
      cases h
      obtain ⟨e1, -⟩ := Bzip2.Proofs.StreamInvariance.Resume.Call.arm_need le ha
      obtain ⟨rfl, -⟩ := Bzip2.Proofs.StreamInvariance.Resume.Call.arm_need_eq ha
      exact ⟨e1 ▸ hd, Bzip2.Proofs.StreamInvariance.Resume.Call.filled_alloc pc p⟩
    · rw [ha] at h
      obtain ⟨ok1, hb⟩ := Bzip2.Proofs.StreamInvariance.Resume.Run.arm_step ok ha
      have le1 : p1.pos ≤ p1.inEnd := by
        have := Bzip2.Proofs.StreamInvariance.Resume.Call.arm_pos le ha
        have := Bzip2.Proofs.StreamInvariance.Resume.Call.arm_inEnd ha
        omega
      obtain ⟨h1, h2⟩ := go_header f q p1 ok1 (by omega) le1 h hd
      have late := (late_of_arm ha).1
      have ne : pc ≠ .magic4 := by
        rintro rfl
        have := late (by decide)
        omega
      obtain ⟨-, -, -, -, -, h4, -⟩ := kept_fields (kept_of_arm ne ha).1
      exact ⟨by omega, h2.trans h4⟩

theorem loop_header : ∀ (fuel : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray),
    passBound s < fuel → ParserOk s.parser s.parser.pc → s.parser.pos ≤ s.parser.inEnd →
    (loop fuel s avail produced).2.1.stage = .parsing →
    idx (loop fuel s avail produced).2.1.parser.pc ≤ 3 →
    s.stage = .parsing ∧ idx s.parser.pc ≤ 3 ∧
      (loop fuel s avail produced).2.1.parser.alloc = s.parser.alloc
  | 0, _, _, _, h, _, _, _, _ => absurd h (by omega)
  | fuel + 1, s, avail, produced, h, ok, le, hs, hd => by
    have next := @pass_next s avail produced
    have bound := @pass_bound s avail produced
    rw [loop_succ] at hs hd ⊢
    rcases hp : pass s avail produced with r | x
    · rw [hp] at hs hd
      dsimp only at hs hd ⊢
      rcases s with ⟨stage, parser, out, cc⟩
      cases stage
      case halted => simp only [pass, Sum.inl.injEq] at hp; subst hp; cases hs
      case idle => simp only [pass, Sum.inl.injEq] at hp; subst hp; cases hs
      case parsing =>
        rcases hr : Parser.run parser with ⟨ret, p⟩
        cases ret
        case needInput =>
          simp only [pass, hr, Sum.inl.injEq] at hp
          subst hp
          obtain ⟨h1, h2⟩ := go_header _ _ parser ok (Nat.le_succ _) le (run_iff.1 hr) hd
          exact ⟨rfl, h1, h2⟩
        case block => simp only [pass, hr] at hp; cases hp
        case streamEnd =>
          simp only [pass, hr] at hp
          split at hp <;> (cases hp; cases hs)
        all_goals
          simp only [pass, hr, Sum.inl.injEq] at hp
          subst hp
          cases hs
      case output =>
        simp only [pass] at hp
        split at hp
        · cases hp; cases hs
        split at hp
        · split at hp
          · cases hp; cases hs
          · cases hp
        · cases hp; cases hs
    · exfalso
      rw [hp] at hs hd
      have b := bound hp
      obtain ⟨u, t⟩ := pass_took s avail produced
      rw [hp] at t
      have w := t.window
      have w1 := t.pos
      have w2 := t.inEnd
      simp only [after, Sum.elim_inr] at w w1 w2
      rcases next hp with ⟨-, e1, e2⟩ | ⟨e0, e1, e2, o, e3⟩
      · obtain ⟨-, h2, -⟩ := loop_header fuel x.1 x.2.1 x.2.2 (by omega)
          (by rw [e2]; exact parserOk_blkhdr1 ok) (by omega) hs hd
        rw [e2] at h2
        exact absurd (show 4 ≤ 3 from h2) (by decide)
      · obtain ⟨h1, -⟩ := loop_header fuel x.1 x.2.1 x.2.2 (by omega)
          (by rw [e2]; exact parserOk_run ok (ret := (Parser.run s.parser).1) rfl) (by omega) hs hd
        rw [e1] at h1
        cases h1

/-! ## `stepAt` -/

section
variable {s : Decompress.State} {buf : ByteArray} {avail : Nat} {a : Alloc}

/-- What `BZ2_bzRead` needs of one call, `Decompress.step`, on the whole of `buf`. -/
structure StepEnds (s : Decompress.State) (buf : ByteArray) (avail : Nat) (a : Alloc)
    (r : Bzip2.Oracle.Stream.Step × Decompress.State × Alloc) : Prop where
  /-- With `BZ_OK`, all the input is used or the room is filled. -/
  progress : r.1.status = .ok → r.1.consumed = buf.size ∨ r.1.produced.size = avail
  live : r.1.status = .ok ∨ r.1.status = .streamEnd → ∀ status, r.2.1.stage ≠ .halted status
  parserOk : ParserOk r.2.1.parser r.2.1.parser.pc
  /-- Inside the header nothing has been allocated. -/
  header : r.2.1.stage = .parsing → idx r.2.1.parser.pc ≤ 3 →
    s.stage = .parsing ∧ idx s.parser.pc ≤ 3 ∧ r.2.2 = a

theorem step_ends (live : ∀ status, s.stage ≠ .halted status)
    (ok : ParserOk s.parser s.parser.pc) (small : s.parser.bsLive < 80) :
    StepEnds s buf avail a (Decompress.step s buf avail a) := by
  have hs := stepAt_eq live buf 0 buf.size avail a
  have bound := passBound_start small buf 0 buf.size a
  have ok' : ParserOk (startCall s buf 0 buf.size a).parser
      (startCall s buf 0 buf.size a).parser.pc := parserOk_win ok buf 0 _ a
  have e := loop_ends _ (startCall s buf 0 buf.size a) avail .empty bound ok' (Nat.zero_le _) live
  have hd := loop_header _ (startCall s buf 0 buf.size a) avail .empty bound ok' (Nat.zero_le _)
  obtain ⟨u, t⟩ := loop_took (stepFuel buf 0 buf.size) (startCall s buf 0 buf.size a) avail .empty
  have t1 := t.inEnd
  have t2 : (startCall s buf 0 buf.size a).parser.inEnd = buf.size := by simp [startCall]
  unfold Decompress.step
  rw [hs]
  dsimp only
  exact
    { progress := fun h => by
        have := e.progress h
        simp only [ByteArray.size_empty] at this
        dsimp only
        omega
      live := e.live
      parserOk := parserOk_win e.parserOk .empty 0 0 {}
      header := fun h1 h2 => hd h1 h2 }

end

end Bzip2.Bridge.Fn.BZ2_bzRead

import Bzip2.Oracle.Stream.Decompress
import Bzip2.Proofs.StreamInvariance.Chunks.Frame

/-!
# Stdio proofs: a call on a copied buffer is a call on a window of the file

`BZ2_bzRead` hands `BZ2_bzDecompress` the bytes it has `fread` into `bzf->buf`
(`bzlib.c:1192-1202`). The proofs about chunked decompression
(`Bzip2.Proofs.StreamInvariance.Chunks`) are about calls whose input is a window of one long
buffer (`Decompress.stepAt`). `step_extract` says that the two calls are the same: the parser reads
its input only through `GET_BITS` (`decompress.c:43-65`), so moving the bytes of the window to
another place of another buffer moves `next_in` with them and changes nothing else.

The proof follows the parser's code arm by arm, as `Chunks.Frame` does: every piece of it
(`Sh`) keeps the window and commutes with the move.
-/

namespace Bzip2.Proofs.Stdio.Window

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Stream.Decompress.Parser
  Bzip2.Proofs.StreamInvariance.Chunks.Frame

/-- The state `m` with its window moved `d` bytes on, into the buffer `inp`. -/
def move (inp : ByteArray) (d : Nat) (m : Machine.State) : Machine.State :=
  { m with inp := inp, pos := m.pos + d, inEnd := m.inEnd + d }

/-- The buffer `inp` holds, `d` bytes on, the bytes of the window of `m`. -/
def Agree (inp : ByteArray) (d : Nat) (m : Machine.State) : Prop :=
  ∀ i, m.pos ≤ i → i < m.inEnd → inp.get! (i + d) = m.inp.get! i

/-- Code that keeps the window and does the same on a moved window. -/
structure Sh {α : Type} (x : M α) : Prop where
  /-- It keeps the window. -/
  frame : Fr x
  /-- On the moved state it has the same result, and leaves the moved state. -/
  comm : ∀ (inp : ByteArray) (d : Nat) (m : Machine.State), m.pos ≤ m.inEnd → Agree inp d m →
    x.run.run (move inp d m) = ((x.run.run m).1, move inp d (x.run.run m).2)

/-- Code that keeps the window keeps the agreement of the bytes. -/
theorem agree_after {α : Type} {x : M α} (hx : Fr x) {inp : ByteArray} {d : Nat} {m : Machine.State}
    (hm : m.pos ≤ m.inEnd) (h : Agree inp d m) :
    (x.run.run m).2.pos ≤ (x.run.run m).2.inEnd ∧ Agree inp d (x.run.run m).2 := by
  unfold Fr at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx m hm
  refine ⟨h4, fun i hi hi' => ?_⟩
  rw [h1]
  exact h i (by omega) (by omega)

/-- A bind of two such pieces is one. -/
theorem sh_bind {α β : Type} {x : M α} {f : α → M β} (hx : Sh x) (hf : ∀ a, Sh (f a)) :
    Sh (x >>= f) := by
  refine ⟨Fr_bind hx.frame fun a => (hf a).frame, fun inp d m hm ha => ?_⟩
  rw [run_bind, run_bind, hx.comm inp d m hm ha]
  have h := agree_after hx.frame hm ha
  rcases hxm : x.run.run m with ⟨_ | a, m₁⟩
  · rfl
  · rw [hxm] at h
    exact (hf a).comm inp d m₁ h.1 h.2

/-- `pure`. -/
theorem sh_pure {α : Type} (a : α) : Sh (pure a : M α) :=
  ⟨Fr_pure a, fun _ _ _ _ _ => rfl⟩

/-- `RETURN`. -/
theorem sh_stop {α : Type} (r : Ret) : Sh (stop r : M α) :=
  ⟨Fr_stop r, fun _ _ _ _ _ => rfl⟩

/-- A `modify` that does not look at the window. -/
theorem sh_modify (f : Machine.State → Machine.State)
    (hw : ∀ m, (f m).inp = m.inp ∧ (f m).inEnd = m.inEnd ∧ (f m).pos = m.pos)
    (hc : ∀ inp d m, f (move inp d m) = move inp d (f m)) : Sh (modify f : M PUnit) :=
  ⟨Fr_modify f hw, fun inp d m _ _ => by
    show (Except.ok PUnit.unit, f (move inp d m)) = (Except.ok PUnit.unit, move inp d (f m))
    rw [hc]⟩

/-- A `modifyGet` that does not look at the window. -/
theorem sh_modifyGet {α : Type} (f : Machine.State → α × Machine.State)
    (hw : ∀ m, (f m).2.inp = m.inp ∧ (f m).2.inEnd = m.inEnd ∧ (f m).2.pos = m.pos)
    (hc : ∀ inp d m, f (move inp d m) = ((f m).1, move inp d (f m).2)) :
    Sh (modifyGet f : M α) :=
  ⟨Fr_modifyGet f hw, fun inp d m _ _ => by
    rw [run_modifyGet, run_modifyGet, hc]⟩

/-- Reading something other than the window. -/
theorem sh_gets {α : Type} (f : Machine.State → α) (hc : ∀ inp d m, f (move inp d m) = f m) :
    Sh (gets f) :=
  ⟨Fr_gets f, fun inp d m _ _ => by
    show (Except.ok (f (move inp d m)), move inp d m) = (Except.ok (f m), move inp d m)
    rw [hc]⟩

/-- A test of something other than the window. -/
theorem sh_test (p : Machine.State → Prop) [DecidablePred p]
    (hc : ∀ inp d m, p (move inp d m) ↔ p m) : Sh (test p) :=
  sh_gets _ fun inp d m => by simp only [hc]

/-- The loop of `GET_BITS` takes the same bytes from a moved window. -/
theorem fill_move (n : Nat) (inp : ByteArray) (d : Nat) (m : Machine.State) (ha : Agree inp d m) :
    fill (move inp d m) n = move inp d (fill m n) := by
  induction m using fill.induct n with
  | case1 m hc =>
    have hc' : (move inp d m).bsLive ≥ n ∨ (move inp d m).inEnd ≤ (move inp d m).pos := by
      simp only [move]
      omega
    have h1 : fill (move inp d m) n = move inp d m := by
      rw [fill]
      simp only [hc', ↓reduceIte]
    have h2 : fill m n = m := by
      rw [fill]
      simp only [hc, ↓reduceIte]
    rw [h1, h2]
  | case2 m hc byte ih =>
    have hlt : m.pos < m.inEnd := by omega
    have hc' : ¬ ((move inp d m).bsLive ≥ n ∨ (move inp d m).inEnd ≤ (move inp d m).pos) := by
      simp only [move]
      omega
    have hb : (move inp d m).inp.get! (move inp d m).pos = m.inp.get! m.pos :=
      ha m.pos (Nat.le_refl _) hlt
    have h1 : fill (move inp d m) n = fill (move inp d
        { m with bsBuff := (m.bsBuff <<< 8) ||| (m.inp.get! m.pos).toUInt32,
                 bsLive := m.bsLive + 8, pos := m.pos + 1 }) n := by
      rw [fill]
      simp only [hc', ↓reduceIte, hb]
      simp only [move, Nat.add_right_comm]
    have h2 : fill m n = fill
        { m with bsBuff := (m.bsBuff <<< 8) ||| (m.inp.get! m.pos).toUInt32,
                 bsLive := m.bsLive + 8, pos := m.pos + 1 } n := by
      rw [fill]
      simp only [hc, ↓reduceIte]
    rw [h1, h2]
    exact ih fun i hi hi' => ha i (by dsimp only at hi; omega) hi'

/-- `GET_BITS`. -/
theorem sh_getBits (label : Pc) (n : Nat) : Sh (getBits label n) := by
  unfold getBits
  refine sh_bind ⟨?_, fun inp d m _ ha => ?_⟩ fun v => ?_
  · unfold Fr
    intro m h
    have := fill_frame n { m with pc := label } h
    rw [run_modifyGet]
    generalize fill { m with pc := label } n = m' at this ⊢
    dsimp only
    split <;> exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  · rw [run_modifyGet, run_modifyGet]
    have h : fill { move inp d m with pc := label } n =
        move inp d (fill { m with pc := label } n) :=
      fill_move n inp d { m with pc := label } ha
    simp only [h]
    generalize fill { m with pc := label } n = m'
    by_cases hn : m'.bsLive ≥ n
    · simp only [move, hn, ↓reduceIte]
    · simp only [move, hn, ↓reduceIte]
  · split
    · exact sh_pure _
    · exact sh_stop _

/-- The side condition of `sh_modify` and `sh_modifyGet` that the window is kept. -/
macro "sh_keep" : tactic =>
  `(tactic| (intro m; (try dsimp only); (repeat' split) <;> exact ⟨rfl, rfl, rfl⟩))

/-- The side condition of `sh_modify` and `sh_modifyGet` that the update commutes with the move. -/
macro "sh_comm" : tactic =>
  `(tactic| (intro inp d m; first | rfl | (simp only [move]; (repeat' split) <;> rfl)))

/-- Proves `Sh` of a piece of the parser from the lemmas of its parts (those not yet proved are
skipped). -/
macro "sh" : tactic => `(tactic| repeat' (first
  | exact sh_pure _ | exact sh_stop _ | exact sh_getBits _ _
  | exact sh_gets _ (fun _ _ _ => rfl) | exact sh_test _ (fun _ _ _ => Iff.rfl)
  | exact sh_expect _ _ _ _ | exact sh_levelByte | exact sh_blockCrcByte _ _
  | exact sh_origPtrByte _ | exact sh_combinedCrcByte _ | exact sh_mapDone
  | exact sh_selectorsDone | exact sh_codingCheck | exact sh_symHead | exact sh_startSymbols
  | exact sh_finishBlock | exact sh_runEnd | exact sh_byteSym | exact sh_runDigit
  | exact sh_topOfLoop | exact sh_afterSym _ _ | exact sh_lookup _ | exact sh_symBits _ _
  | exact sh_symBit _ | exact sh_groupDone
  | (refine sh_modify _ (by sh_keep) (by sh_comm))
  | (refine sh_modifyGet _ (by sh_keep) (by sh_comm))
  | apply sh_bind
  | intro _
  | split
  | dsimp only))

/-- `expect`. -/
theorem sh_expect (label : Pc) (want : UInt32) (err : Ret) (next : Pc) :
    Sh (expect label want err next) := by
  unfold expect; sh

/-- `levelByte`. -/
theorem sh_levelByte : Sh levelByte := by
  unfold levelByte; sh

/-- `blockCrcByte`. -/
theorem sh_blockCrcByte (label next : Pc) : Sh (blockCrcByte label next) := by
  unfold blockCrcByte; sh

/-- `origPtrByte`. -/
theorem sh_origPtrByte (label : Pc) : Sh (origPtrByte label) := by
  unfold origPtrByte; sh

/-- `combinedCrcByte`. -/
theorem sh_combinedCrcByte (label : Pc) : Sh (combinedCrcByte label) := by
  unfold combinedCrcByte; sh

/-- `mapDone`. -/
theorem sh_mapDone : Sh mapDone := by
  unfold mapDone; sh

/-- `selectorsDone`. -/
theorem sh_selectorsDone : Sh selectorsDone := by
  unfold selectorsDone; sh

/-- `codingCheck`. -/
theorem sh_codingCheck : Sh codingCheck := by
  unfold codingCheck; sh

/-- `symHead`. -/
theorem sh_symHead : Sh symHead := by
  unfold symHead; sh

/-- `startSymbols`. -/
theorem sh_startSymbols : Sh startSymbols := by
  unfold startSymbols; sh

/-- `finishBlock`. -/
theorem sh_finishBlock : Sh finishBlock := by
  unfold finishBlock; sh

/-- `runEnd`. -/
theorem sh_runEnd : Sh runEnd := by
  unfold runEnd; sh

/-- `byteSym`. -/
theorem sh_byteSym : Sh byteSym := by
  unfold byteSym; sh

/-- `runDigit`. -/
theorem sh_runDigit : Sh runDigit := by
  unfold runDigit; sh

/-- `topOfLoop`. -/
theorem sh_topOfLoop : Sh topOfLoop := by
  unfold topOfLoop; sh

/-- `afterSym`. -/
theorem sh_afterSym (label2 : Pc) (sym : Nat) : Sh (afterSym label2 sym) := by
  unfold afterSym; sh

/-- `lookup`. -/
theorem sh_lookup (label2 : Pc) : Sh (lookup label2) := by
  unfold lookup; sh

/-- `symBits`. -/
theorem sh_symBits (label1 label2 : Pc) : Sh (symBits label1 label2) := by
  unfold symBits; sh

/-- `symBit`. -/
theorem sh_symBit (label2 : Pc) : Sh (symBit label2) := by
  unfold symBit; sh

/-- `groupDone`. -/
theorem sh_groupDone : Sh groupDone := by
  unfold groupDone; sh

/-- The arm `magic1`. -/
theorem sh_arm_magic1 : Sh (arm .magic1) := by
  unfold arm; sh

/-- The arm `magic2`. -/
theorem sh_arm_magic2 : Sh (arm .magic2) := by
  unfold arm; sh

/-- The arm `magic3`. -/
theorem sh_arm_magic3 : Sh (arm .magic3) := by
  unfold arm; sh

/-- The arm `magic4`. -/
theorem sh_arm_magic4 : Sh (arm .magic4) := by
  unfold arm; sh

/-- The arm `blkhdr1`. -/
theorem sh_arm_blkhdr1 : Sh (arm .blkhdr1) := by
  unfold arm; sh

/-- The arm `blkhdr2`. -/
theorem sh_arm_blkhdr2 : Sh (arm .blkhdr2) := by
  unfold arm; sh

/-- The arm `blkhdr3`. -/
theorem sh_arm_blkhdr3 : Sh (arm .blkhdr3) := by
  unfold arm; sh

/-- The arm `blkhdr4`. -/
theorem sh_arm_blkhdr4 : Sh (arm .blkhdr4) := by
  unfold arm; sh

/-- The arm `blkhdr5`. -/
theorem sh_arm_blkhdr5 : Sh (arm .blkhdr5) := by
  unfold arm; sh

/-- The arm `blkhdr6`. -/
theorem sh_arm_blkhdr6 : Sh (arm .blkhdr6) := by
  unfold arm; sh

/-- The arm `bcrc1`. -/
theorem sh_arm_bcrc1 : Sh (arm .bcrc1) := by
  unfold arm; sh

/-- The arm `bcrc2`. -/
theorem sh_arm_bcrc2 : Sh (arm .bcrc2) := by
  unfold arm; sh

/-- The arm `bcrc3`. -/
theorem sh_arm_bcrc3 : Sh (arm .bcrc3) := by
  unfold arm; sh

/-- The arm `bcrc4`. -/
theorem sh_arm_bcrc4 : Sh (arm .bcrc4) := by
  unfold arm; sh

/-- The arm `randbit`. -/
theorem sh_arm_randbit : Sh (arm .randbit) := by
  unfold arm; sh

/-- The arm `origptr1`. -/
theorem sh_arm_origptr1 : Sh (arm .origptr1) := by
  unfold arm; sh

/-- The arm `origptr2`. -/
theorem sh_arm_origptr2 : Sh (arm .origptr2) := by
  unfold arm; sh

/-- The arm `origptr3`. -/
theorem sh_arm_origptr3 : Sh (arm .origptr3) := by
  unfold arm; sh

/-- The arm `mapping1`. -/
theorem sh_arm_mapping1 : Sh (arm .mapping1) := by
  unfold arm; sh

/-- The arm `mapping2`. -/
theorem sh_arm_mapping2 : Sh (arm .mapping2) := by
  unfold arm
  refine sh_bind (sh_getBits _ _) fun uc => sh_bind (sh_modify _ (fun m => ?_) fun inp d m => ?_) ?_
  · dsimp only
    split <;> exact ⟨rfl, rfl, rfl⟩
  · change (if (m.j + 1 == 16) = true then _ else _) = move inp d (if _ then _ else _)
    by_cases h : (m.j + 1 == 16) = true
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  · sh

/-- The arm `selector1`. -/
theorem sh_arm_selector1 : Sh (arm .selector1) := by
  unfold arm; sh

/-- The arm `selector2`. -/
theorem sh_arm_selector2 : Sh (arm .selector2) := by
  unfold arm; sh

/-- The arm `selector3`. -/
theorem sh_arm_selector3 : Sh (arm .selector3) := by
  unfold arm; sh

/-- The arm `coding1`. -/
theorem sh_arm_coding1 : Sh (arm .coding1) := by
  unfold arm; sh

/-- The arm `coding2`. -/
theorem sh_arm_coding2 : Sh (arm .coding2) := by
  unfold arm; sh

/-- The arm `coding3`. -/
theorem sh_arm_coding3 : Sh (arm .coding3) := by
  unfold arm; sh

/-- The arm `mtf1`. -/
theorem sh_arm_mtf1 : Sh (arm .mtf1) := by
  unfold arm; sh

/-- The arm `mtf2`. -/
theorem sh_arm_mtf2 : Sh (arm .mtf2) := by
  unfold arm; sh

/-- The arm `mtf3`. -/
theorem sh_arm_mtf3 : Sh (arm .mtf3) := by
  unfold arm; sh

/-- The arm `mtf4`. -/
theorem sh_arm_mtf4 : Sh (arm .mtf4) := by
  unfold arm; sh

/-- The arm `mtf5`. -/
theorem sh_arm_mtf5 : Sh (arm .mtf5) := by
  unfold arm; sh

/-- The arm `mtf6`. -/
theorem sh_arm_mtf6 : Sh (arm .mtf6) := by
  unfold arm; sh

/-- The arm `endhdr2`. -/
theorem sh_arm_endhdr2 : Sh (arm .endhdr2) := by
  unfold arm; sh

/-- The arm `endhdr3`. -/
theorem sh_arm_endhdr3 : Sh (arm .endhdr3) := by
  unfold arm; sh

/-- The arm `endhdr4`. -/
theorem sh_arm_endhdr4 : Sh (arm .endhdr4) := by
  unfold arm; sh

/-- The arm `endhdr5`. -/
theorem sh_arm_endhdr5 : Sh (arm .endhdr5) := by
  unfold arm; sh

/-- The arm `endhdr6`. -/
theorem sh_arm_endhdr6 : Sh (arm .endhdr6) := by
  unfold arm; sh

/-- The arm `ccrc1`. -/
theorem sh_arm_ccrc1 : Sh (arm .ccrc1) := by
  unfold arm; sh

/-- The arm `ccrc2`. -/
theorem sh_arm_ccrc2 : Sh (arm .ccrc2) := by
  unfold arm; sh

/-- The arm `ccrc3`. -/
theorem sh_arm_ccrc3 : Sh (arm .ccrc3) := by
  unfold arm; sh

/-- The arm `ccrc4`. -/
theorem sh_arm_ccrc4 : Sh (arm .ccrc4) := by
  unfold arm; sh

/-- Every arm. -/
theorem sh_arm (pc : Pc) : Sh (arm pc) := by
  cases pc
  · exact sh_arm_magic1
  · exact sh_arm_magic2
  · exact sh_arm_magic3
  · exact sh_arm_magic4
  · exact sh_arm_blkhdr1
  · exact sh_arm_blkhdr2
  · exact sh_arm_blkhdr3
  · exact sh_arm_blkhdr4
  · exact sh_arm_blkhdr5
  · exact sh_arm_blkhdr6
  · exact sh_arm_bcrc1
  · exact sh_arm_bcrc2
  · exact sh_arm_bcrc3
  · exact sh_arm_bcrc4
  · exact sh_arm_randbit
  · exact sh_arm_origptr1
  · exact sh_arm_origptr2
  · exact sh_arm_origptr3
  · exact sh_arm_mapping1
  · exact sh_arm_mapping2
  · exact sh_arm_selector1
  · exact sh_arm_selector2
  · exact sh_arm_selector3
  · exact sh_arm_coding1
  · exact sh_arm_coding2
  · exact sh_arm_coding3
  · exact sh_arm_mtf1
  · exact sh_arm_mtf2
  · exact sh_arm_mtf3
  · exact sh_arm_mtf4
  · exact sh_arm_mtf5
  · exact sh_arm_mtf6
  · exact sh_arm_endhdr2
  · exact sh_arm_endhdr3
  · exact sh_arm_endhdr4
  · exact sh_arm_endhdr5
  · exact sh_arm_endhdr6
  · exact sh_arm_ccrc1
  · exact sh_arm_ccrc2
  · exact sh_arm_ccrc3
  · exact sh_arm_ccrc4

/-- The arms, one after the other. -/
theorem sh_go (fuel : Nat) (pc : Pc) : Sh (go fuel pc) := by
  induction fuel generalizing pc with
  | zero => exact sh_stop _
  | succ n ih => exact sh_bind (sh_arm pc) ih

/-- A call of the parser on a moved window ends the same way, and leaves the moved state. -/
theorem run_move (inp : ByteArray) (d : Nat) (m : Machine.State) (hm : m.pos ≤ m.inEnd)
    (ha : Agree inp d m) :
    Parser.run (move inp d m) = ((Parser.run m).1, move inp d (Parser.run m).2) := by
  have hf : (move inp d m).bsLive + 8 * ((move inp d m).inEnd - (move inp d m).pos) + 2 =
      m.bsLive + 8 * (m.inEnd - m.pos) + 2 := by
    simp only [move]
    omega
  have hpc : (move inp d m).pc = m.pc := rfl
  have h := (sh_go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc).comm inp d m hm ha
  unfold Parser.run
  simp only [hf, hpc, h]
  rcases (go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc).run.run m with ⟨_ | _, m'⟩ <;> rfl

/-- The loop of `BZ2_bzDecompress` on a moved window: the same status and bytes, and the moved
state. -/
theorem loop_move (inp : ByteArray) (d : Nat) (F : Nat) :
    ∀ (stage : Stage) (par : Machine.State) (out : Output.State) (cc : UInt32) (avail : Nat)
      (p : ByteArray), par.pos ≤ par.inEnd → Agree inp d par →
      loop F ⟨stage, move inp d par, out, cc⟩ avail p =
        ((loop F ⟨stage, par, out, cc⟩ avail p).1,
          { (loop F ⟨stage, par, out, cc⟩ avail p).2.1 with
            parser := move inp d (loop F ⟨stage, par, out, cc⟩ avail p).2.1.parser },
          (loop F ⟨stage, par, out, cc⟩ avail p).2.2) := by
  induction F with
  | zero => intros; rfl
  | succ F ih =>
    intro stage par out cc avail p hm ha
    cases stage with
    | halted status => simp only [loop]
    | idle => simp only [loop]
    | output =>
      have hs : (move inp d par).small = par.small := rfl
      rw [loop.eq_2, loop.eq_2]
      simp only [hs]
      split
      · rfl
      · split
        · split
          · rfl
          · exact ih .parsing { par with pc := .blkhdr1 } _ _ _ _ hm ha
        · rfl
    | parsing =>
      have hfr := Bzip2.Proofs.StreamInvariance.Chunks.Frame.run_frame par hm
      rw [loop.eq_2, loop.eq_2]
      simp only [run_move inp d par hm ha]
      rcases hr : Parser.run par with ⟨ret, m'⟩
      rw [hr] at hfr
      obtain ⟨h1, h2, h3, h4⟩ := hfr
      simp only at h1 h2 h3 h4
      have ha' : Agree inp d m' := fun i hi hi' => by
        rw [h1]
        exact ha i (by omega) (by omega)
      cases ret with
      | needInput => rfl
      | block o => exact ih .output m' _ _ _ _ h4 ha'
      | streamEnd =>
        have hc : (move inp d m').storedCombinedCRC = m'.storedCombinedCRC := rfl
        dsimp only
        rw [hc]
        split <;> rfl
      | dataError => rfl
      | dataErrorMagic => rfl
      | memError => rfl

/-- A call on the window of `n` bytes of `input` from `pos` on is the call on a copy of those
bytes, as `BZ2_bzRead` makes it from its buffer (`bzlib.c:1192-1202`). -/
theorem step_extract (s : Decompress.State) (input : ByteArray) (pos n availOut : Nat)
    (a : Alloc) (hn : pos + n ≤ input.size) :
    Decompress.step s (input.extract pos (pos + n)) availOut a =
      stepAt s input pos n availOut a := by
  obtain ⟨stage, par, out, cc⟩ := s
  have hsize : (input.extract pos (pos + n)).size = n := by
    rw [ByteArray.size_extract]
    omega
  let par' : Machine.State :=
    { par with inp := input.extract pos (pos + n), pos := 0, inEnd := n, alloc := a }
  have hmove : ({ par with inp := input, pos := pos, inEnd := pos + n, alloc := a } :
      Machine.State) = move input pos par' := by
    simp only [par', move, Nat.zero_add, Nat.add_comm n]
  have ha : Agree input pos par' := by
    intro i _ hi
    change i < n at hi
    change input.get! (i + pos) = (input.extract pos (pos + n)).get! i
    have h1 : i < (input.extract pos (pos + n)).size := by omega
    have h2 : i + pos < input.size := by omega
    have get!_of_lt : ∀ (b : ByteArray) (j : Nat) (h : j < b.size), b.get! j = b[j]'h := by
      intro b j h
      cases b with
      | mk data => exact getElem!_pos data j h
    rw [get!_of_lt _ _ h2, get!_of_lt _ _ h1, ByteArray.getElem_extract]
    simp only [Nat.add_comm]
  have he : min (pos + n) input.size = pos + n := Nat.min_eq_left hn
  have h0 : min (0 + n) n = n := by omega
  have hf : pos + n - pos = n := by omega
  have hl := loop_move input pos (2 * n + 4) stage par' out cc availOut ByteArray.empty
    (Nat.zero_le _) ha
  unfold Decompress.step stepAt
  dsimp only
  simp only [hsize, he, h0, hf, hmove, Nat.sub_zero]
  cases stage with
  | halted status => rfl
  | idle =>
    rw [hl]
    simp only [move, par', Nat.add_sub_cancel]
  | output =>
    rw [hl]
    simp only [move, par', Nat.add_sub_cancel]
  | parsing =>
    rw [hl]
    simp only [move, par', Nat.add_sub_cancel]

end Bzip2.Proofs.Stdio.Window

import fn.handle_compress.Calls
import fn.handle_compress.Lifted

/-!
# One pass of the lifted loop

`Goes` says that the lifted code does a step of the Oracle's loop. It gets from a label to `.bb6`,
the loop's head, when the Oracle goes on, and to `.bb93`, the return, when the Oracle stops, in a
memory that is `At` the Oracle's next state. There is a lemma for each of the parts of the pass:
`afterCopy` (`bzlib.c:383-398`), `inputPhase` (`bzlib.c:381-398`), `afterOut` (`bzlib.c:371-398`)
and `hcBody`, the whole.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv modeCode)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Handle (LS hcBody afterOut inputPhase afterCopy)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (mode_beq mode_bne)

/-- From `l` in `m` the run gets to `l'` in `m'` in at most `n` blocks, with any fuel on top. -/
def Reach (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

section
variable {E : Env} {l l1 l2 : Label} {m m1 m2 : Mem} {n n' : Nat}

theorem Reach.trans (h : Reach E n l m l1 m1) (h' : Reach E n' l1 m1 l2 m2) :
    Reach E (n + n') l m l2 m2 := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  exact ⟨k' + k, by omega, fun fuel => by rw [← Nat.add_assoc, e, e']⟩

theorem Reach.one (h : (step E l).run m = .ok (.jump l1, m1)) : Reach E 1 l m l1 m1 :=
  ⟨1, le_rfl, fun fuel => by rw [run_step_succ, h]⟩

theorem Reach.mono (h : Reach E n l m l1 m1) (hn : n ≤ n') : Reach E n' l m l1 m1 := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, hk.trans hn, e⟩

end

/-! ## Values -/

theorem or_byte (a b : BitVec 8) :
    ((a.setWidth 32 ||| b.setWidth 32).setWidth 8 : BitVec 8) = a ||| b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := a.isLt
  have h2 := b.isLt
  have h3 : a.toNat ||| b.toNat < 2 ^ 8 := Nat.or_lt_two_pow h1 h2
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or]
  rw [Nat.mod_eq_of_lt (h1.trans (by decide)), Nat.mod_eq_of_lt (h2.trans (by decide)),
    Nat.mod_eq_of_lt h3]

theorem or_zero_byte (a : BitVec 8) : a ||| 0 = a := BitVec.or_zero

theorem or_one_ne (a : BitVec 8) : a ||| 1 ≠ 0 := by
  intro h
  have := congrArg (BitVec.getLsbD · 0) h
  simp at this

theorem mode_code (md : Mode) :
    (BitVec.ofNat 32 (modeCode md) == 4#32) = (md == .finishing) ∧
    (BitVec.ofNat 32 (modeCode md) == 3#32) = (md == .flushing) ∧
    (BitVec.ofNat 32 (modeCode md) != 2#32) = (md != .running) := by
  cases md <;> decide

theorem expect_zero {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n == 0#32) = (n == 0) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl
    rfl

theorem slt_small {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_of_lt, BitVec.toInt_eq_toNat_of_lt]
  · simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp
  · simp only [BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_ofNat]; omega

theorem sle_small {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, BitVec.toInt_eq_toNat_of_lt, BitVec.toInt_eq_toNat_of_lt]
  · simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp
  · simp only [BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_ofNat]; omega

theorem flag_byte (c : Bool) :
    ((if c = true then (1 : BitVec 32) else 0).setWidth 8 : BitVec 8) = if c then 1 else 0 := by
  cases c <;> rfl

theorem flag_word (c : Bool) :
    (((if c = true then (1 : BitVec 8) else 0).setWidth 32 : BitVec 32) != 0) = c := by
  cases c <;> rfl

theorem state_word (c : Bool) :
    (BitVec.ofNat 32 (if c = true then 1 else 2) == 1#32) = c ∧
    (BitVec.ofNat 32 (if c = true then 1 else 2) == 2#32) = !c := by
  cases c <;> decide

/-! ## The pass -/

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
  {s0 : State} {m0 m m' : Mem} {s : State} {used : Nat} {out : ByteArray}

/-- The memory `m` and the two progress bytes at the state `y` of the Oracle's loop. -/
structure At (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) (s0 : State)
    (m0 : Mem) (y : LS) (a b : BitVec 8) (m : Mem) : Prop where
  good : Good E L B input A s0 m0 y.1 y.2.1 y.2.2.1 m
  progress : y.2.2.2 = true ↔ a ≠ 0 ∨ b ≠ 0

/-- The lifted code from `l` in `m` does what the Oracle's step `r` does, in at most `n` blocks. -/
def Goes (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) (s0 : State)
    (m0 : Mem) (n : Nat) (l : Label) (m : Mem) (r : Id (ForInStep LS)) : Prop :=
  ∃ a b m', At E L B input A s0 m0 (val r) a b m' ∧ Reach E n l m (match r.run with
    | .done _ => .bb93 (Bits.ofBitVec a) (Bits.ofBitVec b)
    | .yield _ => .bb6 (Bits.ofBitVec a) (Bits.ofBitVec b) L.state.ptr) m'

theorem Goes.after {n n' : Nat} {l l1 : Label} {m1 : Mem} {r : Id (ForInStep LS)}
    (h : Reach E n l m l1 m1) (g : Goes E L B input A s0 m0 n' l1 m1 r) :
    Goes E L B input A s0 m0 (n + n') l m r := by
  obtain ⟨a, b, m', h1, h2⟩ := g
  exact ⟨a, b, m', h1, h.trans h2⟩

theorem Goes.mono {n n' : Nat} {l : Label} {r : Id (ForInStep LS)}
    (g : Goes E L B input A s0 m0 n l m r) (h : n ≤ n') : Goes E L B input A s0 m0 n' l m r := by
  obtain ⟨a, b, m', h1, h2⟩ := g
  exact ⟨a, b, m', h1, h2.mono h⟩

theorem Goes.done {l : Label} {a b : BitVec 8} {y : LS} (h : At E L B input A s0 m0 y a b m')
    (r : Reach E 1 l m (.bb93 (Bits.ofBitVec a) (Bits.ofBitVec b)) m') :
    Goes E L B input A s0 m0 1 l m (pure (.done y)) := ⟨a, b, m', h, r⟩

/-- `.bb92` only jumps back to the loop's head. -/
theorem Goes.yield {l : Label} {a b : BitVec 8} {y : LS} (h : At E L B input A s0 m0 y a b m')
    (r : Reach E 1 l m (.bb92 (Bits.ofBitVec a) L.state.ptr (Bits.ofBitVec b)) m') :
    Goes E L B input A s0 m0 2 l m (pure (.yield y)) :=
  have e : Reach E 1 (.bb92 (Bits.ofBitVec a) L.state.ptr (Bits.ofBitVec b)) m'
      (.bb6 (Bits.ofBitVec a) (Bits.ofBitVec b) L.state.ptr) m' :=
    .one (by simp only [step, bb92, bits_simp, run_pure])
  ⟨a, b, m', h, r.trans e⟩

theorem expect_lt (g : Good E L B input A s0 m0 s used out m) : s.availInExpect < 2 ^ 32 :=
  g.inv.expect

/-- `bzlib.c:383-398`: after taking input. -/
theorem goes_copy (c : Callees E) (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312)
    (g : Good E L B input A s0 m0 s used out m) (hi : s.outputting = false)
    (hp : BZ2_compressBlock.PairRoom (nblockMax s.level) s.rl) (a b r : BitVec 8) {pr : Bool}
    (hpr : pr = true ↔ a ||| r ≠ 0 ∨ b ≠ 0)
    (hstop : nblockMax s.level ≤ s.rl.block.size ∨ used = input.size ∨
      (s.mode ≠ .running ∧ s.availInExpect = 0)) :
    ∃ l1, (∀ m1, (E.call "copy_input_until_stop" [.ptr L.state.ptr]).run m1 =
        .ok (.int 8 (Bits.ofBitVec r), m) →
        (step E (.bb54 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b))).run m1 =
          .ok (.jump l1, m)) ∧
      Goes E L B input A s0 m0 4 l1 m (afterCopy input s used out pr) := by
  obtain ⟨m8, m8'⟩ := g.mode_at
  have hl1 (m1 : Mem) (h : (E.call "copy_input_until_stop" [.ptr L.state.ptr]).run m1 =
        .ok (.int 8 (Bits.ofBitVec r), m)) :
      (step E (.bb54 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b))).run m1 =
        .ok (.jump (if (s.mode != .running) = true then
          .bb63 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r)) else
          .bb74 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r))), m) := by
    simp only [step, bb54, run_bind, h, Val.run_asInt, bits_simp, or_byte]
    rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, m8]
    dsimp only
    rw [m8']
    simp only [bits_simp, Bits.run_branch]
    rw [show (2 : BitVec 32) = 2#32 from rfl, (mode_code s.mode).2.2]
    cases (s.mode != Mode.running) <;> rfl
  refine ⟨_, hl1, ?_⟩
  -- `.bb74`: the block is full, or the input is used up
  have h74 (hne : ¬ (s.mode ≠ .running ∧ s.availInExpect = 0)) :
      Goes E L B input A s0 m0 3 (.bb74 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r))) m
        (afterCopy input s used out pr) := by
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := g.nblock_at
    have hb := g.inv.blockSize
    have hlv := g.inv.level
    have hm : nblockMax s.level < 2 ^ 31 := by unfold nblockMax; omega
    have hr : Reach E 1 (.bb74 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r))) m
        (if nblockMax s.level ≤ s.rl.block.size then
          .bb80 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r)) else
          .bb82 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r))) m := by
      apply Reach.one
      simp only [step, bb74, run_bind]
      rw [show ((108 : Int)) = ((108 : Nat) : Int) from rfl, n1]
      dsimp only
      rw [n2]
      dsimp only
      rw [show ((112 : Int)) = ((112 : Nat) : Int) from rfl, n3]
      dsimp only
      rw [n4]
      simp only [bits_simp, Bits.run_branch]
      rw [sle_small hm (by omega)]
      by_cases h : nblockMax s.level ≤ s.rl.block.size
      · simp only [h, decide_true, ↓reduceIte]; rfl
      · simp only [h, decide_false, ↓reduceIte]; rfl
    unfold afterCopy
    rw [ite_eq_right (by
      simp only [Bool.and_eq_true, mode_bne, beq_iff_eq]
      exact hne)]
    by_cases h : nblockMax s.level ≤ s.rl.block.size
    · rw [ite_eq_left h] at hr ⊢
      obtain ⟨m1, m2, k1, k2, k3, k4⟩ := call_close c g W hs hi 0 (by simp) (Or.inl h)
      refine Goes.after hr (Goes.yield (a := a ||| r) (b := b) ⟨k4, hpr⟩ (.one ?_))
      simp only [step, bb80, run_bind, k1]
      rw [show ((12 : Int)) = ((12 : Nat) : Int) from rfl, k2]
      dsimp only
      rw [k3]
      simp only [bits_simp, run_pure]
    · rw [ite_eq_right h] at hr ⊢
      have hu : used = input.size := by
        rcases hstop with h' | h' | h'
        · exact absurd h' h
        · exact h'
        · exact absurd h' hne
      rw [ite_eq_left (by rw [beq_iff_eq]; exact hu)]
      obtain ⟨a1, a2, a3, a4⟩ := g.avail_at W
      refine (Goes.after hr (Goes.done (a := a ||| r) (b := b) ⟨g, hpr⟩ (.one ?_))).mono
        (by decide)
      simp only [step, bb82, run_bind, a1, a2]
      rw [a3]
      dsimp only
      rw [a4, hu, Nat.sub_self]
      simp only [bits_simp, Bits.run_branch]
      rfl
  by_cases h1 : s.mode = .running
  · rw [ite_eq_right (by simp [h1, mode_bne])]
    exact (h74 fun h => h.1 h1).mono (by decide)
  · rw [ite_eq_left (by rw [mode_bne]; exact h1)]
    obtain ⟨e1, e2⟩ := g.expect_at h1
    have hr : Reach E 1 (.bb63 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r))) m
        (if (s.availInExpect == 0) = true then
          .bb67 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r)) else
          .bb74 L.state.ptr (Bits.ofBitVec b) (Bits.ofBitVec (a ||| r))) m := by
      apply Reach.one
      simp only [step, bb63, run_bind]
      rw [show ((16 : Int)) = ((16 : Nat) : Int) from rfl, e1]
      dsimp only
      rw [e2]
      simp only [bits_simp, Bits.run_branch]
      rw [show (0 : BitVec 32) = 0#32 from rfl, expect_zero (expect_lt g)]
      cases (s.availInExpect == 0) <;> rfl
    by_cases h2 : s.availInExpect = 0
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact h2)] at hr
      unfold afterCopy
      rw [ite_eq_left (by
        simp only [Bool.and_eq_true, mode_bne, beq_iff_eq]
        exact ⟨h1, h2⟩)]
      obtain ⟨m1, f1, f2⟩ := call_flush c g W hs hi hp ⟨h1, h2⟩
      obtain ⟨p1, p2⟩ := f2.mode_at
      obtain ⟨m2, m3, k1, k2, k3, k4⟩ := call_close c f2 W hs hi
        (if (s.mode == .finishing) = true then 1 else 0) (by
          cases h : (s.mode == Mode.finishing) with
          | false => simp
          | true => exact fun _ => ⟨(mode_beq _ _).mp h, h2, flushRL_rlEmpty s⟩)
        (Or.inr ⟨h1, h2⟩)
      have hv : ((if (s.mode == .finishing) = true then (1 : BitVec 8) else 0) != 0) =
          (s.mode == .finishing) := by cases (s.mode == Mode.finishing) <;> rfl
      rw [hv] at k4
      refine (Goes.after hr (Goes.yield (a := a ||| r) (b := b) ⟨k4, hpr⟩ (.one ?_))).mono
        (by decide)
      simp only [step, bb67, run_bind, f1]
      rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, p1]
      dsimp only
      rw [p2]
      simp only [bits_simp]
      rw [show (4 : BitVec 32) = 4#32 from rfl, (mode_code s.flushRL.mode).1, flag_byte,
        show s.flushRL.mode = s.mode from rfl, k1]
      dsimp only
      rw [show ((12 : Int)) = ((12 : Nat) : Int) from rfl, k2]
      dsimp only
      rw [k3]
      simp only [run_pure]
    · rw [ite_eq_right (by rw [beq_iff_eq]; exact h2)] at hr
      exact Goes.after hr (h74 fun h => h2 h.2)

/-- `bzlib.c:381-398`: from the test of `s->state == BZ_S_INPUT`. -/
theorem goes_input (c : Callees E) (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312)
    (g : Good E L B input A s0 m0 s used out m) (hi : s.outputting = false)
    (hf : s.rl.block.size < nblockMax s.level) (a b : BitVec 8) {pr : Bool}
    (hpr : pr = true ↔ a ≠ 0 ∨ b ≠ 0) :
    Goes E L B input A s0 m0 6 (.bb50 (Bits.ofBitVec b) L.state.ptr (Bits.ofBitVec a)) m
      (inputPhase input used s out pr) := by
  obtain ⟨s1, s2⟩ := g.state_at
  have h1 : Reach E 1 (.bb50 (Bits.ofBitVec b) L.state.ptr (Bits.ofBitVec a)) m
      (.bb54 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b)) m := by
    apply Reach.one
    simp only [step, bb50, run_bind]
    rw [show ((12 : Int)) = ((12 : Nat) : Int) from rfl, s1]
    dsimp only
    rw [s2, hi]
    simp only [bits_simp, Bits.run_branch]
    rfl
  obtain ⟨m', k1, k2⟩ := call_in c g W hs hi hf
  have F := fill_core s g.moved.used_le
  have J := fill_inv g.inv g.moved.used_le hf
  unfold inputPhase
  rw [ite_eq_left (by simp [hi])]
  revert k1 k2 F J
  generalize s.copyInput input used = r
  obtain ⟨n, t⟩ := r
  dsimp only
  intro k1 k2 F J
  obtain ⟨rl, e, ht⟩ := F.shape
  have tm : t.mode = s.mode := by rw [ht]
  have tl : t.level = s.level := by rw [ht]
  have hto : t.outputting = false := by rw [ht]; exact hi
  have hstop := F.stop
  rw [← tm, ← tl] at hstop
  have key (p : Bool) (hp : p = true ↔ a ||| (if 0 < n then 1 else 0) ≠ 0 ∨ b ≠ 0) :
      Goes E L B input A s0 m0 6 (.bb50 (Bits.ofBitVec b) L.state.ptr (Bits.ofBitVec a)) m
        (afterCopy input t (used + n) out p) := by
    obtain ⟨l1, j1, j2⟩ := goes_copy c W hs k2 hto (tl ▸ J.2) a b _ hp hstop
    exact Goes.after h1 (Goes.after (.one (j1 _ k1)) j2)
  by_cases hn : 0 < n
  · rw [ite_eq_left hn]
    refine key true ?_
    rw [ite_eq_left hn]
    exact ⟨fun _ => Or.inl (or_one_ne a), fun _ => rfl⟩
  · rw [ite_eq_right hn]
    refine key pr ?_
    rw [ite_eq_right hn, or_zero_byte]
    exact hpr

/-- `bzlib.c:371-398`: after copying out. -/
theorem goes_out (c : Callees E) (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312)
    (g : Good E L B input A s0 m0 s used out m) (ho : s.outputting = true) (a b r : BitVec 8)
    {pr : Bool} (hpr : pr = true ↔ a ≠ 0 ∨ b ||| r ≠ 0)
    (hN : (val (afterOut input used s out pr)).1.blockNo < 2 ^ 31) {m1 : Mem}
    (h : (E.call "copy_output_until_stop" [.ptr L.state.ptr]).run m1 =
      .ok (.int 8 (Bits.ofBitVec r), m)) :
    Goes E L B input A s0 m0 13 (.bb10 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b)) m1
      (afterOut input used s out pr) := by
  obtain ⟨os, ob, rp⟩ := g.rep
  have hz := (rp.output ho).count
  have hpos := g.inv.pos
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := g.pos_at ho
  have hat : At E L B input A s0 m0 (s, used, out, pr) a (b ||| r) m := ⟨g, hpr⟩
  have h10 : Reach E 1 (.bb10 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b)) m1
      (if s.stateOutPos < s.zbits.size then
        .bb93 (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
        .bb22 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m := by
    apply Reach.one
    simp only [step, bb10, run_bind, h, Val.run_asInt, bits_simp, or_byte]
    rw [show ((120 : Int)) = ((120 : Nat) : Int) from rfl, p1]
    dsimp only
    rw [p2]
    dsimp only
    rw [show ((116 : Int)) = ((116 : Nat) : Int) from rfl, p3]
    dsimp only
    rw [p4]
    simp only [bits_simp, Bits.run_branch]
    rw [slt_small (by omega) hz]
    by_cases h : s.stateOutPos < s.zbits.size
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, ↓reduceIte]; rfl
  revert hN
  unfold afterOut
  by_cases h1 : s.stateOutPos < s.zbits.size
  · rw [ite_eq_left h1] at h10 ⊢
    exact fun _ => (Goes.done hat h10).mono (by decide)
  rw [ite_eq_right h1] at h10 ⊢
  -- `isempty_RL`, in `.bb30` and `.bb44`
  have h30 {s' : State} {m' : Mem} (g' : Good E L B input A s0 m0 s' used out m') :
      Reach E 1 (.bb30 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m'
        (if s'.rlEmpty = true then .bb93 (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
          .bb35 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m' ∧
      Reach E 1 (.bb44 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m'
        (if s'.rlEmpty = true then .bb93 (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
          .bb50 (Bits.ofBitVec (b ||| r)) L.state.ptr (Bits.ofBitVec a)) m' := by
    have e := call_empty c g' hs
    constructor <;> apply Reach.one
    · simp only [step, bb30, run_bind, e, Val.run_asInt, bits_simp, Bits.run_branch, flag_word]
      cases s'.rlEmpty <;> rfl
    · simp only [step, bb44, run_bind, e, Val.run_asInt, bits_simp, Bits.run_branch, flag_word]
      cases s'.rlEmpty <;> rfl
  -- `s->avail_in_expect == 0`, in `.bb26` and `.bb40`
  have h26 {s' : State} {m' : Mem} (g' : Good E L B input A s0 m0 s' used out m')
      (hm : s'.mode ≠ .running) :
      Reach E 1 (.bb26 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m'
        (if (s'.availInExpect == 0) = true then
          .bb30 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
          .bb35 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m' ∧
      Reach E 1 (.bb40 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m'
        (if (s'.availInExpect == 0) = true then
          .bb44 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
          .bb50 (Bits.ofBitVec (b ||| r)) L.state.ptr (Bits.ofBitVec a)) m' := by
    obtain ⟨e1, e2⟩ := g'.expect_at hm
    constructor <;> apply Reach.one
    · simp only [step, bb26, run_bind]
      rw [show ((16 : Int)) = ((16 : Nat) : Int) from rfl, e1]
      dsimp only
      rw [e2]
      simp only [bits_simp, Bits.run_branch]
      rw [show (0 : BitVec 32) = 0#32 from rfl, expect_zero (expect_lt g')]
      cases (s'.availInExpect == 0) <;> rfl
    · simp only [step, bb40, run_bind]
      rw [show ((16 : Int)) = ((16 : Nat) : Int) from rfl, e1]
      dsimp only
      rw [e2]
      simp only [bits_simp, Bits.run_branch]
      rw [show (0 : BitVec 32) = 0#32 from rfl, expect_zero (expect_lt g')]
      cases (s'.availInExpect == 0) <;> rfl
  -- `s->mode == BZ_M_FINISHING`
  have h22 : Reach E 1 (.bb22 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m
      (if (s.mode == .finishing) = true then
        .bb26 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
        .bb35 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m := by
    obtain ⟨e1, e2⟩ := g.mode_at
    apply Reach.one
    simp only [step, bb22, run_bind]
    rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, e1]
    dsimp only
    rw [e2]
    simp only [bits_simp, Bits.run_branch]
    rw [show (4 : BitVec 32) = 4#32 from rfl, (mode_code s.mode).1]
    cases (s.mode == Mode.finishing) <;> rfl
  -- the way to the new block
  have h35 (hne : ¬ (s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true)) :
      Reach E 4 (.bb10 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b)) m1
        (.bb35 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m := by
    by_cases f1 : s.mode = .finishing
    · rw [ite_eq_left ((mode_beq _ _).mpr f1)] at h22
      have h26' := (h26 g (by rw [f1]; decide)).1
      by_cases f2 : s.availInExpect = 0
      · rw [ite_eq_left (by rw [beq_iff_eq]; exact f2)] at h26'
        have h30' := (h30 g).1
        rw [ite_eq_right (fun f3 => hne ⟨f1, f2, f3⟩)] at h30'
        exact ((h10.trans h22).trans h26').trans h30'
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact f2)] at h26'
        exact ((h10.trans h22).trans h26').mono (by decide)
    · rw [ite_eq_right (by rw [mode_beq]; exact f1)] at h22
      exact (h10.trans h22).mono (by decide)
  by_cases h2 : (s.mode == .finishing && s.availInExpect == 0 && s.rlEmpty) = true
  · rw [ite_eq_left h2]
    simp only [Bool.and_eq_true, mode_beq, beq_iff_eq] at h2
    obtain ⟨⟨f1, f2⟩, f3⟩ := h2
    rw [ite_eq_left ((mode_beq _ _).mpr f1)] at h22
    have h26' := (h26 g (by rw [f1]; decide)).1
    rw [ite_eq_left (by rw [beq_iff_eq]; exact f2)] at h26'
    have h30' := (h30 g).1
    rw [ite_eq_left f3] at h30'
    exact fun _ => (Goes.after ((h10.trans h22).trans h26') (Goes.done hat h30')).mono (by decide)
  rw [ite_eq_right h2]
  simp only [Bool.and_eq_true, mode_beq, beq_iff_eq] at h2
  have hne : ¬ (s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true) :=
    fun h => h2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  intro hN
  have hN' : s.blockNo + 1 < 2 ^ 31 := by
    refine Nat.lt_of_le_of_lt ?_ hN
    split
    · exact le_rfl
    · have := g.inv.level
      exact (pass_input (s := s.prepareNewBlock) ⟨g.moved.used_le, g.mode, this.1, fun _ => by
        show 0 < nblockMax s.level
        exact nblockMax_pos g.inv⟩ rfl).number
  obtain ⟨m2, m3, k1, k2, k3, k4⟩ := call_prepare c g W hs ho hN' hne (by omega)
  have hat' : At E L B input A s0 m0 (s.prepareNewBlock, used, out, pr) a (b ||| r) m3 := ⟨k4, hpr⟩
  have h35' : Reach E 1 (.bb35 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r))) m
      (if (s.prepareNewBlock.mode == .flushing) = true then
        .bb40 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec (b ||| r)) else
        .bb50 (Bits.ofBitVec (b ||| r)) L.state.ptr (Bits.ofBitVec a)) m3 := by
    obtain ⟨e1, e2⟩ := k4.mode_at
    apply Reach.one
    simp only [step, bb35, run_bind, k1]
    rw [show ((12 : Int)) = ((12 : Nat) : Int) from rfl, k2]
    dsimp only
    rw [k3]
    dsimp only
    rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, e1]
    dsimp only
    rw [e2]
    simp only [bits_simp, Bits.run_branch]
    rw [show (3 : BitVec 32) = 3#32 from rfl, (mode_code s.prepareNewBlock.mode).2.1]
    cases (s.prepareNewBlock.mode == Mode.flushing) <;> rfl
  have hin : Goes E L B input A s0 m0 6
      (.bb50 (Bits.ofBitVec (b ||| r)) L.state.ptr (Bits.ofBitVec a)) m3
      (inputPhase input used s.prepareNewBlock out pr) :=
    goes_input c W hs k4 rfl (show 0 < nblockMax s.level from nblockMax_pos g.inv) a (b ||| r) hpr
  by_cases h3 : (s.prepareNewBlock.mode == .flushing && s.prepareNewBlock.availInExpect == 0 &&
      s.prepareNewBlock.rlEmpty) = true
  · rw [ite_eq_left h3]
    simp only [Bool.and_eq_true, mode_beq, beq_iff_eq] at h3
    obtain ⟨⟨f1, f2⟩, f3⟩ := h3
    rw [ite_eq_left ((mode_beq _ _).mpr f1)] at h35'
    have h40 := (h26 k4 (by rw [f1]; decide)).2
    rw [ite_eq_left (by rw [beq_iff_eq]; exact f2)] at h40
    have h44 := (h30 k4).2
    rw [ite_eq_left f3] at h44
    exact (Goes.after (((h35 hne).trans h35').trans h40) (Goes.done hat' h44)).mono (by decide)
  · rw [ite_eq_right h3]
    simp only [Bool.and_eq_true, mode_beq, beq_iff_eq] at h3
    by_cases f1 : s.prepareNewBlock.mode = .flushing
    · rw [ite_eq_left ((mode_beq _ _).mpr f1)] at h35'
      have h40 := (h26 k4 (by rw [f1]; decide)).2
      by_cases f2 : s.prepareNewBlock.availInExpect = 0
      · rw [ite_eq_left (by rw [beq_iff_eq]; exact f2)] at h40
        have h44 := (h30 k4).2
        rw [ite_eq_right (fun f3 => h3 ⟨⟨f1, f2⟩, f3⟩)] at h44
        exact Goes.after ((((h35 hne).trans h35').trans h40).trans h44) hin
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact f2)] at h40
        exact (Goes.after (((h35 hne).trans h35').trans h40) hin).mono (by decide)
    · rw [ite_eq_right (by rw [mode_beq]; exact f1)] at h35'
      exact (Goes.after ((h35 hne).trans h35') hin).mono (by decide)

/-- Blocks of one pass, at most. -/
def passBlocks : Nat := 14

/-- **One pass** (`bzlib.c:369-398`). -/
theorem goes_pass (c : Callees E) (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312)
    {x : LS} (t : Tame input x) {a b : BitVec 8} (h : At E L B input A s0 m0 x a b m)
    (hN : (val (hcBody input A () x)).1.blockNo < 2 ^ 31) :
    Goes E L B input A s0 m0 passBlocks (.bb6 (Bits.ofBitVec a) (Bits.ofBitVec b) L.state.ptr) m
      (hcBody input A () x) := by
  obtain ⟨s, used, out, pr⟩ := x
  obtain ⟨g, hpr⟩ := h
  dsimp only at g hpr
  obtain ⟨s1, s2⟩ := g.state_at
  have h6 : Reach E 1 (.bb6 (Bits.ofBitVec a) (Bits.ofBitVec b) L.state.ptr) m
      (if s.outputting = true then
        .bb10 L.state.ptr (Bits.ofBitVec a) (Bits.ofBitVec b) else
        .bb50 (Bits.ofBitVec b) L.state.ptr (Bits.ofBitVec a)) m := by
    apply Reach.one
    simp only [step, bb6, run_bind]
    rw [show ((12 : Int)) = ((12 : Nat) : Int) from rfl, s1]
    dsimp only
    rw [s2]
    simp only [bits_simp, Bits.run_branch]
    rw [show (1 : BitVec 32) = 1#32 from rfl, (state_word s.outputting).1]
    cases s.outputting <;> rfl
  revert hN
  unfold hcBody
  dsimp only
  by_cases ho : s.outputting = true
  · rw [ite_eq_left ho] at h6 ⊢
    generalize hn : min (A - out.size) (s.zbits.size - s.stateOutPos) = n
    obtain ⟨m1, k1, k2, k3⟩ := call_out c g W hs ho hn.symm
    by_cases h0 : 0 < n
    · rw [ite_eq_left h0] at k1 ⊢
      intro hN
      exact Goes.after h6 (goes_out c W hs (k2 h0) ho a b 1
        ⟨fun _ => Or.inr (or_one_ne b), fun _ => rfl⟩ hN k1)
    · rw [ite_eq_right h0] at k1 ⊢
      obtain rfl := k3 (by omega)
      intro hN
      exact Goes.after h6 (goes_out c W hs g ho a b 0 (by rw [or_zero_byte]; exact hpr) hN k1)
  · rw [ite_eq_right ho] at h6 ⊢
    have hi : s.outputting = false := by simpa using ho
    exact fun _ => (Goes.after h6 (goes_input c W hs g hi (t.room hi) a b hpr)).mono (by decide)

end

end Bzip2.Bridge.Fn.handle_compress

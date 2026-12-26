import fn.mainSort.Radix
import Mathlib.Data.Nat.Bitwise

/-!
# The entry and exit of the main bucket loop

The head of the main loop is block `bb357` (`blocksort.c:868`).  These
transitions isolate its signed loop test before the sorting and scanning
blocks.  They apply to the memory of any `LoopAt`, including memories with
dead stack objects left by earlier calls.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort

/-- The first block of trip `i`, after the loop test. -/
def bucketEntry (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32) (i q : Nat) : Label :=
  .bb359 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
    (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
    (.mem (m.size + 2) 0) (.mem (m.size + 3) 0) (BitVec.ofNat 32 i) (BitVec.ofNat 32 q)

/-- The head of the small-bucket loop, with the selected big bucket `ss`. -/
def smallBucketHead (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32)
    (i q ss : Nat) : Label :=
  .bb363 (0 : BitVec 32) (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
    (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)
    (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
    (.mem (m.size + 3) 0) (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)

/-- The small-bucket loop at its `j`-th test. -/
def smallBucketAt (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32)
    (i q ss j : Nat) : Label :=
  .bb363 (BitVec.ofNat 32 j) (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
    (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)
    (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
    (.mem (m.size + 3) 0) (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)

theorem smallBucketHead_eq_at (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32)
    (i q ss : Nat) : smallBucketHead m A w verb i q ss =
      smallBucketAt m A w verb i q ss 0 := rfl

/-- The diagonal bucket `[ss, ss]` is skipped by step 1: the guard and
comparison advance `j` without touching memory (`blocksort.c:886-907`). -/
theorem small_bucket_skips_diagonal (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss : Nat) (hss : ss < 256) :
    Reach E (smallBucketAt m A w verb i q ss ss) mm
      (smallBucketAt m A w verb i q ss (ss + 1)) mm := by
  have hguard : Reach E (smallBucketAt m A w verb i q ss ss) mm
      (.bb365 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 q)) mm := by
    apply Reach.one
    unfold smallBucketAt
    change (bb363 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
    unfold bb363
    rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 ss 255 (by omega) (by omega)]
    simp only [show decide (ss ≤ 255) = true from by simp [show ss ≤ 255 by omega],
      run_bind, Bits.run_branch]
    rfl
  apply hguard.trans
  have hcompare : Reach E
      (.bb365 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ss)
        (BitVec.ofNat 32 q)) mm
      (.bb409 (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb
        (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ss)) mm := by
    apply Reach.one
    change (bb365 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
    simp only [bb365, Bits.ne_ofBitVec, bne_self_eq_false, run_bind, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, Bits.phi_ofBitVec, run_pure]
  apply hcompare.trans
  apply Reach.one
  change (bb409 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  simp only [bb409, run_bind, run_addN ss 1 (by omega) true mm,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    BitVec.ofNat_add, Bits.phi_ofBitVec, run_pure, smallBucketAt]

/-- A non-diagonal small bucket enters the `ftab` test of step 1
(`blocksort.c:886-889`).  This step does not touch memory. -/
theorem small_bucket_non_diagonal (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss j : Nat) (hss : ss < 256) (hj : j < 256)
    (hne : j ≠ ss) :
    Reach E (smallBucketAt m A w verb i q ss j) mm
      (.bb367 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q)) mm := by
  have hguard : BitVec.sle (BitVec.ofNat 32 j) (255 : BitVec 32) = true := by
    rw [show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 j 255 (by omega) (by omega)]
    simp [show j ≤ 255 by omega]
  have hneq : (BitVec.ofNat 32 j != BitVec.ofNat 32 ss) = true := by
    apply bne_iff_ne.mpr
    intro heq
    have heq' := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ss < 2 ^ 32)] at heq'
    exact hne heq'
  have henter : Reach E (smallBucketAt m A w verb i q ss j) mm
      (.bb365 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q)) mm := by
    apply Reach.one
    unfold smallBucketAt
    change (bb363 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
    simp only [bb363, Bits.sle_ofBitVec, hguard, run_bind, Bits.run_branch,
      ↓reduceIte, run_pure]
  apply henter.trans
  apply Reach.one
  change (bb365 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  simp only [bb365, Bits.ne_ofBitVec, hneq, run_bind, Bits.run_branch,
    ↓reduceIte, run_pure]

/-- The shifted bucket number in the lifted `ftab` lookup (`blocksort.c:887`). -/
theorem bucket_shift (ss : Nat) :
    BitVec.ofNat 32 ss <<< (8 : BitVec 32).toNat = BitVec.ofNat 32 (ss * 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (8 : BitVec 32).toNat = 8 from rfl]
  omega

/-- With the block size below `SETMASK`, the marker bit in an `ftab` word is exactly
the Oracle's small-bucket flag (`blocksort.c:886-889`). -/
theorem bucket_mask_eq_flag (c : Nat) (hc : c < 2097152) (flag : Bool) :
    ((BitVec.ofNat 32 (c + if flag then 2097152 else 0) &&&
      (2097152 : BitVec 32)) != 0) = flag := by
  have hbit : (c + if flag then 2097152 else 0).testBit 21 = flag := by
    cases flag with
    | false => simp [Nat.testBit_lt_two_pow (show c < 2 ^ 21 by omega)]
    | true =>
      change (c + 2097152).testBit 21 = true
      rw [Nat.add_comm, show (2097152 : Nat) = 2 ^ 21 from rfl,
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show c < 2 ^ 21 by omega)]
      rfl
  have hval : (BitVec.ofNat 32 (c + if flag then 2097152 else 0) &&&
      (2097152 : BitVec 32)).toNat = if flag then 2097152 else 0 := by
    have hbound : c + (if flag then 2097152 else 0) < 2 ^ 32 := by
      cases flag <;> simp_all <;> omega
    have hbit' : (c + if flag then 2 ^ 21 else 0).testBit 21 = flag := by
      simpa only [show (2097152 : Nat) = 2 ^ 21 from rfl] using hbit
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (2097152 : BitVec 32).toNat = 2097152 from rfl,
      Nat.mod_eq_of_lt hbound,
      show (2097152 : Nat) = 2 ^ 21 from rfl, Nat.and_two_pow, hbit']
    cases flag <;> decide
  cases flag with
  | false =>
    have heq : (BitVec.ofNat 32 (c + if false then 2097152 else 0) &&&
        (2097152 : BitVec 32)) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa using hval
    simpa [heq]
  | true =>
    have hne : (BitVec.ofNat 32 (c + if true then 2097152 else 0) &&&
        (2097152 : BitVec 32)) ≠ 0 := by
      intro heq
      have hzero := congrArg BitVec.toNat heq
      rw [hval] at hzero
      norm_num at hzero
    simpa [hne]

/-- The lifted step-1 test reads `ftab[ss * 256 + j]` and enters the marking block
when its `SETMASK` bit is present (`blocksort.c:887-905`). -/
theorem bucket_ftab_marked (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss j v : Nat) (hss : ss < 256) (hj : j < 256)
    (B : Array Byte) (hB : Has mm A.fb B) (hsize : 4 * 65537 ≤ B.size)
    (hc : Cell 32 B 0 (ss * 256 + j) v)
    (hmask : (BitVec.ofNat 32 v &&& (2097152 : BitVec 32)) ≠ 0) :
    Reach E
      (.bb367 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q)) mm
      (.bb403 (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size)
        verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 (ss * 256 + j))) mm := by
  have hg : (gep (.mem A.fb 0) [((ss * 256 + j : Nat) : Int) * 4]).run mm =
      .ok (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hl : (load 32 (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), mm) :=
    run_load_cell hB hc (by omega) (by omega) (by omega)
  have hb : (BitVec.ofNat 32 v &&& (2097152 : BitVec 32) != 0) = true :=
    bne_iff_ne.mpr hmask
  apply Reach.one
  change (bb367 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  simp only [bb367, run_bind, run_shl (a := BitVec.ofNat 32 ss)
    (b := (8 : BitVec 32)) (by decide), bucket_shift ss,
    run_addN (ss * 256) j (by omega) true mm,
    run_index_sext (ss * 256 + j) (by omega) mm, hg, hl,
    Bits.and_ofBitVec, Bits.ne_ofBitVec, hb, Bits.run_branch,
    ↓reduceIte, Bits.phi_ofBitVec, run_pure]

/-- When `SETMASK` is absent, the lifted step-1 test enters the small-bucket
range calculation (`blocksort.c:887-892`). -/
theorem bucket_ftab_unmarked (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss j v : Nat) (hss : ss < 256) (hj : j < 256)
    (B : Array Byte) (hB : Has mm A.fb B) (hsize : 4 * 65537 ≤ B.size)
    (hc : Cell 32 B 0 (ss * 256 + j) v)
    (hmask : (BitVec.ofNat 32 v &&& (2097152 : BitVec 32)) = 0) :
    Reach E
      (.bb367 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q)) mm
      (.bb375 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q) (BitVec.ofNat 32 (ss * 256 + j))) mm := by
  have hg : (gep (.mem A.fb 0) [((ss * 256 + j : Nat) : Int) * 4]).run mm =
      .ok (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hl : (load 32 (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), mm) :=
    run_load_cell hB hc (by omega) (by omega) (by omega)
  have hb : (BitVec.ofNat 32 v &&& (2097152 : BitVec 32) != 0) = false := by
    rw [hmask]
    rfl
  apply Reach.one
  change (bb367 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  simp only [bb367, run_bind, run_shl (a := BitVec.ofNat 32 ss)
    (b := (8 : BitVec 32)) (by decide), bucket_shift ss,
    run_addN (ss * 256) j (by omega) true mm,
    run_index_sext (ss * 256 + j) (by omega) mm, hg, hl,
    Bits.and_ofBitVec, Bits.ne_ofBitVec, hb, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-- At a loop head, the marker bit loaded by `bb367` agrees with the Oracle's
small-bucket flag. The count is at most the block length, below `SETMASK`
(`blocksort.c:833`, `blocksort.c:887-889`). -/
theorem bucket_ftab_marker_from_loop (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState)
    (h : Hyps E m A O w wf) (hat : LoopAt E m A O w wf i q s mm)
    (ss j : Nat) (hss : ss < 256) (hj : j < 256) :
    ∃ B, Has mm A.fb B ∧ 4 * 65537 ≤ B.size ∧
      Cell 32 B 0 (ss * 256 + j)
        ((Model.counts w)[ss * 256 + j]! +
          if s.2.2.2.2.1[ss * 256 + j]! then 2097152 else 0) ∧
      ((BitVec.ofNat 32 ((Model.counts w)[ss * 256 + j]! +
        if s.2.2.2.2.1[ss * 256 + j]! then 2097152 else 0) &&&
        (2097152 : BitVec 32)) != 0) = s.2.2.2.2.1[ss * 256 + j]! := by
  let sb := ss * 256 + j
  have hsb : sb < 65536 := by dsimp [sb]; omega
  have hc : (Model.counts w)[sb]! < 2097152 := by
    rw [hat.counts.2 sb (by omega)]
    have hn := h.n_le
    have he := List.countP_le_length (l := List.range w.size)
      (p := fun x => decide (Basic.key2 w x < sb))
    simp only [List.length_range] at he
    omega
  obtain ⟨X, dead, rfl, -, hX⟩ := hat.memory
  have hB : Has (mem E m A X ++ dead) A.fb X.F := by
    obtain ⟨o, ho, hl, hw, hb⟩ := (has_all h X).F
    exact ⟨o, by rw [Array.getElem?_append_left (lt_size_of_get? ho)]; exact ho,
      hl, hw, hb⟩
  have hsize : 4 * 65537 ≤ X.F.size := by
    have := hX.ftab.1
    simpa [Words, ftabWords] using this
  have hcell := hX.ftab.2 sb (by simp [ftabWords]; omega)
  have hval : (ftabWords (Model.counts w) s.2.2.2.2.1)[sb]! =
      (Model.counts w)[sb]! +
        if s.2.2.2.2.1[sb]! then 2097152 else 0 := by
    rw [getElem!_pos _ sb (by simp [ftabWords]; omega)]
    simp [ftabWords]
  rw [hval] at hcell
  exact ⟨X.F, hB, hsize, hcell, bucket_mask_eq_flag _ hc _⟩

set_option maxRecDepth 2048 in
/-- A previously completed small bucket takes the marked branch of the lifted
step-1 test (`blocksort.c:886-889`). -/
theorem bucket_marked_from_loop (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState) (verb : BitVec 32)
    (h : Hyps E m A O w wf) (hat : LoopAt E m A O w wf i q s mm)
    (ss j : Nat) (hss : ss < 256) (hj : j < 256)
    (hmarked : s.2.2.2.2.1[ss * 256 + j]! = true) :
    Reach E
      (.bb367 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q)) mm
      (.bb403 (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size)
        verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 (ss * 256 + j))) mm := by
  obtain ⟨B, hB, hsize, hcell, hmask⟩ :=
    bucket_ftab_marker_from_loop E m mm A O w wf i q s h hat ss j hss hj
  rw [hmarked] at hmask
  have hn : (BitVec.ofNat 32 ((Model.counts w)[ss * 256 + j]! +
      if s.2.2.2.2.1[ss * 256 + j]! then 2097152 else 0) &&&
      (2097152 : BitVec 32)) ≠ 0 := by
    rw [hmarked]
    intro he
    rw [he] at hmask
    contradiction
  exact bucket_ftab_marked E m mm A w verb i q ss j _ hss hj B hB hsize hcell hn

set_option maxRecDepth 2048 in
/-- An unfinished small bucket reaches the lifted range test in `bb375`
(`blocksort.c:887-892`). -/
theorem bucket_unmarked_from_loop (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState) (verb : BitVec 32)
    (h : Hyps E m A O w wf) (hat : LoopAt E m A O w wf i q s mm)
    (ss j : Nat) (hss : ss < 256) (hj : j < 256)
    (hunmarked : s.2.2.2.2.1[ss * 256 + j]! = false) :
    Reach E
      (.bb367 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q)) mm
      (.bb375 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q) (BitVec.ofNat 32 (ss * 256 + j))) mm := by
  obtain ⟨B, hB, hsize, hcell, hmask⟩ :=
    bucket_ftab_marker_from_loop E m mm A O w wf i q s h hat ss j hss hj
  rw [hunmarked] at hmask
  have hz : (BitVec.ofNat 32 ((Model.counts w)[ss * 256 + j]! +
      if s.2.2.2.2.1[ss * 256 + j]! then 2097152 else 0) &&&
      (2097152 : BitVec 32)) = 0 := by
    rw [hunmarked]
    by_contra he
    have hb : (BitVec.ofNat 32 ((Model.counts w)[ss * 256 + j]! +
        if false then 2097152 else 0) &&& (2097152 : BitVec 32) != 0) = true :=
      bne_iff_ne.mpr he
    rw [hb] at hmask
    contradiction
  exact bucket_ftab_unmarked E m mm A w verb i q ss j _ hss hj B hB hsize hcell hz

/-! ## The unmarked bucket's range test -/

/-- When the signed range comparison is false, the lifted range test skips
`mainQSort3` (`blocksort.c:889-892`). The values may include the marker bit;
the lifted block clears it before comparing. -/
theorem bucket_range_skips_sort (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss j v0 v1 : Nat) (hss : ss < 256) (hj : j < 256)
    (B : Array Byte) (hB : Has mm A.fb B) (hsize : 4 * 65537 ≤ B.size)
    (hc0 : Cell 32 B 0 (ss * 256 + j) v0)
    (hc1 : Cell 32 B 0 (ss * 256 + j + 1) v1)
    (hsmall : BitVec.slt
      (BitVec.ofNat 32 v0 &&& BitVec.ofInt 32 (-2097153))
      ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - 1) = false) :
    Reach E
      (.bb375 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q) (BitVec.ofNat 32 (ss * 256 + j))) mm
      (.bb403 (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size)
        verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 (ss * 256 + j))) mm := by
  have hg0 : (gep (.mem A.fb 0) [((ss * 256 + j : Nat) : Int) * 4]).run mm =
      .ok (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hg1 : (gep (.mem A.fb 0) [((ss * 256 + j + 1 : Nat) : Int) * 4]).run mm =
      .ok (.mem A.fb (((ss * 256 + j + 1 : Nat) * 4 : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hl0 : (load 32 (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v0), mm) :=
    run_load_cell hB hc0 (by omega) (by omega) (by omega)
  have hl1 : (load 32 (.mem A.fb (((ss * 256 + j + 1 : Nat) * 4 : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v1), mm) :=
    run_load_cell hB hc1 (by omega) (by omega) (by omega)
  have hs : (sub false false
      (Bits.ofBitVec (BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)))
      (Bits.ofBitVec (BitVec.ofNat 32 1))).run mm =
      .ok (Bits.ofBitVec ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - 1), mm) :=
    run_sub (by simp) (by simp)
  have hsmall' : BitVec.slt
      (BitVec.ofNat 32 v0 &&& BitVec.ofInt 32 (-2097153))
      ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - BitVec.ofNat 32 1) = false :=
    hsmall
  apply Reach.one
  change (bb375 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  simp only [bb375, run_bind, run_index_sext (ss * 256 + j) (by omega) mm,
    hg0, hl0, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    run_addN (ss * 256 + j) 1 (by omega) true mm,
    run_index_sext (ss * 256 + j + 1) (by omega) mm, hg1, hl1,
    Bits.and_ofBitVec, hs, Bits.slt_ofBitVec,
    hsmall', Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
    Bits.phi_ofBitVec, run_pure]

/-- When the signed range comparison is true, the lifted range test enters
the optional printing block before `mainQSort3` (`blocksort.c:889-900`). -/
theorem bucket_range_enters_sort (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss j v0 v1 : Nat) (hss : ss < 256) (hj : j < 256)
    (B : Array Byte) (hB : Has mm A.fb B) (hsize : 4 * 65537 ≤ B.size)
    (hc0 : Cell 32 B 0 (ss * 256 + j) v0)
    (hc1 : Cell 32 B 0 (ss * 256 + j + 1) v1)
    (hlarge : BitVec.slt
      (BitVec.ofNat 32 v0 &&& BitVec.ofInt 32 (-2097153))
      ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - 1) = true) :
    Reach E
      (.bb375 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q) (BitVec.ofNat 32 (ss * 256 + j))) mm
      (.bb387 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 j)
        (BitVec.ofNat 32 q) (BitVec.ofNat 32 (ss * 256 + j))
        (BitVec.ofNat 32 v0 &&& BitVec.ofInt 32 (-2097153))
        ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - (1 : BitVec 32))) mm := by
  have hg0 : (gep (.mem A.fb 0) [((ss * 256 + j : Nat) : Int) * 4]).run mm =
      .ok (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hg1 : (gep (.mem A.fb 0) [((ss * 256 + j + 1 : Nat) : Int) * 4]).run mm =
      .ok (.mem A.fb (((ss * 256 + j + 1 : Nat) * 4 : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hl0 : (load 32 (.mem A.fb (((ss * 256 + j : Nat) * 4 : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v0), mm) :=
    run_load_cell hB hc0 (by omega) (by omega) (by omega)
  have hl1 : (load 32 (.mem A.fb (((ss * 256 + j + 1 : Nat) * 4 : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v1), mm) :=
    run_load_cell hB hc1 (by omega) (by omega) (by omega)
  have hs : (sub false false
      (Bits.ofBitVec (BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)))
      (Bits.ofBitVec (BitVec.ofNat 32 1))).run mm =
      .ok (Bits.ofBitVec ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - 1), mm) :=
    run_sub (by simp) (by simp)
  have hlarge' : BitVec.slt
      (BitVec.ofNat 32 v0 &&& BitVec.ofInt 32 (-2097153))
      ((BitVec.ofNat 32 v1 &&& BitVec.ofInt 32 (-2097153)) - BitVec.ofNat 32 1) = true :=
    hlarge
  apply Reach.one
  change (bb375 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  simp only [bb375, run_bind, run_index_sext (ss * 256 + j) (by omega) mm,
    hg0, hl0, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    run_addN (ss * 256 + j) 1 (by omega) true mm,
    run_index_sext (ss * 256 + j + 1) (by omega) mm, hg1, hl1,
    Bits.and_ofBitVec, hs, Bits.slt_ofBitVec,
    hlarge', Bits.run_branch, ↓reduceIte, Bits.phi_ofBitVec, run_pure]

/-- With verbosity below four, a nontrivial bucket reaches the sort call
without printing its range (`blocksort.c:893-900`). -/
theorem bucket_sort_quiet (E : Env) (mm : Mem)
    (arg arg23 arg24 arg25 arg28 i i29 i30 i31 : Ptr)
    (arg26 x_922 i362 x_412 x_15 i369 i379 i385 : Bits 32)
    (verb : BitVec 32) (hv : verb.toInt < 4) :
    Reach E
      (.bb387 arg arg23 arg24 arg25 arg26 verb arg28 i i29 i30 i31
        x_922 i362 x_412 x_15 i369 i379 i385) mm
      (.bb394 arg arg23 arg24 arg25 arg26 verb arg28 i i29 i30 i31
        x_922 i362 x_412 x_15 i369 i379 i385) mm := by
  apply Reach.one
  change (bb387 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  unfold bb387
  rw [Bits.sle_ofBitVec]
  have hfalse : BitVec.sle (4 : BitVec 32) verb = false := by
    rw [BitVec.sle]
    simp [show ¬ 4 ≤ verb.toInt by omega]
  rw [hfalse]
  simp only [run_bind, Bits.run_branch]
  rfl

/-- At `j = 256`, step 1 leaves the small-bucket loop and enters the
`bigDone[ss]` assertion (`blocksort.c:909`). -/
theorem small_bucket_loop_exits (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss : Nat) :
    Reach E (smallBucketAt m A w verb i q ss 256) mm
      (.bb411 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 q)) mm := by
  apply Reach.one
  unfold smallBucketAt
  change (bb363 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  unfold bb363
  rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
    sle_ofNat32 256 255 (by omega) (by omega)]
  simp only [run_bind, Bits.run_branch]
  rfl

/-- At each of the 256 trips, the lifted loop test enters the bucket body. -/
theorem bucket_head_enters (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q : Nat) (hi : i < 256) :
    Reach E (headLabel m A w verb i q) mm (bucketEntry m A w verb i q) mm := by
  apply Reach.one
  unfold headLabel bucketEntry
  change (bb357 E _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  unfold bb357
  rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
    sle_ofNat32 i 255 (by omega) (by omega)]
  simp only [show decide (i ≤ 255) = true from by simp [show i ≤ 255 by omega],
    run_bind, Bits.run_branch]
  rfl

/-- The lifted body reads `runningOrder[i]` to select its big bucket.  This
uses only the array's live object and its cell, so it also applies after
earlier `mainQSort3` calls have left dead stack objects in memory. -/
theorem bucket_entry_reads_order (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (i q ss : Nat) (hi : i < 256) (B : Array Byte)
    (hB : Has mm m.size B) (hsize : B.size = 1024) (hc : Cell 32 B 0 i ss) :
    Reach E (bucketEntry m A w verb i q) mm (smallBucketHead m A w verb i q ss) mm := by
  have hg : (gep (.mem m.size 0) [(i : Int) * 4]).run mm =
      .ok (.mem m.size ((4 * i : Nat) : Int), mm) := by
    rw [run_gep_has hB (by omega) (by omega) (by omega) (by omega)]
    congr 3
    omega
  have hl : (load 32 (.mem m.size ((4 * i : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 ss), mm) := by
    exact run_load_cell hB hc (by omega) (by omega) (by omega)
  apply Reach.one
  unfold bucketEntry smallBucketHead
  change (bb359 E _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  unfold bb359
  simp only [run_bind, run_index_sext i (by omega) mm, hg, hl, run_pure,
    Bits.phi_ofBitVec]

/-- A live object already in memory remains accessible when dead stack
objects from completed calls are appended. -/
private theorem has_append {mm dead : Mem} {b : Nat} {B : Array Byte}
    (h : Has mm b B) : Has (mm ++ dead) b B := by
  obtain ⟨o, ho, hl, hw, hbytes⟩ := h
  have hb := lt_size_of_get? ho
  exact ⟨o, by rw [Array.getElem?_append_left hb]; exact ho, hl, hw, hbytes⟩

/-- From `LoopAt i`, the lifted loop selects exactly the Oracle's next big
bucket, `runningOrder[i]`, and reaches the small-bucket sorting loop. -/
theorem bucket_loop_selects (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState) (verb : BitVec 32)
    (h : Hyps E m A O w wf) (hat : LoopAt E m A O w wf i q s mm) (hi : i < 256) :
    Reach E (headLabel m A w verb i q) mm
      (smallBucketHead m A w verb i q ((order w)[i]!)) mm := by
  obtain ⟨X, dead, rfl, -, hX⟩ := hat.memory
  have hI : Has (mem E m A X ++ dead) m.size X.I := has_append (has_all h X).I
  have hcell : Cell 32 X.I 0 i ((order w)[i]!) :=
    hX.order.2 i (by rw [hat.orderPerm.1]; exact hi)
  exact (bucket_head_enters E m _ A w verb i q hi).trans
    (bucket_entry_reads_order E m _ A w verb i q _ hi X.I hI hX.order_size hcell)

/-- The selected big bucket has not been processed on any earlier trip.
This is the invariant used by assertion 1006 (`blocksort.c:909`). -/
theorem bucket_selected_not_done (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState)
    (hat : LoopAt E m A O w wf i q s mm) (hi : i < 256) :
    s.2.2.2.1[(order w)[i]!]! = false := by
  have hord := hat.orderPerm
  have hnodup : (order w).toList.Nodup :=
    hord.2.nodup_iff.mpr List.nodup_range
  have hss : (order w)[i]! < 256 := by
    have hm : (order w)[i]! ∈ (order w).toList := by
      rw [getElem!_pos (order w) i (by rw [hord.1]; omega)]
      exact Array.getElem_mem_toList (by rw [hord.1]; omega)
    have hm' := hord.2.mem_iff.mp hm
    simpa using hm'
  have hfalse : s.2.2.2.1[(order w)[i]!]! ≠ true := by
    intro hd
    obtain ⟨k, hk, hki⟩ := (hat.inv.big _ hss).mp hd
    have hki' : (order w)[k]! = (order w)[i]! := hki
    have hk' : k < (order w).size := by rw [hord.1]; omega
    have hi' : i < (order w).size := by rw [hord.1]; omega
    have heq : k = i := by
      apply hnodup.getElem_inj.mp
      change (order w)[k] = (order w)[i]
      simpa only [getElem!_pos (order w) k hk', getElem!_pos (order w) i hi'] using hki'
    omega
  cases he : s.2.2.2.1[(order w)[i]!]! <;> simp_all

/-- Before big bucket `ss` is processed, `[ss, j]` is marked precisely when
big bucket `j` has already been processed (`blocksort.c:885-889`). -/
theorem bucket_small_flag_eq_big (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState)
    (hat : LoopAt E m A O w wf i q s mm) (ss j : Nat)
    (hss : ss < 256) (hj : j < 256) (hnot : s.2.2.2.1[ss]! = false) :
    s.2.2.2.2.1[ss * 256 + j]! = s.2.2.2.1[j]! := by
  have hdiv : (ss * 256 + j) / 256 = ss := by omega
  have hmod : (ss * 256 + j) % 256 = j := by omega
  have hiff := hat.inv.small (ss * 256 + j) (by omega)
  rw [hdiv, hmod, hnot] at hiff
  cases hb : s.2.2.2.1[j]! <;> cases hs : s.2.2.2.2.1[ss * 256 + j]! <;>
    simp_all

/-- If `bigDone[ss]` is zero, the lifted assertion 1006 enters step 2
without calling the assertion handler (`blocksort.c:909-919`). -/
theorem bucket_assert_1006_passes (E : Env) (m mm : Mem) (A : Args)
    (w : ByteArray) (verb : BitVec 32) (i q ss : Nat) (hss : ss < 256)
    (B : Array Byte) (hB : Has mm (m.size + 1) B) (hsize : B.size = 256)
    (hc : Cell 8 B 0 ss 0) :
    Reach E
      (.bb411 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 q)) mm
      (.bb418 (0 : BitVec 32) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size)
        verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 q)) mm := by
  have hg : (gep (.mem (m.size + 1) 0) [(ss : Int)]).run mm =
      .ok (.mem (m.size + 1) (ss : Int), mm) := by
    simpa using run_gep_has hB (o := 0) (d := (ss : Int))
      (by omega) (by omega) (by omega) (by omega)
  have hl : (load 8 (.mem (m.size + 1) (ss : Int)) 1).run mm =
      .ok (Bits.ofBitVec (0 : BitVec 8), mm) := by
    simpa using (run_load_cell hB hc (by omega) (by omega) (by omega))
  have hassert : Reach E
      (.bb411 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 q)) mm
      (.bb417 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss) (BitVec.ofNat 32 q)) mm := by
    apply Reach.one
    change (bb411 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
    simp only [bb411, run_bind, run_index_sext ss (by omega) mm, hg, hl,
      Bits.ne_ofBitVec, bne_self_eq_false, Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  apply hassert.trans
  apply Reach.one
  change (bb417 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  rfl

/-- At the start of a trip, the `LoopAt` memory and invariant discharge
the lifted `bigDone[ss]` assertion, where `ss = runningOrder[i]`. -/
theorem bucket_1006_from_loop (E : Env) (m mm : Mem) (A : Args) (O : Objs)
    (w : ByteArray) (wf i q : Nat) (s : Model.MainState) (verb : BitVec 32)
    (h : Hyps E m A O w wf) (hat : LoopAt E m A O w wf i q s mm)
    (hi : i < 256) :
    Reach E
      (.bb411 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
        (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ((order w)[i]!)) (BitVec.ofNat 32 q)) mm
      (.bb418 (0 : BitVec 32) (.mem A.pb 0) (.mem A.bb 0)
        (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size)
        verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)
        (BitVec.ofNat 32 i) (BitVec.ofNat 32 ((order w)[i]!)) (BitVec.ofNat 32 q)) mm := by
  have hss : (order w)[i]! < 256 := by
    have hord := hat.orderPerm
    have hm : (order w)[i]! ∈ (order w).toList := by
      rw [getElem!_pos (order w) i (by rw [hord.1]; omega)]
      exact Array.getElem_mem_toList (by rw [hord.1]; omega)
    simpa using (hord.2.mem_iff.mp hm)
  obtain ⟨X, dead, rfl, -, hX⟩ := hat.memory
  have hJ : Has (mem E m A X ++ dead) (m.size + 1) X.J :=
    has_append (has_all h X).J
  have he : (s.2.2.2.1.map Bool.toNat)[(order w)[i]!]! = 0 := by
    rw [getElem!_pos _ _ (by simpa [Array.size_map, hat.inv.bigSize] using hss),
      Array.getElem_map]
    simp [← getElem!_pos s.2.2.2.1 ((order w)[i]!)
      (by simpa [hat.inv.bigSize] using hss), bucket_selected_not_done E m _ A O w wf i q s hat hi]
  have hc : Cell 8 X.J 0 ((order w)[i]!) 0 := by
    have hc' := hX.bigDone.2 ((order w)[i]!) (by simpa [hat.inv.bigSize] using hss)
    rw [he] at hc'
    exact hc'
  exact bucket_assert_1006_passes E m _ A w verb i q _ hss X.J hJ hX.bigDone_size hc

/-- After trip 255, the lifted loop test enters the final return path. -/
theorem bucket_head_exits (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (q : Nat) :
    Reach E (headLabel m A w verb 256 q) mm
      (.bb602 (BitVec.ofNat 32 w.size) verb (BitVec.ofNat 32 q)) mm := by
  apply Reach.one
  unfold headLabel
  change (bb357 E _ _ _ _ _ _ _ _ _ _ _ _ _).run mm = _
  unfold bb357
  rw [Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
    sle_ofNat32 256 255 (by omega) (by omega)]
  simp only [run_bind, Bits.run_branch]
  rfl

/-- With quiet verbosity, the final loop test reaches the return block
without calling `fprintf` (`blocksort.c:1008-1011`). -/
theorem bucket_loop_finishes (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (q : Nat) (hv : verb.toInt < 4) :
    Reach E (headLabel m A w verb 256 q) mm .bb608 mm := by
  apply (bucket_head_exits E m mm A w verb q).trans
  apply Reach.one
  change (bb602 E (BitVec.ofNat 32 w.size) verb (BitVec.ofNat 32 q)).run mm = _
  unfold bb602
  rw [Bits.sle_ofBitVec]
  have hfalse : BitVec.sle (4 : BitVec 32) verb = false := by
    rw [BitVec.sle]
    simp [show ¬ 4 ≤ verb.toInt by omega]
  rw [hfalse]
  simp only [run_bind, Bits.run_branch]
  rfl

/-- Once all 256 trips have finished, the lifted function returns with the
same memory, given enough fuel for its final three blocks. -/
theorem bucket_loop_returns (E : Env) (m mm : Mem) (A : Args) (w : ByteArray)
    (verb : BitVec 32) (q : Nat) (hv : verb.toInt < 4) :
    ∃ k, ∀ fuel,
      (Step.run (step E) (fuel + k) (headLabel m A w verb 256 q)).run mm =
        .ok ((), mm) := by
  obtain ⟨k, hk⟩ := bucket_loop_finishes E m mm A w verb q hv
  refine ⟨k + 1, fun fuel => ?_⟩
  rw [show fuel + (k + 1) = (fuel + 1) + k by omega, hk, run_step_succ]
  rfl

end Bzip2.Bridge.Fn.mainSort

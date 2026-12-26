import fn.mainSort.Radix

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

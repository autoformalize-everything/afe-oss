import unRLE_obuf_to_output_FAST.Basic

/-!
# `unRLE_obuf_to_output_FAST`: loads and stores of the fields

For a memory `M c rb s0 s f`:
* `ldD`, `ldZ`: a load of the `DState` (`bz_stream`) at byte offset `k` reads `rdB` there;
  the field equations of `M` then give the value;
* `stD`, `stZ`, `stO`: a store there, or at byte `i` of the output buffer, is `wrB`;
* `M.wr_*`: after the store of a field (or of the next output byte), the memory is `M` with that
  field updated. A store keeps every other field and `Const` because the ranges do not overlap
  (`Ctx.Ok`; the `disj` tactic finds the reason). The store of the next output byte grows `M`'s
  frame by that byte (`W_mono`), so `M.tail`: the output buffer past the bytes written holds what
  it held in `s0` (`Frame.rd`).
* `ld_tt`, `ld_crc`, `ld_rn`: loads of a word of `tt` and of the two tables, at the index the
  nodes compute (`zext` or `sext` to 64 bits, times 4).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

theorem toNat_add_lit' (o : BitVec 64) (k : Nat) (h : o.toNat + k < 2 ^ 64) :
    (o + BitVec.ofInt 64 (OfNat.ofNat k : Int)).toNat = o.toNat + k :=
  toNat_add_lit o k h

/-- Two bit ranges that do not overlap: the same block at disjoint offsets, or sub-ranges of two
of the call's ranges that `Ctx.Ok` keeps apart. -/
macro "disj" hc:term : tactic => `(tactic| first
  | (refine Disj.of_le ?_; omega)
  | (refine Disj.mono ($hc).dZ ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).dZ.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).dO ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).dO.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).zO ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).zO.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).dT.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).zT.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).oT.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).dC.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).zC.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).oC.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).dR.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).zR.symm ?_ ?_ ?_ ?_ <;> omega)
  | (refine Disj.mono ($hc).oR.symm ?_ ?_ ?_ ?_ <;> omega))

/-- A store keeps the bits of a range it does not overlap. -/
theorem rd_keep {s : GlobalState} {b : BlockId} {off w : Nat} (v : BitVec w) {b' : BlockId}
    {off' w' : Nat} {u : BitVec w'} (hd : Disj b' off' (off' + w') b off (off + w))
    (hu : rdB s b' off' w' = u) : rdB (wrB s b off v) b' off' w' = u :=
  (rd_wr_disj s v hd).trans hu

/-- Bits outside a `Frame`'s `W` read as before. -/
theorem Frame.rd {s0 s : GlobalState} {W : BlockId → Nat → Prop} (hF : Frame s0 s W)
    {b : BlockId} {off w : Nat} (hW : ∀ k, off ≤ k → k < off + w → ¬ W b k) :
    rdB s b off w = rdB s0 b off w := by
  unfold rdB
  rcases hF.2 b with e | ⟨n, B, B', h1, h2, h3⟩
  · rw [e]
  · rw [h1, h2]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and]
    exact h3 _ (hW _ (by omega) (by omega))

/-- `W` grows with the number of output bytes written. -/
theorem W_mono {c : Ctx} {n n' : Nat} (h : n ≤ n') {b : BlockId} {k : Nat} (hw : W c n b k) :
    W c n' b k := by
  unfold W at hw ⊢
  rcases hw with hw | hw | ⟨hb, h1, h2⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)
  · exact Or.inr (Or.inr ⟨hb, h1, by omega⟩)

section
variable {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {f : Fl}

theorem Const.inD' (hK : Const c rb s) (k w : Nat) (hk : 8 * k + w ≤ 8 * 64084) :
    InB s c.ps.id (8 * (c.ps.offset.toNat + k)) w :=
  hK.inD.mono (by omega) (by omega)

theorem Const.inZ' (hK : Const c rb s) (k w : Nat) (hk1 : 24 ≤ k) (hk2 : 8 * k + w ≤ 8 * 44) :
    InB s c.pz.id (8 * (c.pz.offset.toNat + k)) w :=
  hK.inZ.mono (by omega) (by omega)

theorem Const.inO' (hK : Const c rb s) (i : Nat) (hi : i < c.av) :
    InB s c.po.id (8 * (c.po.offset.toNat + i)) 8 :=
  hK.inO.mono (by omega) (by omega)

/-! ### Loads and stores of the fields -/

/-- A load of the `DState` at byte offset `k`. -/
theorem ldD (hc : c.Ok) (hK : Const c rb s) (k w : Nat) (hk : 8 * k + w ≤ 8 * 64084) :
    (liftM (SLLVM.load (PoisonOr.value (⟨c.ps.id,
        c.ps.offset + BitVec.ofInt 64 (OfNat.ofNat k : Int)⟩ : Pointer)) w) :
        EffectM (LLVM.IntW w)) s =
      .value (.value (rdB s c.ps.id (8 * (c.ps.offset.toNat + k)) w), s) := by
  have e := toNat_add_lit' c.ps.offset k (by have := hc.sD; omega)
  rw [load_rd (by rw [e]; exact hK.inD' k w hk), e]

/-- A load of `s->strm` (offset 0, no `getelementptr`). -/
theorem ld_strm (hK : Const c rb s) :
    (liftM (SLLVM.load (PoisonOr.value c.ps) 64) : EffectM (LLVM.IntW 64)) s =
      .value (.value (enc c.pz), s) := by
  have h := hK.inD' 0 64 (by norm_num)
  rw [Nat.add_zero] at h
  rw [load_rd h, hK.strm]

/-- A load of the `bz_stream` at byte offset `k`. -/
theorem ldZ (hc : c.Ok) (hK : Const c rb s) (k w : Nat) (hk1 : 24 ≤ k) (hk2 : 8 * k + w ≤ 8 * 44) :
    (liftM (SLLVM.load (PoisonOr.value (⟨c.pz.id,
        c.pz.offset + BitVec.ofInt 64 (OfNat.ofNat k : Int)⟩ : Pointer)) w) :
        EffectM (LLVM.IntW w)) s =
      .value (.value (rdB s c.pz.id (8 * (c.pz.offset.toNat + k)) w), s) := by
  have e := toNat_add_lit' c.pz.offset k (by have := hc.ez.2; omega)
  rw [load_rd (by rw [e]; exact hK.inZ' k w hk1 hk2), e]

/-- A store to the `DState` at byte offset `k`. -/
theorem stD (hc : c.Ok) (hK : Const c rb s) (k w : Nat) (hk : 8 * k + w ≤ 8 * 64084)
    (v : BitVec w) :
    (liftM (SLLVM.store (PoisonOr.value (⟨c.ps.id,
        c.ps.offset + BitVec.ofInt 64 (OfNat.ofNat k : Int)⟩ : Pointer))
        (PoisonOr.value v)) : EffectM Unit) s =
      .value ((), wrB s c.ps.id (8 * (c.ps.offset.toNat + k)) v) := by
  have e := toNat_add_lit' c.ps.offset k (by have := hc.sD; omega)
  rw [store_wr v (by rw [e]; exact hK.inD' k w hk), e]

/-- A store to the `bz_stream` at byte offset `k`. -/
theorem stZ (hc : c.Ok) (hK : Const c rb s) (k w : Nat) (hk1 : 24 ≤ k) (hk2 : 8 * k + w ≤ 8 * 44)
    (v : BitVec w) :
    (liftM (SLLVM.store (PoisonOr.value (⟨c.pz.id,
        c.pz.offset + BitVec.ofInt 64 (OfNat.ofNat k : Int)⟩ : Pointer))
        (PoisonOr.value v)) : EffectM Unit) s =
      .value ((), wrB s c.pz.id (8 * (c.pz.offset.toNat + k)) v) := by
  have e := toNat_add_lit' c.pz.offset k (by have := hc.ez.2; omega)
  rw [store_wr v (by rw [e]; exact hK.inZ' k w hk1 hk2), e]

/-- The output pointer after `n` bytes. -/
def outp (c : Ctx) (n : Nat) : Pointer := { id := c.po.id, offset := c.po.offset + BitVec.ofNat 64 n }

theorem outp_off (hc : c.Ok) {n : Nat} (hn : n ≤ c.av) :
    (outp c n).offset.toNat = c.po.offset.toNat + n :=
  toNat_add_nat _ _ (by have := hc.oo; omega)

theorem outp_enc (hc : c.Ok) {n : Nat} (hn : n ≤ c.av) : Enc (outp c n) :=
  ⟨hc.eo, by rw [outp_off hc hn]; have := hc.oo; omega⟩

theorem outp_succ (n : Nat) :
    SLLVM.ptradd (PoisonOr.value (outp c n)) (PoisonOr.value (BitVec.ofInt 64 1)) =
      PoisonOr.value (outp c (n + 1)) := by
  rw [ptradd_val]
  unfold outp
  congr 2
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (BitVec.ofInt 64 1).toNat = 1 := by decide
  rw [this]
  omega

theorem outp_zero : outp c 0 = c.po := by
  unfold outp
  rcases c with ⟨_, _, ⟨_, o⟩, _⟩
  simp

/-- A store of output byte `i`. -/
theorem stO (hc : c.Ok) (hK : Const c rb s) (i : Nat) (hi : i < c.av) (v : BitVec 8) :
    (liftM (SLLVM.store (PoisonOr.value (outp c i)) (PoisonOr.value v)) : EffectM Unit) s =
      .value ((), wrB s c.po.id (8 * (c.po.offset.toNat + i)) v) := by
  have e := outp_off hc (Nat.le_of_lt hi)
  have := store_wr (s := s) (b := c.po.id) (o := (outp c i).offset) v
    (by rw [e]; exact hK.inO' i hi)
  rw [e] at this
  exact this

/-! ### `Const` after a store -/

theorem Const.wrD (hc : c.Ok) (hK : Const c rb s) (k w : Nat) (v : BitVec w)
    (hk : 8 * k + w ≤ 8 * 64080) (h0 : 64 ≤ 8 * k) (h20 : 8 * k + w ≤ 160 ∨ 168 ≤ 8 * k)
    (h40 : 8 * k + w ≤ 320 ∨ 352 ≤ 8 * k)
    (h3152 : 8 * k + w ≤ 8 * 3152 ∨ 8 * 3160 ≤ 8 * k) :
    Const c rb (wrB s c.ps.id (8 * (c.ps.offset.toNat + k)) v) := by
  have hP := hc.sD
  refine ⟨(InB_wr _ _ _ _ _ _ _).2 hK.inD, (InB_wr _ _ _ _ _ _ _).2 hK.inZ,
    (InB_wr _ _ _ _ _ _ _).2 hK.inO, rd_keep _ (by disj hc) hK.strm,
    rd_keep _ (by disj hc) hK.ttp, rd_keep _ (by disj hc) hK.rnd, rd_keep _ (by disj hc) hK.bs,
    rd_keep _ (by disj hc) hK.nb, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.tt i hi).1, rd_keep _ (by disj hc) (hK.tt i hi).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.crc i hi).1, rd_keep _ (by disj hc) (hK.crc i hi).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.rn i hi).1, rd_keep _ (by disj hc) (hK.rn i hi).2⟩

/-- Storing `s->tt` back, unchanged (`bzlib.c:675`). -/
theorem Const.wr_ttp (hc : c.Ok) (hK : Const c rb s) :
    Const c rb (wrB s c.ps.id (8 * (c.ps.offset.toNat + 3152)) (enc c.pt)) := by
  have hP := hc.sD
  refine ⟨(InB_wr _ _ _ _ _ _ _).2 hK.inD, (InB_wr _ _ _ _ _ _ _).2 hK.inZ,
    (InB_wr _ _ _ _ _ _ _).2 hK.inO, rd_keep _ (by disj hc) hK.strm,
    rd_wr_same _ (hK.inD' 3152 64 (by norm_num)), rd_keep _ (by disj hc) hK.rnd,
    rd_keep _ (by disj hc) hK.bs,
    rd_keep _ (by disj hc) hK.nb, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.tt i hi).1, rd_keep _ (by disj hc) (hK.tt i hi).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.crc i hi).1, rd_keep _ (by disj hc) (hK.crc i hi).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.rn i hi).1, rd_keep _ (by disj hc) (hK.rn i hi).2⟩

theorem Const.wrZ (hc : c.Ok) (hK : Const c rb s) (k w : Nat) (v : BitVec w) (hk1 : 24 ≤ k)
    (hk2 : 8 * k + w ≤ 8 * 44) :
    Const c rb (wrB s c.pz.id (8 * (c.pz.offset.toNat + k)) v) := by
  have hP := hc.sD
  refine ⟨(InB_wr _ _ _ _ _ _ _).2 hK.inD, (InB_wr _ _ _ _ _ _ _).2 hK.inZ,
    (InB_wr _ _ _ _ _ _ _).2 hK.inO, rd_keep _ (by disj hc) hK.strm,
    rd_keep _ (by disj hc) hK.ttp, rd_keep _ (by disj hc) hK.rnd, rd_keep _ (by disj hc) hK.bs,
    rd_keep _ (by disj hc) hK.nb, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.tt i hi).1, rd_keep _ (by disj hc) (hK.tt i hi).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.crc i hi).1, rd_keep _ (by disj hc) (hK.crc i hi).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.rn i hi).1, rd_keep _ (by disj hc) (hK.rn i hi).2⟩

theorem Const.wrO (hc : c.Ok) (hK : Const c rb s) (i : Nat) (hi : i < c.av) (v : BitVec 8) :
    Const c rb (wrB s c.po.id (8 * (c.po.offset.toNat + i)) v) := by
  have hP := hc.sD
  refine ⟨(InB_wr _ _ _ _ _ _ _).2 hK.inD, (InB_wr _ _ _ _ _ _ _).2 hK.inZ,
    (InB_wr _ _ _ _ _ _ _).2 hK.inO, rd_keep _ (by disj hc) hK.strm,
    rd_keep _ (by disj hc) hK.ttp, rd_keep _ (by disj hc) hK.rnd, rd_keep _ (by disj hc) hK.bs,
    rd_keep _ (by disj hc) hK.nb, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.tt j hj).1, rd_keep _ (by disj hc) (hK.tt j hj).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.crc j hj).1, rd_keep _ (by disj hc) (hK.crc j hj).2⟩
  · exact ⟨(InB_wr _ _ _ _ _ _ _).2 (hK.rn j hj).1, rd_keep _ (by disj hc) (hK.rn j hj).2⟩

/-! ### `M` after a store -/

/-- `M` after a store of the field `ch` (`DState` offset 12). -/
theorem M.wr_ch (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 8) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 12)) v) { f with ch := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 12 8 (by norm_num)
  refine ⟨hM.k.wrD hc 12 8 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `len` (`DState` offset 16). -/
theorem M.wr_len (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 16)) v) { f with len := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 16 32 (by norm_num)
  refine ⟨hM.k.wrD hc 16 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `rn` (`DState` offset 24). -/
theorem M.wr_rn (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 24)) v) { f with rn := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 24 32 (by norm_num)
  refine ⟨hM.k.wrD hc 24 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `rp` (`DState` offset 28). -/
theorem M.wr_rp (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 28)) v) { f with rp := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 28 32 (by norm_num)
  refine ⟨hM.k.wrD hc 28 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `tp` (`DState` offset 60). -/
theorem M.wr_tp (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 60)) v) { f with tp := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 60 32 (by norm_num)
  refine ⟨hM.k.wrD hc 60 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `k0` (`DState` offset 64). -/
theorem M.wr_k0 (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 64)) v) { f with k0 := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 64 32 (by norm_num)
  refine ⟨hM.k.wrD hc 64 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `used` (`DState` offset 1092). -/
theorem M.wr_used (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 1092)) v) { f with used := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 1092 32 (by norm_num)
  refine ⟨hM.k.wrD hc 1092 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the field `crc` (`DState` offset 3184). -/
theorem M.wr_crc (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 3184)) v) { f with crc := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 3184 32 (by norm_num)
  refine ⟨hM.k.wrD hc 3184 32 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

/-- `M` after a store of the `bz_stream` field `next` (offset 24). -/
theorem M.wr_next (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 64) :
    M c rb s0 (wrB s c.pz.id (8 * (c.pz.offset.toNat + 24)) v) { f with next := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inZ' 24 64 (by norm_num) (by norm_num)
  refine ⟨hM.k.wrZ hc 24 64 v (by norm_num) (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

/-- `M` after a store of the `bz_stream` field `avail` (offset 32). -/
theorem M.wr_avail (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.pz.id (8 * (c.pz.offset.toNat + 32)) v) { f with avail := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inZ' 32 32 (by norm_num) (by norm_num)
  refine ⟨hM.k.wrZ hc 32 32 v (by norm_num) (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

/-- `M` after a store of the `bz_stream` field `lo` (offset 36). -/
theorem M.wr_lo (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.pz.id (8 * (c.pz.offset.toNat + 36)) v) { f with lo := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inZ' 36 32 (by norm_num) (by norm_num)
  refine ⟨hM.k.wrZ hc 36 32 v (by norm_num) (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_wr_same _ hin,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

/-- `M` after a store of the `bz_stream` field `hi` (offset 40). -/
theorem M.wr_hi (hc : c.Ok) (hM : M c rb s0 s f) (v : BitVec 32) :
    M c rb s0 (wrB s c.pz.id (8 * (c.pz.offset.toNat + 40)) v) { f with hi := v } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inZ' 40 32 (by norm_num) (by norm_num)
  refine ⟨hM.k.wrZ hc 40 32 v (by norm_num) (by norm_num), rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_wr_same _ hin,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr v hin (fun j h1 h2 => Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

/-- `M` after storing `s->tt` back unchanged (`bzlib.c:675`). -/
theorem M.wr_ttp (hc : c.Ok) (hM : M c rb s0 s f) :
    M c rb s0 (wrB s c.ps.id (8 * (c.ps.offset.toNat + 3152)) (enc c.pt)) f := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inD' 3152 64 (by norm_num)
  refine ⟨hM.k.wr_ttp hc, rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi,
    fun i (hi : i < f.out.size) => rd_keep _ (by disj hc) (hM.out i hi), hM.room,
    hM.frame.wr _ hin (fun j h1 h2 => Or.inl ⟨rfl, by omega⟩)⟩

theorem ba_get_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (h : i < b.size) :
    (b.push x).get! i = b.get! i := by
  rcases b with ⟨d⟩
  simp only [ByteArray.push, ByteArray.get!, ByteArray.size] at h ⊢
  rw [getElem!_pos (d.push x) i (by simp; omega), getElem!_pos d i h, Array.getElem_push_lt h]

theorem ba_get_push_eq (b : ByteArray) (x : UInt8) : (b.push x).get! b.size = x := by
  rcases b with ⟨d⟩
  simp only [ByteArray.push, ByteArray.get!, ByteArray.size]
  rw [getElem!_pos (d.push x) d.size (by simp), Array.getElem_push_eq]

/-- `M` after the next output byte `x` (byte `f.out.size` of the buffer): the frame grows by that
byte. -/
theorem M.wr_out (hc : c.Ok) (hM : M c rb s0 s f) (x : UInt8) (hi : f.out.size < c.av) :
    M c rb s0 (wrB s c.po.id (8 * (c.po.offset.toNat + f.out.size)) x.toBitVec)
      { f with out := f.out.push x } := by
  have hP := hc.sD; have hz := hc.ez.2; have hr := hM.room
  have hin := hM.k.inO' f.out.size hi
  have hsz : (f.out.push x).size = f.out.size + 1 := ByteArray.size_push
  have hF : Frame s0 s (W c (f.out.push x).size) :=
    hM.frame.mono fun _ _ hw => W_mono (by omega) hw
  refine ⟨hM.k.wrO hc _ hi _, rd_keep _ (by disj hc) hM.ch,
    rd_keep _ (by disj hc) hM.len,
    rd_keep _ (by disj hc) hM.rn,
    rd_keep _ (by disj hc) hM.rp,
    rd_keep _ (by disj hc) hM.tp,
    rd_keep _ (by disj hc) hM.k0,
    rd_keep _ (by disj hc) hM.used,
    rd_keep _ (by disj hc) hM.crc,
    rd_keep _ (by disj hc) hM.next,
    rd_keep _ (by disj hc) hM.avail,
    rd_keep _ (by disj hc) hM.lo,
    rd_keep _ (by disj hc) hM.hi, fun i hi' => ?_, ?_,
    hF.wr _ hin (fun j h1 h2 => Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
  · simp only [ByteArray.size_push] at hi'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
    · rw [ba_get_push_lt _ _ _ hlt]
      exact rd_keep _ (by disj hc) (hM.out i hlt)
    · subst heq
      rw [ba_get_push_eq, rd_wr_same _ hin]
  · simp only [ByteArray.size_push]
    omega

/-- The output buffer past the bytes `f.out` holds what it held in `s0`: byte `i` of the buffer,
for `f.out.size ≤ i < c.av`, is outside `W c f.out.size` (`Ctx.Ok` keeps the buffer apart from the
`DState` and the `bz_stream`). -/
theorem M.tail (hc : c.Ok) (hM : M c rb s0 s f) {i : Nat} (h1 : f.out.size ≤ i) (h2 : i < c.av) :
    rdB s c.po.id (8 * (c.po.offset.toNat + i)) 8 = rdB s0 c.po.id (8 * (c.po.offset.toNat + i)) 8 := by
  refine hM.frame.rd fun k hk1 hk2 hw => ?_
  unfold W at hw
  rcases hw with ⟨hb, hw⟩ | ⟨hb, hw1, hw2⟩ | ⟨-, hw1, hw2⟩
  · rcases hc.dO with h | h | h
    · exact h hb.symm
    · omega
    · omega
  · rcases hc.zO with h | h | h
    · exact h hb.symm
    · omega
    · omega
  · omega

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

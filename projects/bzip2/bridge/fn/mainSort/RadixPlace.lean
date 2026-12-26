import fn.mainSort.RadixCount

/-!
# `mainSort`: placing the pointers

The unrolled loop and the one that finishes it that put every rotation at the last free place of
its bucket, from the last one down (`blocksort.c:810-835`). Afterwards `ftab` holds the first
place of every bucket and `ptr` the Oracle's `Model.radixed`.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Radix (countEq countLt countLe)
open Bzip2.Proofs.Bwt.CountingSort (pos pos_lt pos_injective)

/-- The place of the rotation `x` in the stable sort by buckets. -/
abbrev place_ (w : ByteArray) (x : Nat) : Nat := pos (key2 w) w.size x

theorem place_eq (w : ByteArray) (x : Nat) :
    place_ w x = countLt w (key2 w x) + countEq w (key2 w x) x :=
  Radix.pos_eq w x

theorem countEq_succ' (w : ByteArray) (b x : Nat) :
    countEq w b (x + 1) = countEq w b x + if key2 w x = b then 1 else 0 :=
  Radix.countEq_succ w b x

/-- One rotation of the placement loops (`blocksort.c:814-817`), with the index `ix`. -/
def placeOne (arg arg23 arg25 : Ptr) (ix : M (Bits 32)) (s : Bits 16) : M (Bits 16) := do
  let hi ← ashr (s.setWidth 32) (Bits.ofBitVec (8 : BitVec 32))
  let a ← ix
  let a0 ← (a.signExtend 64).index
  let p ← gep arg23 [a0]
  let c ← load 8 p 1
  let lo ← shl false false (c.setWidth 32) (Bits.ofBitVec (8 : BitVec 32))
  let v := ((hi ||| lo).setWidth 16)
  let v0 ← (v.setWidth 64).index
  let f ← gep arg25 [v0 * 4]
  let n ← load 32 f 4
  let j ← sub false false n (Bits.ofBitVec (1 : BitVec 32))
  let v1 ← (v.setWidth 64).index
  let g ← gep arg25 [v1 * 4]
  store j g 4
  let x ← ix
  let j0 ← (j.signExtend 64).index
  let q ← gep arg [j0 * 4]
  store x q 4
  pure v

/-- `run_index_zext`, with the extension already done. -/
theorem run_index_zext' (j : Nat) (hj : j < 2 ^ 16) (mm : Mem) :
    (Bits.index (Bits.ofBitVec ((BitVec.ofNat 16 j).setWidth 64))).run mm = .ok ((j : Int), mm) := by
  rw [← Bits.setWidth_ofBitVec, run_index_zext j hj]

/-- The bytes while the rotations are placed: those from `t` on are. -/
structure Placing (O : Objs) (w : ByteArray) (t : Nat) (P F : Array Byte) : Prop where
  ptr : ∀ x, t ≤ x → x < w.size → Cell 32 P 0 (place_ w x) x
  ptr_outside : Outside P O.ptr.bytes 0 (4 * w.size)
  ftab : ∀ b, b < 65537 → Cell 32 F 0 b (countLt w b + countEq w b t)
  ftab_outside : Outside F O.ftab.bytes 0 (4 * 65537)

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

theorem placeOne_run (h : Hyps E m A O w wf) (t j : Nat) (ht : t < w.size) (hj : j < 65536)
    (hj' : j / 256 = byte w (t + 1)) (X : Bytes) (hs : Sizes O X)
    (hblk : Cell 8 X.K 0 t (byte w t)) (hc : Placing O w (t + 1) X.P X.F) (ix : M (Bits 32))
    (hix : ∀ mm : Mem, ix.run mm = .ok (Bits.ofBitVec (BitVec.ofNat 32 t), mm)) :
    ∃ P' F', Placing O w t P' F' ∧ Sizes O { X with P := P', F := F' } ∧
      (placeOne (.mem A.pb 0) (.mem A.bb 0) (.mem A.fb 0) ix (BitVec.ofNat 16 j)).run
          (mem E m A X) =
        .ok (Bits.ofBitVec (BitVec.ofNat 16 (key2 w t)),
          mem E m A { X with P := P', F := F' }) := by
  have hn := h.n_le
  have hfs := h.ftab_size
  have hps := h.ptr_size
  have hPs : X.P.size = O.ptr.bytes.size := hs.P
  have hFs : X.F.size = O.ftab.bytes.size := hs.F
  let k := key2 w t
  have hk : k < 65536 := key2_lt w t
  have hpl : place_ w t < w.size := pos_lt (key2 w) w.size t ht
  have hload : countLt w k + countEq w k (t + 1) = place_ w t + 1 := by
    rw [countEq_succ', if_pos rfl, place_eq]
    rfl
  let F' := wr 32 X.F 0 k (place_ w t)
  let P' := wr 32 X.P 0 (place_ w t) t
  have hsF : Sizes O { X with F := F' } := { hs with F := by simp [F', hFs] }
  have hsPF : Sizes O { X with P := P', F := F' } := { hsF with P := by simp [P', hPs] }
  have hv : byte w t * 256 + j / 256 = k := by
    rw [hj']
    rfl
  refine ⟨P', F', ?_, hsPF, ?_⟩
  · refine ⟨fun x hx hxn => ?_, outside_wr hc.ptr_outside (by omega) (by omega),
      fun b hb => ?_, outside_wr hc.ftab_outside (by omega) (by omega)⟩
    · by_cases e : x = t
      · subst e; exact cell_wr_same (by omega)
      · have hne : place_ w x ≠ place_ w t := fun h' =>
          e (pos_injective (key2 w) w.size x t hxn ht h')
        rw [show P' = wr 32 X.P 0 (place_ w t) t from rfl, cell_wr_ne hne]
        exact hc.ptr x (by omega) hxn
    · by_cases e : b = k
      · subst e
        have : countLt w k + countEq w k t = place_ w t := (place_eq w t).symm
        rw [this]
        exact cell_wr_same (by omega)
      · rw [show F' = wr 32 X.F 0 k (place_ w t) from rfl, cell_wr_ne e]
        have : countEq w b (t + 1) = countEq w b t := by
          rw [countEq_succ', if_neg (Ne.symm e)]
          rfl
        rw [← this]
        exact hc.ftab b hb
  · have hbyte : (BitVec.ofNat 8 (byte w t)).setWidth 32 =
        ((BitVec.ofNat 8 (byte w t)).setWidth 16).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hj32 : (BitVec.ofNat 16 j).setWidth 32 = BitVec.ofNat 32 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have htr : (BitVec.ofNat 32 k).setWidth 16 = BitVec.ofNat 16 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    unfold placeOne
    rw [Bits.setWidth_ofBitVec, hj32, run_bind, run_ashr (by decide)]
    dsimp only
    rw [run_bind, hix]
    dsimp only
    rw [run_bind, run_index_sext t (by omega)]
    dsimp only
    rw [run_bind, gep_blk h hs t (by omega)]
    dsimp only
    rw [run_bind, load_blk h hs t (byte w t) (by omega) hblk]
    dsimp only
    rw [run_bind]
    simp only [Bits.setWidth_ofBitVec]
    rw [run_shl (by decide)]
    dsimp only
    rw [Bits.or_ofBitVec, show (8 : BitVec 32).toNat = 8 from rfl, hbyte, word_step j (byte w t) hj (byte_lt w t),
      hv]
    simp only [Bits.setWidth_ofBitVec, htr]
    rw [run_bind, run_index_zext' k (by omega)]
    dsimp only
    rw [run_bind, gep_F h hs k (by omega)]
    dsimp only
    rw [run_bind, load_F h hs k (countLt w k + countEq w k (t + 1)) (by omega)
      (hc.ftab k (by omega))]
    dsimp only
    rw [run_bind, run_sub (by simp) (by simp)]
    dsimp only
    rw [show BitVec.ofNat 32 (countLt w k + countEq w k (t + 1)) - (1 : BitVec 32) =
      BitVec.ofNat 32 (place_ w t) by
        rw [hload, BitVec.ofNat_add, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          BitVec.add_sub_cancel]]
    rw [run_bind, run_index_zext' k (by omega)]
    dsimp only
    rw [run_bind, gep_F h hs k (by omega)]
    dsimp only
    rw [run_bind, store_F h hs k _ (by omega)]
    dsimp only
    rw [run_bind, hix]
    dsimp only
    rw [run_bind, run_index_sext (place_ w t) (by omega)]
    dsimp only
    rw [run_bind, gep_P h hsF (place_ w t) (by omega)]
    dsimp only
    rw [run_bind, store_P h hsF (place_ w t) t hpl]
    rfl

theorem bb180_eq (arg : Ptr) (arg23 : Ptr) (arg24 : Ptr) (arg25 : Ptr) (arg26 arg27 : Bits 32)
    (arg28 i i29 i30 i31 : Ptr) (x : Bits 32) (s : Bits 16) :
    bb180 E arg arg23 arg24 arg25 arg26 arg27 arg28 i i29 i30 i31 x s = (do
      let s1 ← placeOne arg arg23 arg25 (pure x) s
      let s2 ← placeOne arg arg23 arg25 (sub true false x (Bits.ofBitVec (1 : BitVec 32))) s1
      let s3 ← placeOne arg arg23 arg25 (sub true false x (Bits.ofBitVec (2 : BitVec 32))) s2
      let s4 ← placeOne arg arg23 arg25 (sub true false x (Bits.ofBitVec (3 : BitVec 32))) s3
      let x' ← sub true false x (Bits.ofBitVec (4 : BitVec 32))
      pure (.jump (.bb178 (Bits.phi x') (Bits.phi s4) arg arg23 arg24 arg25 arg26 arg27 arg28 i i29
        i30 i31))) := by
  unfold bb180 placeOne
  simp only [bind_assoc, pure_bind]

theorem bb260_eq (arg : Ptr) (arg23 : Ptr) (arg24 : Ptr) (arg25 : Ptr) (arg26 arg27 : Bits 32)
    (arg28 i i29 i30 i31 : Ptr) (x : Bits 32) (s : Bits 16) :
    bb260 E arg arg23 arg24 arg25 arg26 arg27 arg28 i i29 i30 i31 x s = (do
      let s1 ← placeOne arg arg23 arg25 (pure x) s
      let x' ← add true false x (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
      pure (.jump (.bb258 (Bits.phi x') (Bits.phi s1) arg arg23 arg24 arg25 arg26 arg27 arg28 i i29
        i30 i31))) := by
  unfold bb260 placeOne
  simp only [bind_assoc, pure_bind]

/-- The block and its overshoot, which the placement only reads. -/
def BlockIn (w : ByteArray) (K : Array Byte) : Prop :=
  ∀ j, j < w.size + 34 → Cell 8 K 0 j (byte w j)

/-- The loop that places one rotation at a time (`blocksort.c:831-835`). -/
theorem reach_place1 (h : Hyps E m A O w wf) (verb : BitVec 32) (t j : Nat) (ht : t ≤ w.size)
    (hj : j < 65536) (hj' : j / 256 = byte w t) (X : Bytes) (hs : Sizes O X)
    (hblk : BlockIn w X.K) (hc : Placing O w t X.P X.F) :
    ∃ P' F', Placing O w 0 P' F' ∧
      Reach E (lbl (.bb258 (BitVec.ofInt 32 ((t : Int) - 1)) (BitVec.ofNat 16 j)) m A w verb)
        (mem E m A X)
        (lbl (.bb281 (BitVec.ofNat 32 0)) m A w verb)
        (mem E m A { X with P := P', F := F' }) := by
  have hn := h.n_le
  induction t generalizing j X with
  | zero =>
    refine ⟨X.P, X.F, hc, Reach.one ?_⟩
    show (bb258 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb258
    rw [Bits.sle_ofBitVec, sle_zero_pred 0 (by omega), run_bind, Bits.run_branch]
    rfl
  | succ s ih =>
    obtain ⟨P1, F1, hc1, hs1, hr1⟩ := placeOne_run h s j (by omega) hj hj' X hs
      (hblk s (by omega)) hc (pure (BitVec.ofNat 32 s)) (fun _ => rfl)
    obtain ⟨P2, F2, hc2, hr2⟩ := ih (key2 w s) (by omega) (key2_lt w s) (key2_div w s)
      { X with P := P1, F := F1 } hs1 hblk hc1
    refine ⟨P2, F2, hc2, Reach.head (l' := lbl (.bb260 · · · · · · · · · · ·
        (BitVec.ofNat 32 s) (BitVec.ofNat 16 j)) m A w verb) (m2 := mem E m A X) ?_
      (Reach.head (m2 := mem E m A { X with P := P1, F := F1 }) ?_ hr2)⟩
    · show (bb258 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb258
      rw [Bits.sle_ofBitVec, sle_zero_pred _ (by omega), run_bind, Bits.run_branch,
        ofInt_pred (s + 1) (by omega), Nat.add_sub_cancel]
      simp [run_pure] <;> rfl
    · show (bb260 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      rw [bb260_eq, run_bind, hr1]
      dsimp only
      rw [run_bind, run_decr s (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec, Bits.phi_ofBitVec]

/-- The unrolled loop (`blocksort.c:812-830`), then the one that finishes it. -/
theorem reach_place4 (h : Hyps E m A O w wf) (verb : BitVec 32) (t j : Nat) (ht : t ≤ w.size)
    (hj : j < 65536) (hj' : j / 256 = byte w t) (X : Bytes) (hs : Sizes O X)
    (hblk : BlockIn w X.K) (hc : Placing O w t X.P X.F) :
    ∃ P' F', Placing O w 0 P' F' ∧
      Reach E (lbl (.bb178 (BitVec.ofInt 32 ((t : Int) - 1)) (BitVec.ofNat 16 j)) m A w verb)
        (mem E m A X)
        (lbl (.bb281 (BitVec.ofNat 32 0)) m A w verb)
        (mem E m A { X with P := P', F := F' }) := by
  have hn := h.n_le
  induction t using Nat.strong_induction_on generalizing j X with
  | _ t ih =>
    by_cases h4 : 4 ≤ t
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
      have hx : ∀ (k : Nat), k ≤ s + 3 → ∀ mm : Mem,
          (sub true false (Bits.ofBitVec (BitVec.ofNat 32 (s + 3)))
            (Bits.ofBitVec (BitVec.ofNat 32 k))).run mm =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (s + 3 - k)), mm) :=
        fun k hk mm => run_ix (s + 3) k hk (by omega) mm
      obtain ⟨P1, F1, hc1, hs1, hr1⟩ := placeOne_run h (s + 3) j (by omega) hj hj' X hs
        (hblk _ (by omega)) hc (pure (BitVec.ofNat 32 (s + 3))) (fun _ => rfl)
      obtain ⟨P2, F2, hc2, hs2, hr2⟩ := placeOne_run h (s + 2) (key2 w (s + 3)) (by omega)
        (key2_lt w _) (key2_div w _) _ hs1 (hblk _ (by omega)) hc1 _ (hx 1 (by omega))
      obtain ⟨P3, F3, hc3, hs3, hr3⟩ := placeOne_run h (s + 1) (key2 w (s + 2)) (by omega)
        (key2_lt w _) (key2_div w _) _ hs2 (hblk _ (by omega)) hc2 _ (hx 2 (by omega))
      obtain ⟨P4, F4, hc4, hs4, hr4⟩ := placeOne_run h s (key2 w (s + 1)) (by omega)
        (key2_lt w _) (key2_div w _) _ hs3 (hblk _ (by omega)) hc3 _ (hx 3 (by omega))
      obtain ⟨P5, F5, hc5, hr5⟩ := ih s (by omega) (key2 w s) (by omega) (key2_lt w _)
        (key2_div w _) _ hs4 hblk hc4
      refine ⟨P5, F5, hc5, Reach.head (l' := lbl (.bb180 · · · · · · · · · · ·
          (BitVec.ofNat 32 (s + 3)) (BitVec.ofNat 16 j)) m A w verb) (m2 := mem E m A X) ?_
        (Reach.head (m2 := mem E m A { X with P := P4, F := F4 }) ?_ hr5)⟩
      · show (bb178 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        unfold bb178
        rw [Bits.sle_ofBitVec, sle_three_pred _ (by omega), run_bind, Bits.run_branch,
          ofInt_pred (s + 4) (by omega), show s + 4 - 1 = s + 3 by omega]
        simp [run_pure] <;> rfl
      · show (bb180 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        rw [bb180_eq, run_bind, hr1]
        dsimp only
        rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hr2]
        dsimp only
        rw [run_bind, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl, hr3]
        dsimp only
        rw [run_bind, show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl, hr4]
        dsimp only
        have e : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 (s + 3)))
            (Bits.ofBitVec (4 : BitVec 32))).run (mem E m A { X with P := P4, F := F4 }) =
              .ok (Bits.ofBitVec (BitVec.ofInt 32 ((s : Int) - 1)),
                mem E m A { X with P := P4, F := F4 }) := run_sub_four s (by omega) _
        rw [run_bind, e]
        dsimp only
        rw [run_pure, Bits.phi_ofBitVec, Bits.phi_ofBitVec]
    · obtain ⟨P', F', hc', hr⟩ := reach_place1 h verb t j ht hj hj' X hs hblk hc
      refine ⟨P', F', hc', Reach.head (m2 := mem E m A X) ?_ hr⟩
      show (bb178 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb178
      rw [Bits.sle_ofBitVec, sle_three_pred _ (by omega), run_bind, Bits.run_branch,
        decide_eq_false h4]
      simp [run_pure] <;> rfl

/-! ## The phase -/

/-- What the placement leaves. -/
structure Placed (O : Objs) (w : ByteArray) (A : Args) (X : Bytes) : Prop where
  sizes : Sizes O X
  p : Words 32 X.P 0 (Model.radixed w)
  p_outside : Outside X.P O.ptr.bytes 0 (4 * w.size)
  b : X.B = O.budget.bytes
  block : Copying O w A 34 X.K
  ftab : Words 32 X.F 0 (Model.counts w)
  ftab_outside : Outside X.F O.ftab.bytes 0 (4 * 65537)

theorem reach_placed (h : Hyps E m A O w wf) (verb : BitVec 32) (X : Bytes)
    (hX : Counted O w A X) :
    ∃ X', Placed O w A X' ∧
      Reach E (lbl .bb171 m A w verb) (mem E m A X)
        (lbl (.bb281 (BitVec.ofNat 32 0)) m A w verb) (mem E m A X') := by
  have hn := h.n_le
  have hn' := h.n_ge
  have hfs := h.ftab_size
  have hps := h.ptr_size
  have hs := hX.sizes
  have hb0 : Cell 8 X.K 0 0 (byte w 0) := hX.block.block 0 (by omega)
  have hb0lt := byte_lt w 0
  have hsh : ((((BitVec.ofNat 8 (byte w 0)).setWidth 32) <<< 8).setWidth 16) =
      BitVec.ofNat 16 (byte w 0 * 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have r1 : Reach E (lbl .bb171 m A w verb) (mem E m A X)
      (lbl (.bb178 (BitVec.ofInt 32 ((w.size : Int) - 1)) (BitVec.ofNat 16 (byte w 0 * 256)))
        m A w verb) (mem E m A X) := by
    refine Reach.one ?_
    show (bb171 E _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb171
    rw [run_bind, gep_blk0 h hs]
    dsimp only
    rw [run_bind, load_blk0 h hs (byte w 0) hb0]
    dsimp only
    rw [run_bind]
    simp only [Bits.setWidth_ofBitVec]
    rw [run_shl (by decide)]
    dsimp only
    rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_subN _ 1 (by omega) (by omega)]
    dsimp only
    rw [run_pure]
    simp only [Bits.setWidth_ofBitVec, Bits.phi_ofBitVec]
    rw [show (8 : BitVec 32).toNat = 8 from rfl, hsh, ofInt_pred _ (by omega)]
  have hplacing : Placing O w w.size X.P X.F := by
    refine ⟨fun x hx hxn => absurd hxn (by omega), by rw [hX.p]; exact outside_refl _ _ _,
      fun b hb => ?_, hX.ftab_outside⟩
    rw [← Radix.countLe_eq]
    exact hX.ftab b hb
  have hw0 : byte w w.size = byte w 0 := by simpa using byte_add_size w 0
  obtain ⟨P, F, hc, r2⟩ := reach_place4 h verb w.size (byte w 0 * 256) (Nat.le_refl _)
    (by omega) (by omega) X hs hX.block.block hplacing
  have hs' : Sizes O { X with P := P, F := F } :=
    { hs with P := hc.ptr_outside.1, F := hc.ftab_outside.1 }
  refine ⟨{ X with P := P, F := F }, ?_, r1.trans r2⟩
  have hradix := Radix.radix_spec w (by omega)
  have hspec := Radix.place_spec w (by omega)
    (Model.prefixSums (Model.hist w w.size (Array.replicate 65537 0)))
    (Array.replicate w.size 0)
    (Radix.prefixSums_spec w _ (Radix.hist_spec w (by omega)).1
      (Radix.hist_spec w (by omega)).2).1 (by simp)
    (Radix.prefixSums_spec w _ (Radix.hist_spec w (by omega)).1
      (Radix.hist_spec w (by omega)).2).2
  have hpos : ∀ x, x < w.size → (Model.radixed w)[place_ w x]! = x :=
    fun x hx => hspec.2.2.2 x (by omega) hx
  have hPs : P.size = O.ptr.bytes.size := hc.ptr_outside.1
  have hFs : F.size = O.ftab.bytes.size := hc.ftab_outside.1
  refine ⟨hs', ?_, hc.ptr_outside, hX.b, hX.block, ?_, hc.ftab_outside⟩
  · have hsz : (Model.radixed w).size = w.size := hradix.2.1
    refine ⟨by simp only [hsz]; omega, fun r hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Bzip2.Proofs.Bwt.CountingSort.pos_surjective (key2 w) w.size r
      (by omega)
    show Cell 32 P 0 (place_ w x) (Model.radixed w)[place_ w x]!
    rw [hpos x hx]
    exact hc.ptr x (by omega) hx
  · have hsz : (Model.counts w).size = 65537 := hradix.1.1
    refine ⟨by simp only [hsz]; omega, fun b hb => ?_⟩
    have hb' : b < 65537 := by omega
    have e : (Model.counts w)[b]! = countLt w b := hradix.1.2 b (by omega)
    have := hc.ftab b hb'
    rwa [Radix.countEq_zero, Nat.add_zero, ← e] at this

end

end Bzip2.Bridge.Fn.mainSort

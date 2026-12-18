import unRLE_obuf_to_output_FAST.RandB

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop, nodes 31 to 39

The run's count and the next `k0` (`bzlib.c:582-586`): node 31 is the bound check of
`BZ_GET_FAST(k1)`, nodes 32 to 34 its read and `BZ_RAND_UPD_MASK` (the first byte's nodes 11 to
13, with `k1` in slot 43), node 35 `s->rNToGo--`, `k1 ^= BZ_RAND_MASK; s->nblock_used++;`,
`s->state_out_len = ((Int32)k1) + 4;` and the bound check of `BZ_GET_FAST(s->k0)`. Nodes 36 to 39
are `BZ_GET_FAST(s->k0); BZ_RAND_UPD_MASK; s->k0 ^= BZ_RAND_MASK; s->nblock_used++;`, which
read and write `s->k0` itself; node 39 goes back to the top of the loop (node 1).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- `s->k0 ^= BZ_RAND_MASK` on the `Int32` field (`bzlib.c:586`). -/
theorem k0_mask (k : UInt8) (p : Prop) [Decidable p] :
    BitVec.ofNat 32 k.toNat ^^^ (if p then BitVec.ofInt 32 1 else BitVec.ofInt 32 0) =
      BitVec.ofNat 32 (if p then k ^^^ 1 else k).toNat := by
  split
  · apply BitVec.eq_of_toNat_eq
    have hk := k.toNat_lt
    have h1 : k.toNat ^^^ 1 < 2 ^ 8 := Nat.xor_lt_two_pow hk (by decide)
    rw [i32_1]
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, UInt8.toNat_xor,
      show (1 : UInt8).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k.toNat ^^^ 1 < 2 ^ 32)]
  · rw [i32_0, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.xor_zero]

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {f0 : Fl} {r : Regs} {lo hi : BitVec 32}

/-- Node 31, `bb341`: the bound check of `BZ_GET_FAST(k1)` (`bzlib.c:582`,
`bzlib_private.h:446`), which does not fire. -/
theorem r31 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size)
    (k : ∀ st', Keeps st st' [35] → Ends env 32 st' s Q) :
    Ends env 31 st s Q := by
  un_step 31 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, bound_ok G ht, Bool.false_eq_true, ↓reduceIte]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (keeps_write _ _ _)

/-- Node 32, `bb349`: `BZ_GET_FAST(k1)`'s read, `s->tPos = s->tt[s->tPos]; k1 = (UChar)(s->tPos &
0xff); s->tPos >>= 8;` (`bzlib_private.h:447-449`), and `BZ_RAND_UPD_MASK`'s test
`if (s->rNToGo == 0)` (`bzlib_private.h:144`). -/
theorem r32 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size) (hrn : r.walk.rand.rNToGo < 2 ^ 31)
    (k33 : r.walk.rand.rNToGo = 0 → ∀ st' s',
      st' 43 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [43] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 33 st' s' Q)
    (k35 : r.walk.rand.rNToGo ≠ 0 → ∀ st' s',
      st' 43 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [43] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 35 st' s' Q) :
    Ends env 32 st s Q := by
  have hM2 := (hM.wr_tp hc (c.tt[r.walk.tPos]!).toBitVec).wr_tp hc
    (BitVec.ofNat 32 (c.tt[r.walk.tPos]! >>> 8).toNat)
  un_step 32 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_tt' hc hM.k _ ht (by have := G.size; have := G.bs; omega), low_byte,
    ge32_8, link_bits, Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rNToGo = 0
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    refine k33 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    refine k35 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2

/-- Node 33, `bb368`: `BZ_RAND_UPD_MASK`'s reload, `s->rNToGo = BZ2_rNums[s->rTPos];
s->rTPos++; if (s->rTPos == 512)` (`bzlib_private.h:145-147`). -/
theorem r33 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hrp : r.walk.rand.rTPos < 512)
    (k34 : r.walk.rand.rTPos + 1 = 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 34 st s' Q)
    (k35 : r.walk.rand.rTPos + 1 ≠ 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 35 st s' Q) :
    Ends env 33 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 Rand.rNums[r.walk.rand.rTPos]!)).wr_rp hc
    (BitVec.ofNat 32 (r.walk.rand.rTPos + 1))
  un_step 33 [hK.s0, hK.rn]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_rn' hc hM.k _ hrp, saddOverflow_one r.walk.rand.rTPos (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rTPos + 1 = 512
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k34 h _ (by simpa only [Fr] using hM2)
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k35 h _ (by simpa only [Fr] using hM2)

/-- Node 34, `bb381`: `s->rTPos = 0;` (`bzlib_private.h:147`). -/
theorem r34 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
      rand := { r.walk.rand with rTPos := 0 } } } lo hi) → Ends env 35 st s' Q) :
    Ends env 34 st s Q := by
  have hM2 := hM.wr_rp hc (BitVec.ofInt 32 0)
  un_step 34 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, i32_0] using hM2)

set_option maxRecDepth 20000 in
/-- Node 35, `bb384`: `s->rNToGo--;` (`bzlib_private.h:149`), `k1 ^= BZ_RAND_MASK;
s->nblock_used++; s->state_out_len = ((Int32)k1) + 4;` (`bzlib.c:583-584`) and the bound check of
`BZ_GET_FAST(s->k0)` (`bzlib.c:585`, `bzlib_private.h:446`), which does not fire. -/
theorem r35 {k1 : UInt8} (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (h43 : st 43 = PoisonOr.value k1.toBitVec)
    (hn : 0 < r.walk.rand.rNToGo) (hn' : r.walk.rand.rNToGo < 2 ^ 31)
    (hu : r.walk.used ≤ c.nb + 1) (ht : r.walk.tPos < c.tt.size)
    (k : ∀ st' s', Keeps st st' [35] →
      M c rb s0 s' (Fr c f0 { r with
        len := (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toNat + 4,
        walk := { r.walk with
          used := r.walk.used + 1,
          rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 36 st' s' Q) :
    Ends env 35 st s Q := by
  have hb := (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toNat_lt
  have hM2 := ((hM.wr_rn hc (BitVec.ofNat 32 (r.walk.rand.rNToGo - 1))).wr_used hc
    (BitVec.ofNat 32 (r.walk.used + 1))).wr_len hc
    (BitVec.ofNat 32 ((if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toNat + 4))
  have hnb := G.nb
  un_step 35 [hK.s0, h43]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, saddOverflow_m1 _ hn hn', sub_one32 _ hn (by omega),
    saddOverflow_one r.walk.used (by omega), add_one32,
    zext_byte, Bool.false_eq_true, ↓reduceIte, eq32_1 (r.walk.rand.rNToGo - 1) (by omega),
    mask_byte,
    saddOverflow_four (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toNat (by omega),
    add_four32, bound_ok G ht]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  refine k _ _ (keeps_write _ _ _) ?_
  simpa only [Fr] using hM2

set_option maxRecDepth 20000 in
/-- Node 36, `bb409`: `BZ_GET_FAST(s->k0)`'s read, `s->tPos = s->tt[s->tPos]; s->k0 =
(UChar)(s->tPos & 0xff); s->tPos >>= 8;` (`bzlib_private.h:447-449`), and `BZ_RAND_UPD_MASK`'s
test `if (s->rNToGo == 0)` (`bzlib_private.h:144`). -/
theorem r36 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size) (hrn : r.walk.rand.rNToGo < 2 ^ 31)
    (k37 : r.walk.rand.rNToGo = 0 → ∀ s',
      M c rb s0 s' (Fr c f0 { r with
        k0 := (c.tt[r.walk.tPos]! &&& 0xff).toUInt8,
        walk := { r.walk with tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) →
      Ends env 37 st s' Q)
    (k39 : r.walk.rand.rNToGo ≠ 0 → ∀ s',
      M c rb s0 s' (Fr c f0 { r with
        k0 := (c.tt[r.walk.tPos]! &&& 0xff).toUInt8,
        walk := { r.walk with tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) →
      Ends env 39 st s' Q) :
    Ends env 36 st s Q := by
  have hM2 := ((hM.wr_tp hc (c.tt[r.walk.tPos]!).toBitVec).wr_k0 hc
    (BitVec.ofNat 32 (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toNat)).wr_tp hc
    (BitVec.ofNat 32 (c.tt[r.walk.tPos]! >>> 8).toNat)
  un_step 36 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_tt' hc hM.k _ ht (by have := G.size; have := G.bs; omega), low_byte,
    zext_byte, ge32_8, link_bits, Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rNToGo = 0
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k37 h _ (by simpa only [Fr] using hM2)
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k39 h _ (by simpa only [Fr] using hM2)

/-- Node 37, `bb430`: `BZ_RAND_UPD_MASK`'s reload, `s->rNToGo = BZ2_rNums[s->rTPos];
s->rTPos++; if (s->rTPos == 512)` (`bzlib_private.h:145-147`). -/
theorem r37 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hrp : r.walk.rand.rTPos < 512)
    (k38 : r.walk.rand.rTPos + 1 = 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 38 st s' Q)
    (k39 : r.walk.rand.rTPos + 1 ≠ 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 39 st s' Q) :
    Ends env 37 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 Rand.rNums[r.walk.rand.rTPos]!)).wr_rp hc
    (BitVec.ofNat 32 (r.walk.rand.rTPos + 1))
  un_step 37 [hK.s0, hK.rn]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_rn' hc hM.k _ hrp, saddOverflow_one r.walk.rand.rTPos (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rTPos + 1 = 512
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k38 h _ (by simpa only [Fr] using hM2)
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k39 h _ (by simpa only [Fr] using hM2)

/-- Node 38, `bb443`: `s->rTPos = 0;` (`bzlib_private.h:147`). -/
theorem r38 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
      rand := { r.walk.rand with rTPos := 0 } } } lo hi) → Ends env 39 st s' Q) :
    Ends env 38 st s Q := by
  have hM2 := hM.wr_rp hc (BitVec.ofInt 32 0)
  un_step 38 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, i32_0] using hM2)

/-- Node 39, `bb446`: `s->rNToGo--;` (`bzlib_private.h:149`), `s->k0 ^= BZ_RAND_MASK;
s->nblock_used++;` (`bzlib.c:586`), and back to the top of the loop (node 1). -/
theorem r39 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hn : 0 < r.walk.rand.rNToGo) (hn' : r.walk.rand.rNToGo < 2 ^ 31)
    (hu : r.walk.used ≤ c.nb + 1)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with
        k0 := if r.walk.rand.rNToGo - 1 = 1 then r.k0 ^^^ 1 else r.k0,
        walk := { r.walk with
          used := r.walk.used + 1,
          rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 1 st s' Q) :
    Ends env 39 st s Q := by
  have hM2 := ((hM.wr_rn hc (BitVec.ofNat 32 (r.walk.rand.rNToGo - 1))).wr_k0 hc
    (BitVec.ofNat 32 (if r.walk.rand.rNToGo - 1 = 1 then r.k0 ^^^ 1 else r.k0).toNat)).wr_used hc
    (BitVec.ofNat 32 (r.walk.used + 1))
  have hnb := G.nb
  un_step 39 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, saddOverflow_m1 _ hn hn', sub_one32 _ hn (by omega),
    saddOverflow_one r.walk.used (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte, eq32_1 (r.walk.rand.rNToGo - 1) (by omega), k0_mask]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr] using hM2)

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

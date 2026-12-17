import unRLE_obuf_to_output_FAST.RandB

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop, nodes 17 to 30

The run's second byte (`bzlib.c:570-574`, nodes 17 to 23) and third byte (`bzlib.c:576-580`,
nodes 24 to 30). Each is the first byte's code (`RandB`, nodes 10 to 16) with
`state_out_len = 2` or `3` and no store to `state_out_ch`; `k1` is in slots 39 and 40, then 41
and 42.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {f0 : Fl} {r : Regs} {lo hi : BitVec 32}

/-- Node 17, `bb193`: `s->state_out_len = 2;` and the bound check of `BZ_GET_FAST(k1)`
(`bzlib.c:570-571`, `bzlib_private.h:446`), which does not fire. -/
theorem r17 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size)
    (k : ∀ st' s', Keeps st st' [35] →
      M c rb s0 s' (Fr c f0 { r with len := 2 } lo hi) → Ends env 18 st' s' Q) :
    Ends env 17 st s Q := by
  have hM2 := hM.wr_len hc (BitVec.ofInt 32 2)
  un_step 17 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, bound_ok G ht, Bool.false_eq_true, ↓reduceIte]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  refine k _ _ (keeps_write _ _ _) ?_
  simpa only [Fr, i32_2] using hM2

/-- Node 18, `bb202`: `BZ_GET_FAST(k1)`'s read, `s->tPos = s->tt[s->tPos]; k1 = (UChar)(s->tPos &
0xff); s->tPos >>= 8;` (`bzlib_private.h:447-449`), and `BZ_RAND_UPD_MASK`'s test
`if (s->rNToGo == 0)` (`bzlib_private.h:144`). -/
theorem r18 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size) (hrn : r.walk.rand.rNToGo < 2 ^ 31)
    (k19 : r.walk.rand.rNToGo = 0 → ∀ st' s',
      st' 39 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [39] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 19 st' s' Q)
    (k21 : r.walk.rand.rNToGo ≠ 0 → ∀ st' s',
      st' 39 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [39] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 21 st' s' Q) :
    Ends env 18 st s Q := by
  have hM2 := (hM.wr_tp hc (c.tt[r.walk.tPos]!).toBitVec).wr_tp hc
    (BitVec.ofNat 32 (c.tt[r.walk.tPos]! >>> 8).toNat)
  un_step 18 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_tt' hc hM.k _ ht (by have := G.size; have := G.bs; omega), low_byte,
    ge32_8, link_bits, Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rNToGo = 0
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    refine k19 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    refine k21 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2

/-- Node 19, `bb221`: `BZ_RAND_UPD_MASK`'s reload, `s->rNToGo = BZ2_rNums[s->rTPos];
s->rTPos++; if (s->rTPos == 512)` (`bzlib_private.h:145-147`). -/
theorem r19 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hrp : r.walk.rand.rTPos < 512)
    (k20 : r.walk.rand.rTPos + 1 = 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 20 st s' Q)
    (k21 : r.walk.rand.rTPos + 1 ≠ 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 21 st s' Q) :
    Ends env 19 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 Rand.rNums[r.walk.rand.rTPos]!)).wr_rp hc
    (BitVec.ofNat 32 (r.walk.rand.rTPos + 1))
  un_step 19 [hK.s0, hK.rn]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_rn' hc hM.k _ hrp, saddOverflow_one r.walk.rand.rTPos (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rTPos + 1 = 512
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k20 h _ (by simpa only [Fr] using hM2)
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k21 h _ (by simpa only [Fr] using hM2)

/-- Node 20, `bb234`: `s->rTPos = 0;` (`bzlib_private.h:147`). -/
theorem r20 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
      rand := { r.walk.rand with rTPos := 0 } } } lo hi) → Ends env 21 st s' Q) :
    Ends env 20 st s Q := by
  have hM2 := hM.wr_rp hc (BitVec.ofInt 32 0)
  un_step 20 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, i32_0] using hM2)

/-- Node 21, `bb237`: `s->rNToGo--;` (`bzlib_private.h:149`), `k1 ^= BZ_RAND_MASK;
s->nblock_used++; if (s->nblock_used == s->save_nblock+1) continue;` (`bzlib.c:572-573`). -/
theorem r21 {k1 : UInt8} (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (h39 : st 39 = PoisonOr.value k1.toBitVec)
    (hn : 0 < r.walk.rand.rNToGo) (hn' : r.walk.rand.rNToGo < 2 ^ 31)
    (hu : r.walk.used ≤ c.nb + 1)
    (k1' : r.walk.used + 1 = c.nb + 1 → ∀ st' s', st' 40 = PoisonOr.value
        (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toBitVec → Keeps st st' [40] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        used := r.walk.used + 1, rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 1 st' s' Q)
    (k22 : r.walk.used + 1 ≠ c.nb + 1 → ∀ st' s', st' 40 = PoisonOr.value
        (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toBitVec → Keeps st st' [40] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        used := r.walk.used + 1, rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 22 st' s' Q) :
    Ends env 21 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 (r.walk.rand.rNToGo - 1))).wr_used hc
    (BitVec.ofNat 32 (r.walk.used + 1))
  have hnb := G.nb
  un_step 21 [hK.s0, h39]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, saddOverflow_m1 _ hn hn', sub_one32 _ hn (by omega),
    saddOverflow_one r.walk.used (by omega), saddOverflow_one c.nb (by omega), add_one32,
    zext_byte, Bool.false_eq_true, ↓reduceIte, eq32_1 (r.walk.rand.rNToGo - 1) (by omega),
    mask_byte]
  by_cases h : r.walk.used + 1 = c.nb + 1
  · un_br [eq32 (r.walk.used + 1) (c.nb + 1) (by omega) (by omega), eq_true h, Nat.reducePow,
      Nat.cast_ofNat]
    exact k1' h _ _ (by un_slot) (keeps_write _ _ _) (by simpa only [Fr] using hM2)
  · un_br [eq32 (r.walk.used + 1) (c.nb + 1) (by omega) (by omega), eq_false h, Nat.reducePow,
      Nat.cast_ofNat]
    exact k22 h _ _ (by un_slot) (keeps_write _ _ _) (by simpa only [Fr] using hM2)

/-- Node 22, `bb259`: `if (k1 != s->k0)` (`bzlib.c:574`). -/
theorem r22 {k1 : UInt8} (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (h40 : st 40 = PoisonOr.value k1.toBitVec)
    (k23 : k1 ≠ r.k0 → Ends env 23 st s Q) (k24 : k1 = r.k0 → Ends env 24 st s Q) :
    Ends env 22 st s Q := by
  un_step 22 [h40, hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  by_cases h : k1 = r.k0
  · un_br [zext_eq, eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k24 h
  · un_br [zext_eq, eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k23 h

/-- Node 23, `bb264`: `{ s->k0 = k1; continue; }` (`bzlib.c:574`). -/
theorem r23 {k1 : UInt8} (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (h40 : st 40 = PoisonOr.value k1.toBitVec)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with k0 := k1 } lo hi) → Ends env 1 st s' Q) :
    Ends env 23 st s Q := by
  have hM2 := hM.wr_k0 hc (BitVec.zeroExtend 32 k1.toBitVec)
  un_step 23 [h40, hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, zext_byte] using hM2)

/-- Node 24, `bb267`: `s->state_out_len = 3;` and the bound check of `BZ_GET_FAST(k1)`
(`bzlib.c:576-577`, `bzlib_private.h:446`), which does not fire. -/
theorem r24 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size)
    (k : ∀ st' s', Keeps st st' [35] →
      M c rb s0 s' (Fr c f0 { r with len := 3 } lo hi) → Ends env 25 st' s' Q) :
    Ends env 24 st s Q := by
  have hM2 := hM.wr_len hc (BitVec.ofInt 32 3)
  un_step 24 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, bound_ok G ht, Bool.false_eq_true, ↓reduceIte]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  refine k _ _ (keeps_write _ _ _) ?_
  simpa only [Fr, i32_3] using hM2

/-- Node 25, `bb276`: `BZ_GET_FAST(k1)`'s read, `s->tPos = s->tt[s->tPos]; k1 = (UChar)(s->tPos &
0xff); s->tPos >>= 8;` (`bzlib_private.h:447-449`), and `BZ_RAND_UPD_MASK`'s test
`if (s->rNToGo == 0)` (`bzlib_private.h:144`). -/
theorem r25 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size) (hrn : r.walk.rand.rNToGo < 2 ^ 31)
    (k26 : r.walk.rand.rNToGo = 0 → ∀ st' s',
      st' 41 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [41] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 26 st' s' Q)
    (k28 : r.walk.rand.rNToGo ≠ 0 → ∀ st' s',
      st' 41 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [41] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 28 st' s' Q) :
    Ends env 25 st s Q := by
  have hM2 := (hM.wr_tp hc (c.tt[r.walk.tPos]!).toBitVec).wr_tp hc
    (BitVec.ofNat 32 (c.tt[r.walk.tPos]! >>> 8).toNat)
  un_step 25 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_tt' hc hM.k _ ht (by have := G.size; have := G.bs; omega), low_byte,
    ge32_8, link_bits, Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rNToGo = 0
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    refine k26 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    refine k28 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2

/-- Node 26, `bb295`: `BZ_RAND_UPD_MASK`'s reload, `s->rNToGo = BZ2_rNums[s->rTPos];
s->rTPos++; if (s->rTPos == 512)` (`bzlib_private.h:145-147`). -/
theorem r26 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hrp : r.walk.rand.rTPos < 512)
    (k27 : r.walk.rand.rTPos + 1 = 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 27 st s' Q)
    (k28 : r.walk.rand.rTPos + 1 ≠ 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 28 st s' Q) :
    Ends env 26 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 Rand.rNums[r.walk.rand.rTPos]!)).wr_rp hc
    (BitVec.ofNat 32 (r.walk.rand.rTPos + 1))
  un_step 26 [hK.s0, hK.rn]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_rn' hc hM.k _ hrp, saddOverflow_one r.walk.rand.rTPos (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rTPos + 1 = 512
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k27 h _ (by simpa only [Fr] using hM2)
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k28 h _ (by simpa only [Fr] using hM2)

/-- Node 27, `bb308`: `s->rTPos = 0;` (`bzlib_private.h:147`). -/
theorem r27 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
      rand := { r.walk.rand with rTPos := 0 } } } lo hi) → Ends env 28 st s' Q) :
    Ends env 27 st s Q := by
  have hM2 := hM.wr_rp hc (BitVec.ofInt 32 0)
  un_step 27 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, i32_0] using hM2)

/-- Node 28, `bb311`: `s->rNToGo--;` (`bzlib_private.h:149`), `k1 ^= BZ_RAND_MASK;
s->nblock_used++; if (s->nblock_used == s->save_nblock+1) continue;` (`bzlib.c:578-579`). -/
theorem r28 {k1 : UInt8} (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (h41 : st 41 = PoisonOr.value k1.toBitVec)
    (hn : 0 < r.walk.rand.rNToGo) (hn' : r.walk.rand.rNToGo < 2 ^ 31)
    (hu : r.walk.used ≤ c.nb + 1)
    (k1' : r.walk.used + 1 = c.nb + 1 → ∀ st' s', st' 42 = PoisonOr.value
        (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toBitVec → Keeps st st' [42] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        used := r.walk.used + 1, rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 1 st' s' Q)
    (k29 : r.walk.used + 1 ≠ c.nb + 1 → ∀ st' s', st' 42 = PoisonOr.value
        (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toBitVec → Keeps st st' [42] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        used := r.walk.used + 1, rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 29 st' s' Q) :
    Ends env 28 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 (r.walk.rand.rNToGo - 1))).wr_used hc
    (BitVec.ofNat 32 (r.walk.used + 1))
  have hnb := G.nb
  un_step 28 [hK.s0, h41]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, saddOverflow_m1 _ hn hn', sub_one32 _ hn (by omega),
    saddOverflow_one r.walk.used (by omega), saddOverflow_one c.nb (by omega), add_one32,
    zext_byte, Bool.false_eq_true, ↓reduceIte, eq32_1 (r.walk.rand.rNToGo - 1) (by omega),
    mask_byte]
  by_cases h : r.walk.used + 1 = c.nb + 1
  · un_br [eq32 (r.walk.used + 1) (c.nb + 1) (by omega) (by omega), eq_true h, Nat.reducePow,
      Nat.cast_ofNat]
    exact k1' h _ _ (by un_slot) (keeps_write _ _ _) (by simpa only [Fr] using hM2)
  · un_br [eq32 (r.walk.used + 1) (c.nb + 1) (by omega) (by omega), eq_false h, Nat.reducePow,
      Nat.cast_ofNat]
    exact k29 h _ _ (by un_slot) (keeps_write _ _ _) (by simpa only [Fr] using hM2)

/-- Node 29, `bb333`: `if (k1 != s->k0)` (`bzlib.c:580`). -/
theorem r29 {k1 : UInt8} (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (h42 : st 42 = PoisonOr.value k1.toBitVec)
    (k30 : k1 ≠ r.k0 → Ends env 30 st s Q) (k31 : k1 = r.k0 → Ends env 31 st s Q) :
    Ends env 29 st s Q := by
  un_step 29 [h42, hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  by_cases h : k1 = r.k0
  · un_br [zext_eq, eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k31 h
  · un_br [zext_eq, eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k30 h

/-- Node 30, `bb338`: `{ s->k0 = k1; continue; }` (`bzlib.c:580`). -/
theorem r30 {k1 : UInt8} (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (h42 : st 42 = PoisonOr.value k1.toBitVec)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with k0 := k1 } lo hi) → Ends env 1 st s' Q) :
    Ends env 30 st s Q := by
  have hM2 := hM.wr_k0 hc (BitVec.zeroExtend 32 k1.toBitVec)
  un_step 30 [h42, hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, zext_byte] using hM2)


end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

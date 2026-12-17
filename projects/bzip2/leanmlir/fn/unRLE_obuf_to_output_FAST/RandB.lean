import unRLE_obuf_to_output_FAST.RandA

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop, nodes 8 to 16

Node 8 and 9 are the two returns before a new run (`bzlib.c:557-561`); nodes 10 to 16 are the
run's first byte (`bzlib.c:563-568`): `state_out_len = 1`, `state_out_ch = k0`, then
`BZ_GET_FAST(k1)` (`bzlib_private.h:444-449`, node 10's bound check and node 11's read),
`BZ_RAND_UPD_MASK` (`bzlib_private.h:143-149`, nodes 11 to 14), `k1 ^= BZ_RAND_MASK`,
`nblock_used++` and the two tests (nodes 14 to 16).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem i32_1 : BitVec.ofInt 32 1 = BitVec.ofNat 32 1 := by decide
theorem i32_0 : BitVec.ofInt 32 0 = BitVec.ofNat 32 0 := by decide

theorem eq32_512 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a = BitVec.ofInt 32 512) = (a = 512) := eq32_lit a 512 ha (by omega)

theorem mask_one (x : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 x ^^^ BitVec.ofNat 32 1) = x ^^^ 1#8 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have h1 : x.toNat ^^^ 1 < 2 ^ 8 := Nat.xor_lt_two_pow hx (by decide)
  have h2 : x.toNat < 2 ^ 32 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_xor,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  simpa using h1

/-- `k1 ^= BZ_RAND_MASK` on the byte (`bzlib.c:566`): the low bit flips when `rNToGo == 1`. -/
theorem mask_byte (k : UInt8) (p : Prop) [Decidable p] :
    BitVec.truncate 8 (BitVec.ofNat 32 k.toNat ^^^
      (if p then BitVec.ofInt 32 1 else BitVec.ofInt 32 0)) = (if p then k ^^^ 1 else k).toBitVec := by
  split
  · rw [UInt8.toBitVec_xor, i32_1, ← zext_byte]
    exact mask_one k.toBitVec
  · rw [i32_0, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.xor_zero, trunc_byte]

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {f0 : Fl} {r : Regs} {lo hi : BitVec 32}

/-- Node 8, `bb99`: `if (s->nblock_used == s->save_nblock+1) return False;` (`bzlib.c:557`). -/
theorem r8 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hu : r.walk.used ≤ c.nb + 2)
    (k67 : r.walk.used = c.nb + 1 → ∀ st', st' 35 = PoisonOr.value (BitVec.ofInt 8 0) →
      Keeps st st' [35] → Ends env 67 st' s Q)
    (k9 : r.walk.used ≠ c.nb + 1 → ∀ st', Keeps st st' [35] → Ends env 9 st' s Q) :
    Ends env 8 st s Q := by
  have hnb := G.nb
  un_step 8 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, saddOverflow_one c.nb (by omega), add_one32, Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.used = c.nb + 1
  · un_br [eq32 r.walk.used (c.nb + 1) (by omega) (by omega),
      beq32 r.walk.used (c.nb + 1) (by omega) (by omega), eq_true h]
    exact k67 h _ (by un_slot) (keeps_write _ _ _)
  · un_br [eq32 r.walk.used (c.nb + 1) (by omega) (by omega),
      beq32 r.walk.used (c.nb + 1) (by omega) (by omega), eq_false h]
    exact k9 h _ (keeps_write _ _ _)

/-- Node 9, `bb107`: `if (s->nblock_used > s->save_nblock+1) return True;` (`bzlib.c:560-561`). -/
theorem r9 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hu : r.walk.used ≤ c.nb + 2)
    (k67 : c.nb + 1 < r.walk.used → ∀ st', st' 35 = PoisonOr.value (BitVec.ofInt 8 1) →
      Keeps st st' [35] → Ends env 67 st' s Q)
    (k10 : ¬ c.nb + 1 < r.walk.used → ∀ st', Keeps st st' [35] → Ends env 10 st' s Q) :
    Ends env 9 st s Q := by
  have hnb := G.nb
  un_step 9 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, saddOverflow_one c.nb (by omega), add_one32, Bool.false_eq_true, ↓reduceIte]
  by_cases h : c.nb + 1 < r.walk.used
  · un_br [slt_ofNat32 (c.nb + 1) r.walk.used (by omega) (by omega), eq_true h]
    exact k67 h _ (by un_slot) (keeps_write _ _ _)
  · un_br [slt_ofNat32 (c.nb + 1) r.walk.used (by omega) (by omega), eq_false h]
    exact k10 h _ (keeps_write _ _ _)

/-- Node 10, `bb115`: `s->state_out_len = 1; s->state_out_ch = s->k0;` and the bound check of
`BZ_GET_FAST(k1)` (`bzlib.c:563-564`, `bzlib_private.h:446`), which does not fire. -/
theorem r10 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size)
    (k : ∀ st' s', Keeps st st' [35] →
      M c rb s0 s' (Fr c f0 { r with len := 1, ch := r.k0 } lo hi) → Ends env 11 st' s' Q) :
    Ends env 10 st s Q := by
  have hM2 := (hM.wr_len hc (BitVec.ofInt 32 1)).wr_ch hc r.k0.toBitVec
  un_step 10 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, trunc_byte, bound_ok G ht, Bool.false_eq_true, ↓reduceIte]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  refine k _ _ (keeps_write _ _ _) ?_
  simpa only [Fr, i32_1] using hM2

/-- Node 11, `bb128`: `BZ_GET_FAST(k1)`'s read, `s->tPos = s->tt[s->tPos]; k1 = (UChar)(s->tPos &
0xff); s->tPos >>= 8;` (`bzlib_private.h:447-449`), and `BZ_RAND_UPD_MASK`'s test
`if (s->rNToGo == 0)` (`bzlib_private.h:144`). -/
theorem r11 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (ht : r.walk.tPos < c.tt.size) (hrn : r.walk.rand.rNToGo < 2 ^ 31)
    (k12 : r.walk.rand.rNToGo = 0 → ∀ st' s',
      st' 37 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [37] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 12 st' s' Q)
    (k14 : r.walk.rand.rNToGo ≠ 0 → ∀ st' s',
      st' 37 = PoisonOr.value (c.tt[r.walk.tPos]! &&& 0xff).toUInt8.toBitVec → Keeps st st' [37] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        tPos := (c.tt[r.walk.tPos]! >>> 8).toNat } } lo hi) → Ends env 14 st' s' Q) :
    Ends env 11 st s Q := by
  have hM2 := (hM.wr_tp hc (c.tt[r.walk.tPos]!).toBitVec).wr_tp hc
    (BitVec.ofNat 32 (c.tt[r.walk.tPos]! >>> 8).toNat)
  un_step 11 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_tt' hc hM.k _ ht (by have := G.size; have := G.bs; omega), low_byte,
    ge32_8, link_bits, Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rNToGo = 0
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    refine k12 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2
  · un_br [eq32_0 r.walk.rand.rNToGo (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    refine k14 h _ _ (by un_slot) (keeps_write _ _ _) ?_
    simpa only [Fr] using hM2

/-- Node 12, `bb147`: `BZ_RAND_UPD_MASK`'s reload, `s->rNToGo = BZ2_rNums[s->rTPos];
s->rTPos++; if (s->rTPos == 512)` (`bzlib_private.h:145-147`). -/
theorem r12 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hrp : r.walk.rand.rTPos < 512)
    (k13 : r.walk.rand.rTPos + 1 = 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 13 st s' Q)
    (k14 : r.walk.rand.rTPos + 1 ≠ 512 → ∀ s', M c rb s0 s' (Fr c f0 { r with walk :=
      { r.walk with
        rand := ⟨Rand.rNums[r.walk.rand.rTPos]!, r.walk.rand.rTPos + 1⟩ } } lo hi) → Ends env 14 st s' Q) :
    Ends env 12 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 Rand.rNums[r.walk.rand.rTPos]!)).wr_rp hc
    (BitVec.ofNat 32 (r.walk.rand.rTPos + 1))
  un_step 12 [hK.s0, hK.rn]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, ld_rn' hc hM.k _ hrp, saddOverflow_one r.walk.rand.rTPos (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h : r.walk.rand.rTPos + 1 = 512
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k13 h _ (by simpa only [Fr] using hM2)
  · un_br [eq32_512 (r.walk.rand.rTPos + 1) (by omega), eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k14 h _ (by simpa only [Fr] using hM2)

/-- Node 13, `bb160`: `s->rTPos = 0;` (`bzlib_private.h:147`). -/
theorem r13 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
      rand := { r.walk.rand with rTPos := 0 } } } lo hi) → Ends env 14 st s' Q) :
    Ends env 13 st s Q := by
  have hM2 := hM.wr_rp hc (BitVec.ofInt 32 0)
  un_step 13 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, i32_0] using hM2)

/-- Node 14, `bb163`: `s->rNToGo--;` (`bzlib_private.h:149`), `k1 ^= BZ_RAND_MASK;
s->nblock_used++; if (s->nblock_used == s->save_nblock+1) continue;` (`bzlib.c:566-567`). -/
theorem r14 {k1 : UInt8} (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (h37 : st 37 = PoisonOr.value k1.toBitVec)
    (hn : 0 < r.walk.rand.rNToGo) (hn' : r.walk.rand.rNToGo < 2 ^ 31)
    (hu : r.walk.used ≤ c.nb + 1)
    (k1' : r.walk.used + 1 = c.nb + 1 → ∀ st' s', st' 38 = PoisonOr.value
        (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toBitVec → Keeps st st' [38] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        used := r.walk.used + 1, rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 1 st' s' Q)
    (k15 : r.walk.used + 1 ≠ c.nb + 1 → ∀ st' s', st' 38 = PoisonOr.value
        (if r.walk.rand.rNToGo - 1 = 1 then k1 ^^^ 1 else k1).toBitVec → Keeps st st' [38] →
      M c rb s0 s' (Fr c f0 { r with walk := { r.walk with
        used := r.walk.used + 1, rand := ⟨r.walk.rand.rNToGo - 1, r.walk.rand.rTPos⟩ } } lo hi) →
      Ends env 15 st' s' Q) :
    Ends env 14 st s Q := by
  have hM2 := (hM.wr_rn hc (BitVec.ofNat 32 (r.walk.rand.rNToGo - 1))).wr_used hc
    (BitVec.ofNat 32 (r.walk.used + 1))
  have hnb := G.nb
  un_step 14 [hK.s0, h37]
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
    exact k15 h _ _ (by un_slot) (keeps_write _ _ _) (by simpa only [Fr] using hM2)


/-- Node 15, `bb185`: `if (k1 != s->k0)` (`bzlib.c:568`). -/
theorem r15 {k1 : UInt8} (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (h38 : st 38 = PoisonOr.value k1.toBitVec)
    (k16 : k1 ≠ r.k0 → Ends env 16 st s Q) (k17 : k1 = r.k0 → Ends env 17 st s Q) :
    Ends env 15 st s Q := by
  un_step 15 [h38, hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  by_cases h : k1 = r.k0
  · un_br [zext_eq, eq_true h, Nat.reducePow, Nat.cast_ofNat]
    exact k17 h
  · un_br [zext_eq, eq_false h, Nat.reducePow, Nat.cast_ofNat]
    exact k16 h

/-- Node 16, `bb190`: `{ s->k0 = k1; continue; }` (`bzlib.c:568`). -/
theorem r16 {k1 : UInt8} (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (h38 : st 38 = PoisonOr.value k1.toBitVec)
    (k : ∀ s', M c rb s0 s' (Fr c f0 { r with k0 := k1 } lo hi) → Ends env 1 st s' Q) :
    Ends env 16 st s Q := by
  have hM2 := hM.wr_k0 hc (BitVec.zeroExtend 32 k1.toBitVec)
  un_step 16 [h38, hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ (by simpa only [Fr, zext_byte] using hM2)

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

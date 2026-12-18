import unRLE_obuf_to_output_FAST.RandC
import unRLE_obuf_to_output_FAST.RandD

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop's steps of the walk

A step of the walk is `BZ_GET_FAST`, `BZ_RAND_UPD_MASK`, `^= BZ_RAND_MASK` and `nblock_used++`
(`bzlib.c:565-566` and the like); it is the Oracle's `Walk.next tt true`. `w11`, `w18` and `w25`
are the steps of the run's first three bytes (nodes 11 to 14, 18 to 21, 25 to 28), `w32` the step
of the fourth byte with `state_out_len = k1 + 4` (nodes 32 to 35), and `w36` the step that reads
`s->k0` (nodes 36 to 39). Each states the step as `r.walk.next c.tt true = (k1, w)`.

`WI` is what a step keeps: `tPos` inside `tt` (`Ctx.Good.links`), `rNToGo` below `2 ^ 31` (every
entry of `BZ2_rNums` is below 1000, `rNums_ok`) and `rTPos < 512`.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxRecDepth 100000 in
theorem rNums_all : ∀ x ∈ Rand.rNums.toList, 0 < x ∧ x < 1000 := by decide

set_option maxRecDepth 100000 in
theorem rNums_size : Rand.rNums.size = 512 := by decide

/-- Every entry of `BZ2_rNums` (`randtable.c:26-79`) is in `1..999`. -/
theorem rNums_ok (j : Nat) (hj : j < 512) : 0 < Rand.rNums[j]! ∧ Rand.rNums[j]! < 1000 := by
  have h : j < Rand.rNums.size := by rw [rNums_size]; exact hj
  rw [getElem!_pos Rand.rNums j h]
  exact rNums_all _ (Array.getElem_mem_toList h)

/-- What a step of the walk keeps. -/
structure WI (c : Ctx) (w : Walk) : Prop where
  tp : w.tPos < c.tt.size
  rn : w.rand.rNToGo < 2 ^ 31
  rp : w.rand.rTPos < 512

theorem next_used_t (tt : Array UInt32) (w : Walk) {k : UInt8} {w' : Walk}
    (e : w.next tt true = (k, w')) : w'.used = w.used + 1 := by
  have : (w.next tt true).2.used = w.used + 1 := rfl
  rw [e] at this; exact this

theorem next_wi {c : Ctx} (G : c.Good) {w : Walk} (h : WI c w) {k : UInt8} {w' : Walk}
    (e : w.next c.tt true = (k, w')) : WI c w' := by
  have hr := rNums_ok w.rand.rTPos h.rp
  have hl := G.links w.tPos h.tp
  have := h.rn; have := h.rp
  have e2 : w' = (w.next c.tt true).2 := by rw [e]
  subst e2
  refine ⟨hl, ?_, ?_⟩
  · by_cases h0 : w.rand.rNToGo = 0
    · simp only [Walk.next, Rand.next, h0, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [Walk.next, Rand.next, beq_iff_eq, h0, ↓reduceIte, Bool.false_eq_true]; omega
  · by_cases h0 : w.rand.rNToGo = 0
    · simp only [Walk.next, Rand.next, h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      split <;> omega
    · simp only [Walk.next, Rand.next, beq_iff_eq, h0, ↓reduceIte, Bool.false_eq_true]; omega

theorem Regs.write_walk (r : Regs) (n : Nat) : (r.write n).walk = r.walk := rfl
theorem Regs.write_k0 (r : Regs) (n : Nat) : (r.write n).k0 = r.k0 := rfl
theorem Regs.write_avail (r : Regs) (n : Nat) : (r.write n).avail = r.avail - n := rfl
theorem Regs.write_len (r : Regs) (n : Nat) : (r.write n).len = r.len - n := rfl

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {f0 : Fl} {r : Regs} {lo hi : BitVec 32}

/-- Nodes 11 to 14: the first byte's step of the walk (`bzlib.c:565-566`) and the test
`nblock_used == save_nblock+1` (`bzlib.c:567`). -/
theorem w11 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb + 1)
    (k1' : ∀ k1 w st' s', RK c st' → st' 38 = PoisonOr.value k1.toBitVec →
      M c rb s0 s' (Fr c f0 { r with walk := w } lo hi) → r.walk.next c.tt true = (k1, w) →
      w.used = c.nb + 1 → Ends env 1 st' s' Q)
    (k15 : ∀ k1 w st' s', RK c st' → st' 38 = PoisonOr.value k1.toBitVec →
      M c rb s0 s' (Fr c f0 { r with walk := w } lo hi) → r.walk.next c.tt true = (k1, w) →
      w.used ≠ c.nb + 1 → Ends env 15 st' s' Q) :
    Ends env 11 st s Q := by
  have hn := hW.rn; have hp := hW.rp; have hr := rNums_ok r.walk.rand.rTPos hW.rp
  refine r11 hc G hM hK hW.tp hn (fun h0 st1 s1 h37 hk1 hM1 => ?_)
    (fun h0 st1 s1 h37 hk1 hM1 => ?_)
  · have hK1 := hK.keep hk1 (by decide)
    have fin : ∀ p s2, p = (if r.walk.rand.rTPos + 1 = 512 then 0 else r.walk.rand.rTPos + 1) →
        M c rb s0 s2 (Fr c f0 { r with walk := ⟨(c.tt[r.walk.tPos]! >>> 8).toNat,
          r.walk.used, ⟨Rand.rNums[r.walk.rand.rTPos]!, p⟩⟩ } lo hi) →
        Ends env 14 st1 s2 Q := by
      intro p s2 hp' hM2
      refine r14 hc G hM2 hK1 h37 hr.1
        (show Rand.rNums[r.walk.rand.rTPos]! < 2 ^ 31 by omega) hu
        (fun h st' s' h38 hk hM' => k1' _ _ st' s' (hK1.keep hk (by decide)) h38 hM' ?_ h)
        (fun h st' s' h38 hk hM' => k15 _ _ st' s' (hK1.keep hk (by decide)) h38 hM' ?_ h)
      · simp [Walk.next, Rand.next, h0, hp']
      · simp [Walk.next, Rand.next, h0, hp']
    refine r12 hc hM1 hK1 hp (fun h2 s2 hM2 => r13 hc hM2 hK1 (fun s3 hM3 => fin 0 s3 ?_ hM3))
      (fun h2 s2 hM2 => fin _ s2 ?_ hM2)
    · have h2' : r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
    · have h2' : ¬ r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
  · have hK1 := hK.keep hk1 (by decide)
    refine r14 hc G hM1 hK1 h37 (show 0 < r.walk.rand.rNToGo by omega) hn hu
      (fun h st' s' h38 hk hM' => k1' _ _ st' s' (hK1.keep hk (by decide)) h38 hM' ?_ h)
      (fun h st' s' h38 hk hM' => k15 _ _ st' s' (hK1.keep hk (by decide)) h38 hM' ?_ h)
    · simp [Walk.next, Rand.next, h0]
    · simp [Walk.next, Rand.next, h0]

/-- Nodes 18 to 21: the second byte's step of the walk (`bzlib.c:571-572`) and the test
`nblock_used == save_nblock+1` (`bzlib.c:573`). -/
theorem w18 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb + 1)
    (k1' : ∀ k1 w st' s', RK c st' → st' 40 = PoisonOr.value k1.toBitVec →
      M c rb s0 s' (Fr c f0 { r with walk := w } lo hi) → r.walk.next c.tt true = (k1, w) →
      w.used = c.nb + 1 → Ends env 1 st' s' Q)
    (k22 : ∀ k1 w st' s', RK c st' → st' 40 = PoisonOr.value k1.toBitVec →
      M c rb s0 s' (Fr c f0 { r with walk := w } lo hi) → r.walk.next c.tt true = (k1, w) →
      w.used ≠ c.nb + 1 → Ends env 22 st' s' Q) :
    Ends env 18 st s Q := by
  have hn := hW.rn; have hp := hW.rp; have hr := rNums_ok r.walk.rand.rTPos hW.rp
  refine r18 hc G hM hK hW.tp hn (fun h0 st1 s1 h39 hk1 hM1 => ?_)
    (fun h0 st1 s1 h39 hk1 hM1 => ?_)
  · have hK1 := hK.keep hk1 (by decide)
    have fin : ∀ p s2, p = (if r.walk.rand.rTPos + 1 = 512 then 0 else r.walk.rand.rTPos + 1) →
        M c rb s0 s2 (Fr c f0 { r with walk := ⟨(c.tt[r.walk.tPos]! >>> 8).toNat,
          r.walk.used, ⟨Rand.rNums[r.walk.rand.rTPos]!, p⟩⟩ } lo hi) →
        Ends env 21 st1 s2 Q := by
      intro p s2 hp' hM2
      refine r21 hc G hM2 hK1 h39 hr.1
        (show Rand.rNums[r.walk.rand.rTPos]! < 2 ^ 31 by omega) hu
        (fun h st' s' h40 hk hM' => k1' _ _ st' s' (hK1.keep hk (by decide)) h40 hM' ?_ h)
        (fun h st' s' h40 hk hM' => k22 _ _ st' s' (hK1.keep hk (by decide)) h40 hM' ?_ h)
      · simp [Walk.next, Rand.next, h0, hp']
      · simp [Walk.next, Rand.next, h0, hp']
    refine r19 hc hM1 hK1 hp (fun h2 s2 hM2 => r20 hc hM2 hK1 (fun s3 hM3 => fin 0 s3 ?_ hM3))
      (fun h2 s2 hM2 => fin _ s2 ?_ hM2)
    · have h2' : r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
    · have h2' : ¬ r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
  · have hK1 := hK.keep hk1 (by decide)
    refine r21 hc G hM1 hK1 h39 (show 0 < r.walk.rand.rNToGo by omega) hn hu
      (fun h st' s' h40 hk hM' => k1' _ _ st' s' (hK1.keep hk (by decide)) h40 hM' ?_ h)
      (fun h st' s' h40 hk hM' => k22 _ _ st' s' (hK1.keep hk (by decide)) h40 hM' ?_ h)
    · simp [Walk.next, Rand.next, h0]
    · simp [Walk.next, Rand.next, h0]

/-- Nodes 25 to 28: the third byte's step of the walk (`bzlib.c:577-578`) and the test
`nblock_used == save_nblock+1` (`bzlib.c:579`). -/
theorem w25 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb + 1)
    (k1' : ∀ k1 w st' s', RK c st' → st' 42 = PoisonOr.value k1.toBitVec →
      M c rb s0 s' (Fr c f0 { r with walk := w } lo hi) → r.walk.next c.tt true = (k1, w) →
      w.used = c.nb + 1 → Ends env 1 st' s' Q)
    (k29 : ∀ k1 w st' s', RK c st' → st' 42 = PoisonOr.value k1.toBitVec →
      M c rb s0 s' (Fr c f0 { r with walk := w } lo hi) → r.walk.next c.tt true = (k1, w) →
      w.used ≠ c.nb + 1 → Ends env 29 st' s' Q) :
    Ends env 25 st s Q := by
  have hn := hW.rn; have hp := hW.rp; have hr := rNums_ok r.walk.rand.rTPos hW.rp
  refine r25 hc G hM hK hW.tp hn (fun h0 st1 s1 h41 hk1 hM1 => ?_)
    (fun h0 st1 s1 h41 hk1 hM1 => ?_)
  · have hK1 := hK.keep hk1 (by decide)
    have fin : ∀ p s2, p = (if r.walk.rand.rTPos + 1 = 512 then 0 else r.walk.rand.rTPos + 1) →
        M c rb s0 s2 (Fr c f0 { r with walk := ⟨(c.tt[r.walk.tPos]! >>> 8).toNat,
          r.walk.used, ⟨Rand.rNums[r.walk.rand.rTPos]!, p⟩⟩ } lo hi) →
        Ends env 28 st1 s2 Q := by
      intro p s2 hp' hM2
      refine r28 hc G hM2 hK1 h41 hr.1
        (show Rand.rNums[r.walk.rand.rTPos]! < 2 ^ 31 by omega) hu
        (fun h st' s' h42 hk hM' => k1' _ _ st' s' (hK1.keep hk (by decide)) h42 hM' ?_ h)
        (fun h st' s' h42 hk hM' => k29 _ _ st' s' (hK1.keep hk (by decide)) h42 hM' ?_ h)
      · simp [Walk.next, Rand.next, h0, hp']
      · simp [Walk.next, Rand.next, h0, hp']
    refine r26 hc hM1 hK1 hp (fun h2 s2 hM2 => r27 hc hM2 hK1 (fun s3 hM3 => fin 0 s3 ?_ hM3))
      (fun h2 s2 hM2 => fin _ s2 ?_ hM2)
    · have h2' : r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
    · have h2' : ¬ r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
  · have hK1 := hK.keep hk1 (by decide)
    refine r28 hc G hM1 hK1 h41 (show 0 < r.walk.rand.rNToGo by omega) hn hu
      (fun h st' s' h42 hk hM' => k1' _ _ st' s' (hK1.keep hk (by decide)) h42 hM' ?_ h)
      (fun h st' s' h42 hk hM' => k29 _ _ st' s' (hK1.keep hk (by decide)) h42 hM' ?_ h)
    · simp [Walk.next, Rand.next, h0]
    · simp [Walk.next, Rand.next, h0]

/-- Nodes 32 to 35: the fourth byte's step of the walk (`bzlib.c:582-583`),
`state_out_len = ((Int32)k1) + 4` (`bzlib.c:584`) and the bound check of `BZ_GET_FAST(s->k0)`
(`bzlib.c:585`). -/
theorem w32 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb + 1)
    (k : ∀ k1 w st' s', RK c st' →
      M c rb s0 s' (Fr c f0 { r with len := k1.toNat + 4, walk := w } lo hi) →
      r.walk.next c.tt true = (k1, w) → Ends env 36 st' s' Q) :
    Ends env 32 st s Q := by
  have hn := hW.rn; have hp := hW.rp; have hr := rNums_ok r.walk.rand.rTPos hW.rp
  have ht := G.links r.walk.tPos hW.tp
  refine r32 hc G hM hK hW.tp hn (fun h0 st1 s1 h43 hk1 hM1 => ?_)
    (fun h0 st1 s1 h43 hk1 hM1 => ?_)
  · have hK1 := hK.keep hk1 (by decide)
    have fin : ∀ p s2, p = (if r.walk.rand.rTPos + 1 = 512 then 0 else r.walk.rand.rTPos + 1) →
        M c rb s0 s2 (Fr c f0 { r with walk := ⟨(c.tt[r.walk.tPos]! >>> 8).toNat,
          r.walk.used, ⟨Rand.rNums[r.walk.rand.rTPos]!, p⟩⟩ } lo hi) →
        Ends env 35 st1 s2 Q := by
      intro p s2 hp' hM2
      refine r35 hc G hM2 hK1 h43 hr.1
        (show Rand.rNums[r.walk.rand.rTPos]! < 2 ^ 31 by omega) hu ht
        (fun st' s' hk hM' => k _ _ st' s' (hK1.keep hk (by decide)) hM' ?_)
      simp [Walk.next, Rand.next, h0, hp']
    refine r33 hc hM1 hK1 hp (fun h2 s2 hM2 => r34 hc hM2 hK1 (fun s3 hM3 => fin 0 s3 ?_ hM3))
      (fun h2 s2 hM2 => fin _ s2 ?_ hM2)
    · have h2' : r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
    · have h2' : ¬ r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
  · have hK1 := hK.keep hk1 (by decide)
    refine r35 hc G hM1 hK1 h43 (show 0 < r.walk.rand.rNToGo by omega) hn hu ht
      (fun st' s' hk hM' => k _ _ st' s' (hK1.keep hk (by decide)) hM' ?_)
    simp [Walk.next, Rand.next, h0]

/-- Nodes 36 to 39: `BZ_GET_FAST(s->k0); BZ_RAND_UPD_MASK; s->k0 ^= BZ_RAND_MASK;
s->nblock_used++;` (`bzlib.c:585-586`), then the top of the loop. -/
theorem w36 (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb + 1)
    (k : ∀ k0 w s', M c rb s0 s' (Fr c f0 { r with k0 := k0, walk := w } lo hi) →
      r.walk.next c.tt true = (k0, w) → Ends env 1 st s' Q) :
    Ends env 36 st s Q := by
  have hn := hW.rn; have hp := hW.rp; have hr := rNums_ok r.walk.rand.rTPos hW.rp
  refine r36 hc G hM hK hW.tp hn (fun h0 s1 hM1 => ?_) (fun h0 s1 hM1 => ?_)
  · have fin : ∀ p s2, p = (if r.walk.rand.rTPos + 1 = 512 then 0 else r.walk.rand.rTPos + 1) →
        M c rb s0 s2 (Fr c f0 { r with
          k0 := (c.tt[r.walk.tPos]! &&& 0xff).toUInt8,
          walk := ⟨(c.tt[r.walk.tPos]! >>> 8).toNat, r.walk.used,
            ⟨Rand.rNums[r.walk.rand.rTPos]!, p⟩⟩ } lo hi) →
        Ends env 39 st s2 Q := by
      intro p s2 hp' hM2
      refine r39 hc G hM2 hK hr.1 (show Rand.rNums[r.walk.rand.rTPos]! < 2 ^ 31 by omega) hu
        (fun s' hM' => k _ _ s' hM' ?_)
      simp [Walk.next, Rand.next, h0, hp']
    refine r37 hc hM1 hK hp (fun h2 s2 hM2 => r38 hc hM2 hK (fun s3 hM3 => fin 0 s3 ?_ hM3))
      (fun h2 s2 hM2 => fin _ s2 ?_ hM2)
    · have h2' : r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
    · have h2' : ¬ r.walk.rand.rTPos + 1 = 512 := h2
      simp [h2']
  · refine r39 hc G hM1 hK (show 0 < r.walk.rand.rNToGo by omega) hn hu
      (fun s' hM' => k _ _ s' hM' ?_)
    simp [Walk.next, Rand.next, h0]

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

import fn.generateMTFValues.Init
import fn.generateMTFValues.OracleLoop

/-!
# The two zero-run loops of `generateMTFValues`

`compress.c:175-186` (blocks `bb74` to `bb96`, inside the main loop) and `compress.c:213-224`
(blocks `bb139` to `bb161`, after it) write a pending run of `zPend` repeats as RUNA/RUNB
digits: `mtfv[wr] = z & 1; wr++; mtfFreq[z & 1]++`, then `z = (z - 2) / 2` until `z < 2`.
Each lemma runs the loop from `z = v` to its exit, by strong induction on `v`: every iteration
writes one symbol, and from `v ≥ 2` the next value `(v - 2) / 2` is smaller, so the loop writes
at most `v + 1` symbols. Given room for them (`wr + v + 1 ≤ lim ≤ nblock`), every write is
within `arr1` and every count stays below `2 ^ 31`.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
open Bzip2.Spec.MtfRle2 (runDigits)

set_option hygiene false in
local notation "sP" => Ptr.mem c.sb (c.so : Int)
set_option hygiene false in
local notation "pP" => Ptr.mem c.pb (c.po : Int)
set_option hygiene false in
local notation "bP" => Ptr.mem c.bb (c.bo : Int)
set_option hygiene false in
local notation "yP" => Ptr.mem (yb c) 0
set_option hygiene false in
local notation "eob" => Bits.ofBitVec (BitVec.ofNat 32 (N c + 1))

section
variable (E : Env) {c : Ctx}

/-- The memory effect of writing the run digit `d` (`0` or `1`) at `mtfv[wr]` and counting it
(`compress.c:178-182`): `bb77` for `d = 1`, `bb85` for `d = 0`. -/
theorem digit_mem (h : Hyps E c) (P B : Array Byte) (out : List Nat) (hP : PR c P out)
    (hq : c.po + 2 * (out.length + 1) ≤ P.size)
    (hB : FR c B (N c + 2) out) (d : Nat) (hd : d < 2) :
    PR c (writeBytes P (c.po + 2 * out.length) (encode 16 (BitVec.ofNat 16 d)))
        (out ++ [d]) ∧
      FR c (writeBytes B (c.so + 672 + 4 * d) (encode 32 (BitVec.ofNat 32 (out.count d + 1))))
        (N c + 2) (out ++ [d]) := by
  refine ⟨PR_write hP d hq, FR_inc h hB (by have := N_le c; omega)
    d (by omega)⟩

theorem count_le (out : List Nat) (x : Nat) : out.count x ≤ out.length := List.count_le_length

theorem flush_loop (h : Hyps E c) (Y : Array Byte) (x2 : Bits 32) (i62 : Bits 8) (lim : Nat)
    (hlim : lim ≤ c.n) :
    ∀ v out P B, out.length + v + 1 ≤ lim → PR c P out → FR c B (N c + 2) out →
      ∃ k out' P' B', out' = out ++ runDigits (v + 1) ∧ k ≤ 4 * (v + 1) ∧ out'.length ≤ lim ∧
        PR c P' out' ∧ FR c B' (N c + 2) out' ∧
        ∀ fuel,
          (Step.run (step E) (fuel + k) (.bb74 (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 v)
            sP yP pP bP pP eob x2 i62)).run (memA c Y P B) =
          (Step.run (step E) fuel (.bb100 (BitVec.ofNat 32 out'.length) (BitVec.ofNat 32 0)
            sP yP pP bP pP eob x2 i62)).run (memA c Y P' B') := by
  have hN := N_le c
  have hs := h.ssize
  have hal := h.salign
  have hpal := h.palign
  have hn := h.nlt
  have hps := h.psize2
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro out P B hv hP hB
  have hPs := hP.1
  have hBs := hB.1
  -- the store of the digit and the count, shared by both parities
  have gw := gep1 (memA_p h Y P B) h.plive c.po
    (((BitVec.ofNat 32 out.length).signExtend 64).toInt * 2) (c.po + 2 * out.length)
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have g672 := fun (P' : Array Byte) => gep1 (memA_s h Y P' B) h.slive c.so 672 (c.so + 672)
    (by push_cast; ring) (by dsimp only; omega) (by dsimp only; omega)
  have hcnt := fun x => count_le out x
  obtain ⟨hP1, hB1⟩ := digit_mem E h P B out hP (by omega) hB 1 (by omega)
  obtain ⟨hP0, hB0⟩ := digit_mem E h P B out hP (by omega) hB 0 (by omega)
  have hlen : (out ++ [v % 2]).length = out.length + 1 := by simp
  by_cases hodd : v % 2 = 1
  · -- `bb77`: RUNB
    have st := store_p h Y P B (BitVec.ofNat 16 1) (c.po + 2 * out.length) 2 (by simp; omega)
      (by omega)
    have g4 := gep1 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 1))) B) h.slive (c.so + 672) 4 (c.so + 672 + 4 * 1)
      (by push_cast; ring) (by dsimp only; omega) (by dsimp only; omega)
    have ld := load32 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 1))) B) h.slive (c.so + 672 + 4 * 1) 4 (by dsimp only; omega)
      (by omega) (out.count 1) (FR_count hB 1 (by omega))
    have sf := store_s h Y (writeBytes P (c.po + 2 * out.length) (encode 16 (BitVec.ofNat 16 1)))
      B hBs (BitVec.ofNat 32 (out.count 1 + 1)) (c.so + 672 + 4 * 1) 4 (by omega) (by omega)
    have e1 : (1 : BitVec 16) = BitVec.ofNat 16 1 := rfl
    by_cases hlt : v < 2
    · refine ⟨3, out ++ [1], _, _, by rw [digits_succ v, ite_eq_left hlt, hodd]; simp, by omega,
      by simp; omega, hP1, hB1, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb74, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb77, bits_simp, Bits.run_index, run_bind, run_pure, gw, e1, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g4, ld,
        run_add_nsw (nov_one (out.count 1) (by have := hcnt 1; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb93, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_true, ↓reduceIte, zero32,
        List.length_append, List.length_singleton]
    · obtain ⟨k, out', P', B', he', hk', hl', hP', hB', hk⟩ :=
        ih ((v - 2) / 2) (by omega) (out ++ [1]) _ _
        (by simp; omega) hP1 hB1
      refine ⟨k + 4, out', P', B', by rw [he', digits_succ v, ite_eq_right hlt, hodd]; simp,
        by omega, hl', hP', hB', fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb74, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb77, bits_simp, Bits.run_index, run_bind, run_pure, gw, e1, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g4, ld,
        run_add_nsw (nov_one (out.count 1) (by have := hcnt 1; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb93, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb96, bits_simp, run_bind, run_pure, two32,
        run_sub_nsw (a := BitVec.ofNat 32 v) (b := BitVec.ofNat 32 2)
          (by rw [ssubOverflow_two v (by omega) (by omega)]; simp),
        sub_two v (by omega) (by omega),
        run_sdiv (a := BitVec.ofNat 32 (v - 2)) two_ne_zero32 (not_intMin _ (by omega)),
        sdiv_two (v - 2) (by omega)]
      have := hk fuel
      simp only [List.length_append, List.length_singleton] at this
      exact this
  · -- `bb85`: RUNA
    have st := store_p h Y P B (BitVec.ofNat 16 0) (c.po + 2 * out.length) 2 (by simp; omega)
      (by omega)
    have g0 := gep0 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 0))) B) h.slive (c.so + 672) (by dsimp only; omega)
    have ld := load32 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 0))) B) h.slive (c.so + 672) 8 (by dsimp only; omega)
      (by omega) (out.count 0) (by simpa using FR_count hB 0 (by omega))
    have sf := store_s h Y (writeBytes P (c.po + 2 * out.length) (encode 16 (BitVec.ofNat 16 0)))
      B hBs (BitVec.ofNat 32 (out.count 0 + 1)) (c.so + 672) 8 (by omega) (by omega)
    have e0 : (0 : BitVec 16) = BitVec.ofNat 16 0 := rfl
    have hB0' : FR c (writeBytes B (c.so + 672) (encode 32 (BitVec.ofNat 32 (out.count 0 + 1))))
        (N c + 2) (out ++ [0]) := by simpa using hB0
    by_cases hlt : v < 2
    · refine ⟨3, out ++ [0], _, _,
        by rw [digits_succ v, ite_eq_left hlt, show v % 2 = 0 by omega]; simp,
      by omega, by simp; omega, hP0, hB0', fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb74, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb85, bits_simp, Bits.run_index, run_bind, run_pure, gw, e0, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g0, ld,
        run_add_nsw (nov_one (out.count 0) (by have := hcnt 0; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb93, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_true, ↓reduceIte, zero32,
        List.length_append, List.length_singleton]
    · obtain ⟨k, out', P', B', he', hk', hl', hP', hB', hk⟩ :=
        ih ((v - 2) / 2) (by omega) (out ++ [0]) _ _
        (by simp; omega) hP0 hB0'
      refine ⟨k + 4, out', P', B', by
          rw [he', digits_succ v, ite_eq_right hlt, show v % 2 = 0 by omega]; simp,
        by omega, hl', hP', hB', fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb74, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb85, bits_simp, Bits.run_index, run_bind, run_pure, gw, e0, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g0, ld,
        run_add_nsw (nov_one (out.count 0) (by have := hcnt 0; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb93, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb96, bits_simp, run_bind, run_pure, two32,
        run_sub_nsw (a := BitVec.ofNat 32 v) (b := BitVec.ofNat 32 2)
          (by rw [ssubOverflow_two v (by omega) (by omega)]; simp),
        sub_two v (by omega) (by omega),
        run_sdiv (a := BitVec.ofNat 32 (v - 2)) two_ne_zero32 (not_intMin _ (by omega)),
        sdiv_two (v - 2) (by omega)]
      have := hk fuel
      simp only [List.length_append, List.length_singleton] at this
      exact this


theorem flush_loop2 (h : Hyps E c) (Y : Array Byte) (lim : Nat)
    (hlim : lim ≤ c.n) :
    ∀ v out P B, out.length + v + 1 ≤ lim → PR c P out → FR c B (N c + 2) out →
      ∃ k out' P' B', out' = out ++ runDigits (v + 1) ∧ k ≤ 4 * (v + 1) ∧ out'.length ≤ lim ∧
        PR c P' out' ∧ FR c B' (N c + 2) out' ∧
        ∀ fuel,
          (Step.run (step E) (fuel + k) (.bb139 (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 v)
            sP pP eob)).run (memA c Y P B) =
          (Step.run (step E) fuel (.bb165 (BitVec.ofNat 32 out'.length) sP pP eob)).run
            (memA c Y P' B') := by
  have hN := N_le c
  have hs := h.ssize
  have hal := h.salign
  have hpal := h.palign
  have hn := h.nlt
  have hps := h.psize2
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro out P B hv hP hB
  have hPs := hP.1
  have hBs := hB.1
  -- the store of the digit and the count, shared by both parities
  have gw := gep1 (memA_p h Y P B) h.plive c.po
    (((BitVec.ofNat 32 out.length).signExtend 64).toInt * 2) (c.po + 2 * out.length)
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have g672 := fun (P' : Array Byte) => gep1 (memA_s h Y P' B) h.slive c.so 672 (c.so + 672)
    (by push_cast; ring) (by dsimp only; omega) (by dsimp only; omega)
  have hcnt := fun x => count_le out x
  obtain ⟨hP1, hB1⟩ := digit_mem E h P B out hP (by omega) hB 1 (by omega)
  obtain ⟨hP0, hB0⟩ := digit_mem E h P B out hP (by omega) hB 0 (by omega)
  have hlen : (out ++ [v % 2]).length = out.length + 1 := by simp
  by_cases hodd : v % 2 = 1
  · -- `bb142`: RUNB
    have st := store_p h Y P B (BitVec.ofNat 16 1) (c.po + 2 * out.length) 2 (by simp; omega)
      (by omega)
    have g4 := gep1 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 1))) B) h.slive (c.so + 672) 4 (c.so + 672 + 4 * 1)
      (by push_cast; ring) (by dsimp only; omega) (by dsimp only; omega)
    have ld := load32 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 1))) B) h.slive (c.so + 672 + 4 * 1) 4 (by dsimp only; omega)
      (by omega) (out.count 1) (FR_count hB 1 (by omega))
    have sf := store_s h Y (writeBytes P (c.po + 2 * out.length) (encode 16 (BitVec.ofNat 16 1)))
      B hBs (BitVec.ofNat 32 (out.count 1 + 1)) (c.so + 672 + 4 * 1) 4 (by omega) (by omega)
    have e1 : (1 : BitVec 16) = BitVec.ofNat 16 1 := rfl
    by_cases hlt : v < 2
    · refine ⟨3, out ++ [1], _, _, by rw [digits_succ v, ite_eq_left hlt, hodd]; simp, by omega,
      by simp; omega, hP1, hB1, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb139, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb142, bits_simp, Bits.run_index, run_bind, run_pure, gw, e1, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g4, ld,
        run_add_nsw (nov_one (out.count 1) (by have := hcnt 1; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb158, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_true, ↓reduceIte,
        List.length_append, List.length_singleton]
    · obtain ⟨k, out', P', B', he', hk', hl', hP', hB', hk⟩ :=
        ih ((v - 2) / 2) (by omega) (out ++ [1]) _ _
        (by simp; omega) hP1 hB1
      refine ⟨k + 4, out', P', B', by rw [he', digits_succ v, ite_eq_right hlt, hodd]; simp,
        by omega, hl', hP', hB', fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb139, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb142, bits_simp, Bits.run_index, run_bind, run_pure, gw, e1, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g4, ld,
        run_add_nsw (nov_one (out.count 1) (by have := hcnt 1; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb158, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb161, bits_simp, run_bind, run_pure, two32,
        run_sub_nsw (a := BitVec.ofNat 32 v) (b := BitVec.ofNat 32 2)
          (by rw [ssubOverflow_two v (by omega) (by omega)]; simp),
        sub_two v (by omega) (by omega),
        run_sdiv (a := BitVec.ofNat 32 (v - 2)) two_ne_zero32 (not_intMin _ (by omega)),
        sdiv_two (v - 2) (by omega)]
      have := hk fuel
      simp only [List.length_append, List.length_singleton] at this
      exact this
  · -- `bb150`: RUNA
    have st := store_p h Y P B (BitVec.ofNat 16 0) (c.po + 2 * out.length) 2 (by simp; omega)
      (by omega)
    have g0 := gep0 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 0))) B) h.slive (c.so + 672) (by dsimp only; omega)
    have ld := load32 (memA_s h Y (writeBytes P (c.po + 2 * out.length)
      (encode 16 (BitVec.ofNat 16 0))) B) h.slive (c.so + 672) 8 (by dsimp only; omega)
      (by omega) (out.count 0) (by simpa using FR_count hB 0 (by omega))
    have sf := store_s h Y (writeBytes P (c.po + 2 * out.length) (encode 16 (BitVec.ofNat 16 0)))
      B hBs (BitVec.ofNat 32 (out.count 0 + 1)) (c.so + 672) 8 (by omega) (by omega)
    have e0 : (0 : BitVec 16) = BitVec.ofNat 16 0 := rfl
    have hB0' : FR c (writeBytes B (c.so + 672) (encode 32 (BitVec.ofNat 32 (out.count 0 + 1))))
        (N c + 2) (out ++ [0]) := by simpa using hB0
    by_cases hlt : v < 2
    · refine ⟨3, out ++ [0], _, _,
        by rw [digits_succ v, ite_eq_left hlt, show v % 2 = 0 by omega]; simp,
      by omega, by simp; omega, hP0, hB0', fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb139, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb150, bits_simp, Bits.run_index, run_bind, run_pure, gw, e0, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g0, ld,
        run_add_nsw (nov_one (out.count 0) (by have := hcnt 0; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb158, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_true, ↓reduceIte,
        List.length_append, List.length_singleton]
    · obtain ⟨k, out', P', B', he', hk', hl', hP', hB', hk⟩ :=
        ih ((v - 2) / 2) (by omega) (out ++ [0]) _ _
        (by simp; omega) hP0 hB0'
      refine ⟨k + 4, out', P', B', by
          rw [he', digits_succ v, ite_eq_right hlt, show v % 2 = 0 by omega]; simp,
        by omega, hl', hP', hB', fun fuel => ?_⟩
      rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega, run_step_succ]
      simp only [step, bb139, bits_simp, Bits.run_branch, run_bind, run_pure, and1_ne v (by omega),
        hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb150, bits_simp, Bits.run_index, run_bind, run_pure, gw, e0, st,
        run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, g0, ld,
        run_add_nsw (nov_one (out.count 0) (by have := hcnt 0; omega)), sf]
      rw [run_step_succ]
      simp only [step, bb158, bits_simp, Bits.run_branch, run_bind, run_pure, two32,
        slt_ofNat32 v 2 (by omega) (by omega), hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb161, bits_simp, run_bind, run_pure, two32,
        run_sub_nsw (a := BitVec.ofNat 32 v) (b := BitVec.ofNat 32 2)
          (by rw [ssubOverflow_two v (by omega) (by omega)]; simp),
        sub_two v (by omega) (by omega),
        run_sdiv (a := BitVec.ofNat 32 (v - 2)) two_ne_zero32 (not_intMin _ (by omega)),
        sdiv_two (v - 2) (by omega)]
      have := hk fuel
      simp only [List.length_append, List.length_singleton] at this
      exact this

end

end Bzip2.Bridge.Fn.generateMTFValues

import fn.generateMTFValues.Search

/-!
# One iteration of the main loop of `generateMTFValues` (`compress.c:163-209`)

* `head_block`: `bb41` tests `i < nblock`, `bb45`/`bb51` compute `j = ptr[i] - 1`, plus
  `nblock` if negative (`compress.c:166`): `jOf c i`.
* `tail_block`: `bb114`/`bb133`, after the search, `mtfv[wr] = j + 1; wr++; mtfFreq[j + 1]++`
  (`compress.c:204-206`), then `i++`.
* `iter`: the whole iteration, from the loop head to the loop head. `bb55` reads
  `ll_i = unseqToSeq[block[j]]` (`compress.c:167`) and compares it with `yy[0]`
  (`compress.c:170`); equal, `zPend++` (`bb68`); else the pending run is flushed
  (`flush_loop`) and `ll_i` moved to the front (`front_block`, `search_loop`, `tail_block`).

The invariant: `wr + zPend ≤ i` (the `AssertD` of `compress.c:165`, with the pending run counted),
`yy` holds a permutation of `0 .. nInUse - 1`, `mtfv[0 .. wr)` holds the symbols written and the
bytes of `arr1` from `2 * wr` on are as they were (so `ptr[i]` is still there when read), and
`mtfFreq` holds the counts of the symbols written.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge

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

/-- `j = ptr[i] - 1; if (j < 0) j += nblock` (`compress.c:166`). -/
def jOf (c : Ctx) (i : Nat) : Nat := if c.ptrv i = 0 then c.n - 1 else c.ptrv i - 1

section
variable (E : Env) {c : Ctx}

theorem jOf_lt (h : Hyps E c) (i : Nat) (hi : i < c.n) : jOf c i < c.n := by
  have := h.ptrv_le i hi
  unfold jOf; split <;> omega

/-- `bb41`, `bb45` and maybe `bb51`: from the loop head with `i < nblock` to `bb55` with `j`. -/
theorem head_block (h : Hyps E c) (i : Nat) (hi : i < c.n) (x06 x03 : Bits 32) (Y P B : Array Byte)
    (w : List Nat) (K : Nat) (out : List Nat) (hP : PR c P w) (hw : w.length ≤ i)
    (hB : FR c B K out) :
    ∃ k, k ≤ 3 ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb41 x06 x03 (BitVec.ofNat 32 i) sP yP pP bP pP eob)).run
          (memA c Y P B) =
        (Step.run (step E) fuel (.bb55 (BitVec.ofNat 32 (jOf c i)) sP yP pP bP pP eob x06 x03
          (BitVec.ofNat 32 i))).run (memA c Y P B) := by
  have hs := h.ssize
  have hal := h.salign
  have hpal := h.palign
  have hn := h.nlt
  have hps := h.psize
  have hPs := hP.1
  have hBs := hB.1
  have hv := h.ptrv_le i hi
  have g108 := gep1 (memA_s h Y P B) h.slive c.so 108 (c.so + 108) (by push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have l108 := load32 (memA_s h Y P B) h.slive (c.so + 108) 4 (by dsimp only; omega) (by omega)
    c.n (FR_nblock h hB)
  have gi := gep1 (memA_p h Y P B) h.plive c.po
    (((BitVec.ofNat 32 i).signExtend 64).toInt * 4) (c.po + 4 * i)
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have li := load32 (memA_p h Y P B) h.plive (c.po + 4 * i) 4 (by dsimp only; omega) (by omega)
    (c.ptrv i) (by
      intro k hk
      rw [PR_get hP _ (by omega) (by omega)]
      exact h.fptrv i hi k hk)
  by_cases h0 : c.ptrv i = 0
  · refine ⟨3, le_rfl, fun fuel => ?_⟩
    have hj : jOf c i = c.n - 1 := by simp [jOf, h0]
    rw [h0] at li
    rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ]
    simp only [step, bb41, bits_simp, Bits.run_branch, run_bind, run_pure, g108, l108,
      slt_ofNat32 i c.n (by omega) (by omega), show i < c.n from hi, decide_true, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb45, bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_pure, gi,
      li, run_sub (a := BitVec.ofNat 32 0) (b := 1) (nsw := false) (nuw := false) (by simp)
        (by simp), zero32, neg1_slt, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb51, bits_simp, run_bind, run_pure, g108, l108,
      run_add_nsw (a := BitVec.ofNat 32 0 - 1) (b := BitVec.ofNat 32 c.n)
        (by rw [(neg1_add c.n (by omega) (by omega)).1]; simp),
      (neg1_add c.n (by omega) (by omega)).2, hj]
  · refine ⟨2, by omega, fun fuel => ?_⟩
    have hj : jOf c i = c.ptrv i - 1 := by simp [jOf, h0]
    rw [show fuel + 2 = fuel + 1 + 1 by omega, run_step_succ]
    simp only [step, bb41, bits_simp, Bits.run_branch, run_bind, run_pure, g108, l108,
      slt_ofNat32 i c.n (by omega) (by omega), show i < c.n from hi, decide_true, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb45, bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_pure, gi,
      li, run_sub (a := BitVec.ofNat 32 (c.ptrv i)) (b := 1) (nsw := false) (nuw := false)
        (by simp) (by simp), sub_one (c.ptrv i) (by omega) (by omega), zero32,
      slt_ofNat32 (c.ptrv i - 1) 0 (by omega) (by omega), show ¬ c.ptrv i - 1 < 0 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, hj]

/-- `bb114` and `bb133`: `yy[0] = ll`, `mtfv[wr] = kk + 1`, `mtfFreq[kk + 1]++`, `i++`
(`compress.c:204-206`, `compress.c:163`). -/
theorem tail_block (h : Hyps E c) (L : List Nat) (hL : L.length = N c) (kk ll : Nat)
    (hkk : kk < N c) (hk : L[kk]! = ll) (out : List Nat) (i : Nat) (hi : i < c.n)
    (hw : out.length ≤ i) (x25 : Bits 32) (Y P B : Array Byte) (hY : YR Y (N c) (shifted L kk))
    (hP : PR c P out) (hB : FR c B (N c + 2) out) :
    ∃ Y' P' B', YR Y' (N c) (fun q => (ll :: L.eraseIdx kk)[q]!) ∧
      PR c P' (out ++ [kk + 1]) ∧ FR c B' (N c + 2) (out ++ [kk + 1]) ∧ ∀ fuel,
        (Step.run (step E) (fuel + 2) (.bb114 sP yP pP bP pP eob (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 out.length) x25 (BitVec.ofNat 8 ll) (.mem (yb c) (kk : Int)))).run
            (memA c Y P B) =
          (Step.run (step E) fuel (.bb41 (BitVec.ofNat 32 (out ++ [kk + 1]).length) x25
            (BitVec.ofNat 32 (i + 1)) sP yP pP bP pP eob)).run (memA c Y' P' B') := by
  have hN := N_le c
  have hs := h.ssize
  have hal := h.salign
  have hpal := h.palign
  have hn := h.nlt
  have hps := h.psize2
  have hf := h.fits
  have hYs := hY.1
  have hPs := hP.1
  have hBs := hB.1
  have hY1s : (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll))).size = 256 := by
    rw [makeMaps_e.writeBytes_size, hYs]
  have hcnt := List.count_le_length (a := kk + 1) (l := out)
  have hY' := YR_write hY (by omega) 0 ll
  refine ⟨_, writeBytes P (c.po + 2 * out.length)
      (encode 16 ((BitVec.ofNat 32 (kk + 1)).setWidth 16)), _, YR_congr hY' _ (by
      intro q hq
      have := mtf_list L kk (by omega) q (by omega)
      rw [hk] at this
      rw [this]),
    by rw [setWidth16_ofNat32]; exact PR_write hP (kk + 1) (by omega),
    FR_inc h hB (by omega) (kk + 1) (by omega), fun fuel => ?_⟩
  have st0 := storey0 E h Y P B hYs (BitVec.ofNat 8 ll)
  have p1 := ptoi_y E h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll))) P B hY1s kk (by omega)
  have p0 := ptoi_y0 E h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll))) P B hY1s
  have gw := gep1 (memA_p h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll))) P B) h.plive c.po
    (((BitVec.ofNat 32 out.length).signExtend 64).toInt * 2) (c.po + 2 * out.length)
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have sw := store_p h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll))) P B
    ((BitVec.ofNat 32 (kk + 1)).setWidth 16) (c.po + 2 * out.length) 2
    (by simp; omega) (by omega)
  have g672 := gep1 (memA_s h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll)))
    (writeBytes P (c.po + 2 * out.length) (encode 16 ((BitVec.ofNat 32 (kk + 1)).setWidth 16))) B)
    h.slive c.so 672 (c.so + 672) (by push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have gf := gep1 (memA_s h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll)))
    (writeBytes P (c.po + 2 * out.length) (encode 16 ((BitVec.ofNat 32 (kk + 1)).setWidth 16))) B)
    h.slive (c.so + 672)
    (((BitVec.ofNat 32 (kk + 1)).signExtend 64).toInt * 4) (c.so + 672 + 4 * (kk + 1))
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have lf := load32 (memA_s h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll)))
    (writeBytes P (c.po + 2 * out.length) (encode 16 ((BitVec.ofNat 32 (kk + 1)).setWidth 16))) B)
    h.slive (c.so + 672 + 4 * (kk + 1)) 4
    (by dsimp only; omega) (by omega) _ (FR_count hB (kk + 1) (by omega))
  have sf := store_s h (writeBytes Y 0 (encode 8 (BitVec.ofNat 8 ll)))
    (writeBytes P (c.po + 2 * out.length) (encode 16 ((BitVec.ofNat 32 (kk + 1)).setWidth 16)))
    B hBs
    (BitVec.ofNat 32 (out.count (kk + 1) + 1))
    (c.so + 672 + 4 * (kk + 1)) 4 (by omega) (by omega)
  rw [show fuel + 2 = fuel + 1 + 1 by omega, run_step_succ]
  simp only [step, bb114, bits_simp, Bits.run_index, run_bind, run_pure, gepy0 E h, st0,
    p1, p0, sub_addr, ptrdiff c.a kk (by omega), run_add_nsw (nov_one kk (by omega)),
    ofNat_add_one32, gw, sw, run_add_nsw (nov_one out.length (by omega)),
    g672, gf, lf, run_add_nsw (nov_one (out.count (kk + 1)) (by omega)), sf]
  rw [run_step_succ]
  simp only [step, bb133, bits_simp, run_bind, run_pure, run_add_nsw (nov_one i (by omega)),
    ofNat_add_one32, List.length_append, List.length_singleton, Bits.phi, setWidth16_ofNat32]

end

end Bzip2.Bridge.Fn.generateMTFValues

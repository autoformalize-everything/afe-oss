import fn.generateMTFValues.Loop

/-!
# `generateMTFValues` is safe and returns (L1; `compress.c:119-231`)

`generateMTFValues_safe`: for an `EState` and its arrays as `Hyps` describes them (`Mem.lean`),
and a `makeMaps_e` that meets its proved `Spec` (`fn/makeMaps_e/Spec.lean`), the lifted function
returns, with enough fuel: no undefined behaviour and no running out of fuel, on every input the
hypotheses allow.

The run: the entry block (`entry_block`), the two initialisation loops (`freq_loop`, `yy_loop`),
the main loop (`main_loop`), then `final_block`: the pending run flushed (`flush_loop2`,
`compress.c:212-226`), `mtfv[wr] = EOB; mtfFreq[EOB]++; s->nMTF = wr + 1`
(`compress.c:228-230`, `eob_block`).
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge

set_option hygiene false in
local notation "sP" => Ptr.mem c.sb (c.so : Int)
set_option hygiene false in
local notation "pP" => Ptr.mem c.pb (c.po : Int)
set_option hygiene false in
local notation "eob" => Bits.ofBitVec (BitVec.ofNat 32 (N c + 1))

section
variable (E : Env) {c : Ctx}

/-- `bb165`: `mtfv[wr] = EOB; wr++; mtfFreq[EOB]++; s->nMTF = wr` (`compress.c:228-230`), and
the return. -/
theorem eob_block (h : Hyps E c) (out : List Nat) (hw : out.length ≤ c.n) (Y P B : Array Byte)
    (hP : PR c P out.length) (hB : FR c B (N c + 2) out) (fuel : Nat) :
    ∃ m', (Step.run (step E) (fuel + 1) (.bb165 (BitVec.ofNat 32 out.length) sP pP eob)).run
      (memA c Y P B) = .ok ((), m') := by
  have hN := N_le c
  have hs := h.ssize
  have hal := h.salign
  have hpal := h.palign
  have hn := h.nlt
  have hps := h.psize2
  have hPs := hP.1
  have hBs := hB.1
  have hcnt := List.count_le_length (a := N c + 1) (l := out)
  have gw := gep1 (memA_p h Y P B) h.plive c.po
    (((BitVec.ofNat 32 out.length).signExtend 64).toInt * 2) (c.po + 2 * out.length)
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have sw := store_p h Y P B ((BitVec.ofNat 32 (N c + 1)).setWidth 16) (c.po + 2 * out.length) 2
    (by simp; omega) (by omega)
  set P2 := writeBytes P (c.po + 2 * out.length)
    (encode 16 ((BitVec.ofNat 32 (N c + 1)).setWidth 16)) with hP2
  have g672 := gep1 (memA_s h Y P2 B) h.slive c.so 672 (c.so + 672) (by push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have gf := gep1 (memA_s h Y P2 B) h.slive (c.so + 672)
    (((BitVec.ofNat 32 (N c + 1)).signExtend 64).toInt * 4) (c.so + 672 + 4 * (N c + 1))
    (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring) (by dsimp only; omega)
    (by dsimp only; omega)
  have lf := load32 (memA_s h Y P2 B) h.slive (c.so + 672 + 4 * (N c + 1)) 4
    (by dsimp only; omega) (by omega) _ (FR_count hB (N c + 1) (by omega))
  have sf := store_s h Y P2 B hBs (BitVec.ofNat 32 (out.count (N c + 1) + 1))
    (c.so + 672 + 4 * (N c + 1)) 4 (by omega) (by omega)
  set B2 := writeBytes B (c.so + 672 + 4 * (N c + 1))
    (encode 32 (BitVec.ofNat 32 (out.count (N c + 1) + 1))) with hB2
  have hB2s : B2.size = c.oS.bytes.size := by rw [hB2, makeMaps_e.writeBytes_size, hBs]
  have g668 := gep1 (memA_s h Y P2 B2) h.slive c.so 668 (c.so + 668) (by push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have sn := store_s h Y P2 B2 hB2s (BitVec.ofNat 32 (out.length + 1)) (c.so + 668) 4
    (by omega) (by omega)
  rw [run_step_succ]
  simp only [step, bb165, bits_simp, Bits.run_index, run_bind, run_pure, gw, sw,
    run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, gf, lf,
    run_add_nsw (nov_one (out.count (N c + 1)) (by omega)), sf, g668, sn]
  exact ⟨_, rfl⟩

/-- From the exit of the main loop to the return: the pending run, if any, then `bb165`. -/
theorem final_block (h : Hyps E c) (out : List Nat) (z : Nat) (Y P B : Array Byte)
    (hw : out.length + z ≤ c.n) (hP : PR c P out.length) (hB : FR c B (N c + 2) out) :
    ∃ k, ∀ fuel, ∃ m', (Step.run (step E) (fuel + k) (.bb135 sP pP eob
      (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 z))).run (memA c Y P B) = .ok ((), m') := by
  have hn := h.nlt
  by_cases hz : 0 < z
  · obtain ⟨k2, out2, P2, B2, hl2, hP2, hB2, hk2⟩ :=
      flush_loop2 E h Y c.n le_rfl (z - 1) out P B (by omega) hP hB
    refine ⟨k2 + 1 + 2, fun fuel => ?_⟩
    obtain ⟨m', hm'⟩ := eob_block E h out2 hl2 Y P2 B2 hP2 hB2 fuel
    refine ⟨m', ?_⟩
    rw [show fuel + (k2 + 1 + 2) = fuel + 1 + k2 + 1 + 1 by omega, run_step_succ]
    simp only [step, bb135, bits_simp, Bits.run_branch, run_bind, run_pure, zero32,
      slt_ofNat32 0 z (by omega) (by omega), hz, decide_true, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb137, bits_simp, run_bind, run_pure,
      run_add_nsw (a := BitVec.ofNat 32 z) (b := BitVec.ofInt 32 (-1))
        (by rw [saddOverflow_m1 z hz (by omega)]; simp), add_m1 z hz (by omega)]
    rw [hk2, hm']
  · have hz0 : z = 0 := by omega
    subst hz0
    refine ⟨1 + 1, fun fuel => ?_⟩
    obtain ⟨m', hm'⟩ := eob_block E h out (by omega) Y P B hP hB fuel
    refine ⟨m', ?_⟩
    rw [show fuel + (1 + 1) = fuel + 1 + 1 by omega, run_step_succ]
    simp only [step, bb135, bits_simp, Bits.run_branch, run_bind, run_pure, zero32,
      slt_ofNat32 0 0 (by omega) (by omega), lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact hm'

/-- **L1: `generateMTFValues` is safe and returns** (`compress.c:119-231`). For any `Env` whose
`makeMaps_e` meets its proved `Spec`, any memory and objects as `Hyps` describes them, and room
for the function's 272 bytes of stack (`yy[256]`), there is a fuel `k` with which the lifted
function, called on `s = (sb, so)`, returns normally whatever fuel is added: no undefined
behaviour, and it terminates. -/
theorem generateMTFValues_safe (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e"))
    (c : Ctx) (hs : StackRoom E c.m 272) (h : Hyps E c) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem c.sb (c.so : Int))).run c.m = .ok (r, m') := by
  have hN := N_le c
  have hB0 : FR c (Bm c) 0 [] := ⟨Bm_size c, fun p _ _ => rfl, fun x hx => absurd hx (by omega)⟩
  obtain ⟨k1, B1, hB1, hk1⟩ := freq_loop E h (Array.replicate 256 .undef) c.oP.bytes (N c + 2) 0
    (Bm c) (by omega) hB0
  have hY0 : YR (Array.replicate 256 Byte.undef) 0 id :=
    ⟨by simp, fun q hq => absurd hq (by omega)⟩
  obtain ⟨k2, Y2, hY2, hk2⟩ := yy_loop E h c.oP.bytes B1 hB1 (N c) 0 _ (by omega) hY0
  have hY2' : YR Y2 (N c) (fun q => (List.range (N c))[q]!) := YR_congr hY2 _ (by
    intro q hq
    rw [getElem!_pos _ q (by simpa using hq)]
    simp)
  obtain ⟨k3, out', z', Y3, P3, B3, hw3, hP3, hB3, hk3⟩ := main_loop E h c.n 0 [] 0
    (List.range (N c)) Y2 c.oP.bytes B1 (by omega) (by simp) (List.Perm.refl _) hY2'
    ⟨rfl, fun _ _ _ => rfl⟩ hB1
  obtain ⟨k4, hk4⟩ := final_block E h out' z' Y3 P3 B3 hw3 hP3 hB3
  refine ⟨k4 + k3 + k2 + k1 + 1, fun fuel => ?_⟩
  obtain ⟨m', hm'⟩ := hk4 fuel
  refine ⟨(), killStack c.m.size m', ?_⟩
  apply run_frame
  rw [show fuel + (k4 + k3 + k2 + k1 + 1) = fuel + k4 + k3 + k2 + k1 + 1 by omega,
    entry_block E h hmm hs, hk1, hk2]
  simp only [List.length_nil] at hk3
  rw [hk3, hm']

end

end Bzip2.Bridge.Fn.generateMTFValues

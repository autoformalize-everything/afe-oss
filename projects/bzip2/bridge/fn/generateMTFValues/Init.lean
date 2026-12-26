import fn.generateMTFValues.Arith
import Bzip2.Bridge.Proofs.Stack

/-!
# The entry block and the two initialisation loops of `generateMTFValues`

* `entry_block`: `bb` reserves `yy` (`compress.c:122`), loads `s->ptr`, `s->block`, `s->mtfv`
  (`compress.c:150-152`), calls `makeMaps_e` (`compress.c:154`) and computes `EOB = nInUse + 1`
  (`compress.c:155`).
* `freq_loop`: `bb21`/`bb23`, `mtfFreq[i] = 0` for `i <= EOB` (`compress.c:157`).
* `yy_loop`: `bb30`/`bb34`, `yy[i] = i` for `i < nInUse` (`compress.c:161`).
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (makeMaps)

/-! ## Facts about `makeMaps` -/

theorem inUseOf_get (u : Nat → BitVec 8) (i : Nat) (hi : i < 256) :
    (makeMaps_e.inUseOf u)[i]! = (u i != 0) := by
  simp [makeMaps_e.inUseOf, getElem!_pos, hi]

theorem N_le (c : Ctx) : N c ≤ 256 := by
  rw [N, R, (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1, Bzip2.Proofs.Rle.MtfEncode.usedOf,
    List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- A byte in use has a sequence number below `nInUse` (`compress.c:112`; the
`AssertD` of `compress.c:168`). -/
theorem seq_lt (c : Ctx) (x : Nat) (hx : x < 256) (hu : c.u x ≠ 0) :
    ((R c).1[x]!).toNat < N c := by
  have e := (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq (makeMaps_e.inUseOf c.u)).2 (UInt8.ofNat x)
  have hx' : (UInt8.ofNat x).toNat = x := by simp; omega
  rw [hx', inUseOf_get _ _ hx] at e
  have := (e (by simpa using hu)).1
  rw [N, R, (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1]
  exact this

/-! ## The values the blocks carry -/

set_option hygiene false in
/-- `s`, as the `EState*` argument. -/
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

/-- `bb21`/`bb23`: `mtfFreq[x] = 0` for `x` from `x0` to `EOB` (`compress.c:157`). -/
theorem freq_loop (h : Hyps E c) (Y P : Array Byte) :
    ∀ r x B, x + r = N c + 2 → FR c B x [] → ∃ k B', k ≤ 2 * r + 1 ∧ FR c B' (N c + 2) [] ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb21 (BitVec.ofNat 32 x) sP yP pP bP pP eob)).run
          (memA c Y P B) =
        (Step.run (step E) fuel (.bb30 (BitVec.ofNat 32 0) sP yP pP bP pP eob)).run
          (memA c Y P B') := by
  have hN := N_le c
  have hs := h.ssize
  intro r
  induction r with
  | zero =>
    intro x B hx hB
    refine ⟨1, B, by omega, by rw [← show x = N c + 2 by omega]; exact hB, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [step, bb21, bits_simp, Bits.run_branch, run_bind, run_pure,
      sle_ofNat32 x (N c + 1) (by omega) (by omega), zero32,
      decide_eq_false (show ¬ x ≤ N c + 1 by omega), Bool.false_eq_true, ↓reduceIte]
  | succ r ih =>
    intro x B hx hB
    have hBs := hB.1
    have hB' := FR_init h hB (by omega)
    obtain ⟨k, B', hkb, hB'', hk⟩ := ih (x + 1) _ (by omega) hB'
    refine ⟨k + 2, B', by omega, hB'', fun fuel => ?_⟩
    have g1 := gep1 (memA_s h Y P B) h.slive c.so 672 (c.so + 672) (by push_cast; ring)
      (by dsimp only; omega) (by dsimp only; omega)
    have g2 := gep1 (memA_s h Y P B) h.slive (c.so + 672)
      (((BitVec.ofNat 32 x).signExtend 64).toInt * 4) (c.so + 672 + 4 * x)
      (by rw [toInt_signExtend_ofNat32 x (by omega)]; push_cast; ring) (by dsimp only; omega)
      (by dsimp only; omega)
    have st := store_s h Y P B hBs (BitVec.ofNat 32 0) (c.so + 672 + 4 * x) 4 (by omega)
      (by have := h.salign; omega)
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega, run_step_succ]
    simp only [step, bb21, bits_simp, Bits.run_branch, run_bind, run_pure,
      sle_ofNat32 x (N c + 1) (by omega) (by omega), show x ≤ N c + 1 by omega, decide_true,
      ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb23, bits_simp, Bits.run_index, run_bind, run_pure, g1, g2, zero32, st,
      run_add_nsw (nov_one x (by omega)), ofNat_add_one32]
    exact hk fuel

/-- `bb30`/`bb34`: `yy[x] = x` for `x` from `x0` to `nInUse` (`compress.c:161`). -/
theorem yy_loop (h : Hyps E c) (P B : Array Byte) (hB : FR c B (N c + 2) []) :
    ∀ r x Y, x + r = N c → YR Y x id → ∃ k Y', k ≤ 2 * r + 1 ∧ YR Y' (N c) id ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb30 (BitVec.ofNat 32 x) sP yP pP bP pP eob)).run
          (memA c Y P B) =
        (Step.run (step E) fuel (.bb41 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) sP yP pP bP pP eob)).run (memA c Y' P B) := by
  have hN := N_le c
  have hs := h.ssize
  have hBs := hB.1
  have g124 := fun Y => gep1 (memA_s h Y P B) h.slive c.so 124 (c.so + 124) (by push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have l124 := fun Y => load32 (memA_s h Y P B) h.slive (c.so + 124) 4 (by dsimp only; omega)
    (by have := h.salign; omega) (N c) (FR_nInUse h hB)
  intro r
  induction r with
  | zero =>
    intro x Y hx hY
    refine ⟨1, Y, by omega, by rw [← show x = N c by omega]; exact hY, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [step, bb30, bits_simp, Bits.run_branch, run_bind, run_pure, g124, l124,
      slt_ofNat32 x (N c) (by omega) (by omega), zero32,
      decide_eq_false (show ¬ x < N c by omega), Bool.false_eq_true, ↓reduceIte]
  | succ r ih =>
    intro x Y hx hY
    have hY' := YR_ext hY (by omega) x
    obtain ⟨k, Y', hkb, hY'', hk⟩ := ih (x + 1) _ (by omega) (YR_congr hY' id (by
      intro q hq
      by_cases hqx : q = x
      · simp [hqx]
      · simp [hqx]))
    refine ⟨k + 2, Y', by omega, hY'', fun fuel => ?_⟩
    have g := gep1 (memA_y h Y P B) rfl 0 ((BitVec.ofNat 32 x).signExtend 64).toInt x
      (by rw [toInt_signExtend_ofNat32 x (by omega)]; simp) (by simp [yobj]) (by
        simp only [yobj]; rw [hY.1]; omega)
    have st := store_y h Y P B (BitVec.ofNat 8 x) x 1 (by rw [hY.1]; omega) (by omega)
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega, run_step_succ]
    simp only [step, bb30, bits_simp, Bits.run_branch, run_bind, run_pure, g124, l124,
      slt_ofNat32 x (N c) (by omega) (by omega), show x < N c by omega, decide_true, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb34, bits_simp, Bits.run_index, run_bind, run_pure,
      show (Ptr.mem (yb c) 0) = Ptr.mem (yb c) ((0 : Nat) : Int) by simp, g, setWidth_ofNat32, st,
      run_add_nsw (nov_one x (by omega)), ofNat_add_one32]
    exact hk fuel

/-- `bb`: `yy` is reserved, the three pointer fields loaded, `makeMaps_e` called (its `Spec`),
and `EOB = nInUse + 1` computed (`compress.c:122-155`). -/
theorem entry_block (h : Hyps E c) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e"))
    (hs : StackRoom E c.m 272) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb sP)).run c.m =
      (Step.run (step E) fuel (.bb21 (BitVec.ofNat 32 0) sP yP pP bP pP eob)).run
        (memA c (Array.replicate 256 .undef) c.oP.bytes (Bm c)) := by
  have hN := N_le c
  have hss := h.ssize
  have hal := h.salign
  have hroom : Mem.stackUse c.m + Mem.reserve 256 ≤ E.stack := by
    have : Mem.reserve 256 = 272 := rfl
    unfold StackRoom at hs; omega
  have ha := run_alloca E 256 c.m hroom
  have e0 : (Obj.mk (Array.replicate 256 Byte.undef) Kind.stack true true
      (some (E.stackPlace c.m 256))) = yobj c (Array.replicate 256 .undef) := by
    rw [yobj, h.addr]
  rw [e0] at ha
  have hS0 : (c.m.push (yobj c (Array.replicate 256 .undef)))[c.sb]? = some c.oS := by
    rw [Array.getElem?_push, ite_neg (by have := lt_size_of_get? h.sobj; omega), h.sobj]
  have g56 := gep1 hS0 h.slive c.so 56 (c.so + 56) (by push_cast; ring) (by omega) (by omega)
  have g64 := gep1 hS0 h.slive c.so 64 (c.so + 64) (by push_cast; ring) (by omega) (by omega)
  have g72 := gep1 hS0 h.slive c.so 72 (c.so + 72) (by push_cast; ring) (by omega) (by omega)
  have lp1 := loadPtr1 (M := c.m.push (yobj c (Array.replicate 256 .undef))) hS0 h.slive
    (c.so + 56) (by omega) (by omega) _ h.fptr
  have lp2 := loadPtr1 (M := c.m.push (yobj c (Array.replicate 256 .undef))) hS0 h.slive
    (c.so + 64) (by omega) (by omega) _ h.fblock
  have lp3 := loadPtr1 (M := c.m.push (yobj c (Array.replicate 256 .undef))) hS0 h.slive
    (c.so + 72) (by omega) (by omega) _ h.fmtfv
  have hroom0 : StackRoom E (c.m.push (yobj c (Array.replicate 256 .undef))) 0 := by
    unfold StackRoom
    rw [Mem.stackUse_push_stack _ _ rfl rfl]
    simp only [yobj, Array.size_replicate]
    omega
  have hcall := hmm _ c.sb c.so c.oS c.u hroom0
    ⟨hS0, h.slive, h.swrit, by omega, by omega, h.inUse⟩
  rw [memA_after h] at hcall
  have hB0 : FR c (Bm c) 0 [] := ⟨Bm_size c, fun p _ _ => rfl, fun x hx => absurd hx (by omega)⟩
  have g124 := gep1 (memA_s h (Array.replicate 256 .undef) c.oP.bytes (Bm c)) h.slive c.so 124
    (c.so + 124) (by push_cast; ring) (by dsimp only; rw [Bm_size]; omega)
    (by dsimp only; rw [Bm_size]; omega)
  have l124 := load32 (memA_s h (Array.replicate 256 .undef) c.oP.bytes (Bm c)) h.slive
    (c.so + 124) 4 (by dsimp only; rw [Bm_size]; omega) (by omega) (N c) (FR_nInUse h hB0)
  rw [run_step_succ]
  simp only [step, bb, run_bind, ha, g56, g64, g72, lp1, lp2,
    lp3, hcall, g124, l124, run_add_nsw (nov_one (N c) (by omega)), ofNat_add_one32, run_pure,
    zero32]

end

end Bzip2.Bridge.Fn.generateMTFValues

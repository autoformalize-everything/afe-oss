import fn.generateMTFValues.Loop

/-!
# `generateMTFValues` refines the Oracle's `generateMtf` (L2; `compress.c:119-231`)

`generateMTFValues_refines`: for an `EState` and its arrays as `Hyps` describes them
(`Mem.lean`), and a `makeMaps_e` that meets its proved `Spec` (`fn/makeMaps_e/Spec.lean`), the
lifted function returns within `fuelBound` blocks and leaves exactly the memory the Oracle's
`generateMtf` of the column `bwtOf c` gives: `mtfv[0 .. nMTF)` its symbols (`PR`), `nMTF` their
number and `mtfFreq` its `freq` (`SR`), `yy` dead. `generateMTFValues_safe` (L1) follows.

The C loop computes `mfold` over the column's sequence numbers (`main_loop`, `OracleLoop.lean`),
and so does the Oracle (`generateMtf_eq`).

The run: the entry block (`entry_block`), the two initialisation loops (`freq_loop`, `yy_loop`),
the main loop (`main_loop`), then `final_block`: the pending run flushed (`flush_loop2`,
`compress.c:212-226`), `mtfv[wr] = EOB; mtfFreq[EOB]++; s->nMTF = wr + 1`
(`compress.c:228-230`, `eob_block`); `run_all` puts them together.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (generateMtf)

set_option hygiene false in
local notation "sP" => Ptr.mem c.sb (c.so : Int)
set_option hygiene false in
local notation "pP" => Ptr.mem c.pb (c.po : Int)
set_option hygiene false in
local notation "eob" => Bits.ofBitVec (BitVec.ofNat 32 (N c + 1))


/-- The `EState`'s bytes `B` at the end: `nMTF` (bytes `so + 668 ..< so + 672`,
`bzlib_private.h:254`) holds `nm`, `mtfFreq[x]` holds `F x` for each `x < nInUse + 2`, and every
other byte is as `makeMaps_e` left it (`Bm c`). -/
def SR (c : Ctx) (B : Array Byte) (nm : Nat) (F : Nat → Nat) : Prop :=
  B.size = c.oS.bytes.size ∧
    (∀ p < B.size, (p < c.so + 668 ∨ c.so + 672 + 4 * (N c + 2) ≤ p) → B[p]! = (Bm c)[p]!) ∧
    At32 B (c.so + 668) nm ∧ ∀ x < N c + 2, At32 B (c.so + 672 + 4 * x) (F x)

theorem SR_of_FR {c : Ctx} {B : Array Byte} {out : List Nat} (hB : FR c B (N c + 2) out)
    (hs : c.so + 1704 ≤ c.oS.bytes.size) (v : Nat) :
    SR c (writeBytes B (c.so + 668) (encode 32 (BitVec.ofNat 32 v))) v (fun x => out.count x) := by
  have hBs := hB.1
  have hN := N_le c
  refine ⟨by rw [makeMaps_e.writeBytes_size, hBs], ?_, ?_, ?_⟩
  · intro p hp h1
    rw [makeMaps_e.writeBytes_size] at hp
    rw [makeMaps_e.writeBytes_get _ _ _ _ hp, encode32_length, ite_neg (by omega)]
    exact hB.2.1 p hp (by omega)
  · intro k hk
    rw [makeMaps_e.writeBytes_get _ _ _ _ (by omega), encode32_length, ite_pos (by omega),
      show c.so + 668 + k - (c.so + 668) = k by omega, encode32_get _ _ hk]
  · intro x hx k hk
    rw [makeMaps_e.writeBytes_get _ _ _ _ (by omega), encode32_length, ite_neg (by omega)]
    exact hB.2.2 x hx k hk

section
variable (E : Env) {c : Ctx}

/-- `bb165`: `mtfv[wr] = EOB; wr++; mtfFreq[EOB]++; s->nMTF = wr` (`compress.c:228-230`), and
the return. -/
theorem eob_block (h : Hyps E c) (out : List Nat) (hw : out.length ≤ c.n) (Y P B : Array Byte)
    (hP : PR c P out) (hB : FR c B (N c + 2) out) :
    ∃ P' B', PR c P' (out ++ [N c + 1]) ∧
      SR c B' (out.length + 1) (fun x => (out ++ [N c + 1]).count x) ∧ ∀ fuel,
      (Step.run (step E) (fuel + 1) (.bb165 (BitVec.ofNat 32 out.length) sP pP eob)).run
        (memA c Y P B) = .ok ((), memA c Y P' B') := by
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
  refine ⟨P2, writeBytes B2 (c.so + 668) (encode 32 (BitVec.ofNat 32 (out.length + 1))),
    by rw [hP2, setWidth16_ofNat32]; exact PR_write hP (N c + 1) (by omega),
    SR_of_FR (FR_inc h hB (by omega) (N c + 1) (by omega)) hs _, fun fuel => ?_⟩
  rw [run_step_succ]
  simp only [step, bb165, bits_simp, Bits.run_index, run_bind, run_pure, gw, sw,
    run_add_nsw (nov_one out.length (by omega)), ofNat_add_one32, g672, gf, lf,
    run_add_nsw (nov_one (out.count (N c + 1)) (by omega)), sf, g668, sn]

/-- From the exit of the main loop to the return: the pending run's digits, if any, then
`bb165`. -/
theorem final_block (h : Hyps E c) (out : List Nat) (z : Nat) (Y P B : Array Byte)
    (hw : out.length + z ≤ c.n) (hP : PR c P out) (hB : FR c B (N c + 2) out) :
    ∃ k P' B', k ≤ 4 * z + 3 ∧ PR c P' (mfinal (out, z, []) (N c)) ∧
      SR c B' (mfinal (out, z, []) (N c)).length
        (fun x => (mfinal (out, z, []) (N c)).count x) ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb135 sP pP eob
        (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 z))).run (memA c Y P B) =
        .ok ((), memA c Y P' B') := by
  have hn := h.nlt
  by_cases hz : 0 < z
  · obtain ⟨k2, out2, P2, B2, he2, hk2b, hl2, hP2, hB2, hk2⟩ :=
      flush_loop2 E h Y c.n le_rfl (z - 1) out P B (by omega) hP hB
    rw [show z - 1 + 1 = z by omega] at he2
    obtain ⟨P3, B3, hP3, hB3, hm⟩ := eob_block E h out2 hl2 Y P2 B2 hP2 hB2
    have hf : mfinal (out, z, []) (N c) = out2 ++ [N c + 1] := by rw [mfinal, he2]
    refine ⟨k2 + 1 + 2, P3, B3, by omega, hf ▸ hP3, ?_, fun fuel => ?_⟩
    · rw [hf, List.length_append, List.length_singleton]; exact hB3
    rw [show fuel + (k2 + 1 + 2) = fuel + 1 + k2 + 1 + 1 by omega, run_step_succ]
    simp only [step, bb135, bits_simp, Bits.run_branch, run_bind, run_pure, zero32,
      slt_ofNat32 0 z (by omega) (by omega), hz, decide_true, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb137, bits_simp, run_bind, run_pure,
      run_add_nsw (a := BitVec.ofNat 32 z) (b := BitVec.ofInt 32 (-1))
        (by rw [saddOverflow_m1 z hz (by omega)]; simp), add_m1 z hz (by omega)]
    rw [hk2, hm]
  · have hz0 : z = 0 := by omega
    subst hz0
    obtain ⟨P3, B3, hP3, hB3, hm⟩ := eob_block E h out (by omega) Y P B hP hB
    have hf : mfinal (out, 0, []) (N c) = out ++ [N c + 1] := by
      rw [mfinal]; simp [runDigits_zero]
    refine ⟨1 + 1, P3, B3, by omega, hf ▸ hP3, ?_, fun fuel => ?_⟩
    · rw [hf, List.length_append, List.length_singleton]; exact hB3
    rw [show fuel + (1 + 1) = fuel + 1 + 1 by omega, run_step_succ]
    simp only [step, bb135, bits_simp, Bits.run_branch, run_bind, run_pure, zero32,
      slt_ofNat32 0 0 (by omega) (by omega), lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact hm fuel

end

/-- The BWT column as the C reads it (`compress.c:166-167`): byte `i` is `block[j]`, for
`j = ptr[i] - 1`, plus `nblock` if negative (`jOf`). -/
def bwtOf (c : Ctx) : ByteArray :=
  ⟨((List.range c.n).map fun i => UInt8.ofBitVec (c.blk (jOf c i))).toArray⟩

/-- A bound on the fuel the run takes, for any `nblock < 2 ^ 31`. -/
def fuelBound : Nat := 2 ^ 72

theorem llsOf_bwtOf (c : Ctx) :
    llsOf (bwtOf c) (makeMaps_e.inUseOf c.u) = (List.range' 0 c.n).map (llC c) := by
  simp [llsOf, bwtOf, llC, R, List.range_eq_range']

theorem inUse_bwtOf {E : Env} {c : Ctx} (h : Hyps E c) :
    ∀ b ∈ (bwtOf c).data.toList, (makeMaps_e.inUseOf c.u)[b.toNat]! = true := by
  intro b hb
  simp only [bwtOf, List.toList_toArray, List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have hlt := (c.blk (jOf c i)).isLt
  rw [UInt8.toNat_ofBitVec, inUseOf_get _ _ hlt]
  simpa using h.blk_used (jOf c i) (jOf_lt E h i hi)

/-- The whole run, to the return, with a fuel bound: the memory is `memA` of the final bytes,
`yy` dead. The state at the end is `mfold` over the column's sequence numbers. -/
theorem run_all (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e")) (c : Ctx)
    (hs : StackRoom E c.m 272) (h : Hyps E c) :
    ∃ k, k ≤ fuelBound ∧ ∃ Y P B,
      YR Y (N c) (fun q => (mfold ((List.range' 0 c.n).map (llC c)) (N c)).2.2[q]!) ∧
      PR c P (mfinal (mfold ((List.range' 0 c.n).map (llC c)) (N c)) (N c)) ∧
      SR c B (mfinal (mfold ((List.range' 0 c.n).map (llC c)) (N c)) (N c)).length
        (fun x => (mfinal (mfold ((List.range' 0 c.n).map (llC c)) (N c)) (N c)).count x) ∧
      ∀ fuel, (lifted E (fuel + k) (.mem c.sb (c.so : Int))).run c.m =
        .ok ((), killStack c.m.size (memA c Y P B)) := by
  have hN := N_le c
  have hn := h.nlt
  have hB0 : FR c (Bm c) 0 [] := ⟨Bm_size c, fun p _ _ => rfl, fun x hx => absurd hx (by omega)⟩
  obtain ⟨k1, B1, hk1b, hB1, hk1⟩ := freq_loop E h (Array.replicate 256 .undef) c.oP.bytes
    (N c + 2) 0 (Bm c) (by omega) hB0
  have hY0 : YR (Array.replicate 256 Byte.undef) 0 id :=
    ⟨by simp, fun q hq => absurd hq (by omega)⟩
  obtain ⟨k2, Y2, hk2b, hY2, hk2⟩ := yy_loop E h c.oP.bytes B1 hB1 (N c) 0 _ (by omega) hY0
  have hY2' : YR Y2 (N c) (fun q => (List.range (N c))[q]!) := YR_congr hY2 _ (by
    intro q hq
    rw [getElem!_pos _ q (by simpa using hq)]
    simp)
  obtain ⟨k3, out', z', L', Y3, P3, B3, he3, hk3b, hw3, hY3, hP3, hB3, hk3⟩ := main_loop E h c.n 0
    [] 0 (List.range (N c)) Y2 c.oP.bytes B1 (by omega) (by simp) (List.Perm.refl _) hY2'
    (PR_init c) hB1
  have hf : mfold ((List.range' 0 c.n).map (llC c)) (N c) = (out', z', L') := he3.symm
  obtain ⟨k4, P4, B4, hk4b, hP4, hB4, hk4⟩ := final_block E h out' z' Y3 P3 B3 hw3 hP3 hB3
  have hk3b' : k3 ≤ 2 ^ 31 * (600 + 4 * 2 ^ 31) + 1 := by
    have : c.n * iterBound c ≤ 2 ^ 31 * (600 + 4 * 2 ^ 31) :=
      Nat.mul_le_mul (by omega) (by unfold iterBound; omega)
    omega
  refine ⟨k4 + k3 + k2 + k1 + 1, by unfold fuelBound; omega, Y3, P4, B4, ?_, ?_, ?_,
    fun fuel => ?_⟩
  · rw [hf]; exact hY3
  · rw [hf]; exact hP4
  · rw [hf]; exact hB4
  apply run_frame
  rw [show fuel + (k4 + k3 + k2 + k1 + 1) = fuel + k4 + k3 + k2 + k1 + 1 by omega,
    entry_block E h hmm hs, hk1, hk2]
  simp only [List.length_nil] at hk3
  rw [hk3, hk4]

/-- **L2: `generateMTFValues` refines the Oracle's `generateMtf`** (`compress.c:119-231`). For
any `Env` whose `makeMaps_e` meets its proved `Spec`, any memory and objects as `Hyps` describes
them, and room for the function's 272 bytes of stack (`yy[256]`), with `r` the Oracle's
`generateMtf` of the column `bwtOf c` (`block[ptr[i] - 1]`) and the flags `inUse`, there is a fuel
`k ≤ fuelBound` with which the lifted function, called on `s`, returns, whatever fuel is added,
and leaves exactly `killStack (memA c Y P B)`: `yy` dead, and
* `arr1`'s bytes `P`: `mtfv[0 .. nMTF)` holds `r.syms`, every byte before `po` and after the
  symbols as it was (`PR`);
* the `EState`'s bytes `B`: `nMTF = r.syms.size`, `mtfFreq[x] = r.freq[x]` for `x < nInUse + 2`,
  `nInUse = r.nInUse`, and every other byte as `makeMaps_e` left it (`SR`);
* `yy`'s first `nInUse` bytes hold the final move-to-front list, the rest of its 256 bytes are
  not stated (the object is dead). -/
theorem generateMTFValues_refines (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e"))
    (c : Ctx) (hs : StackRoom E c.m 272) (h : Hyps E c) :
    ∃ k, k ≤ fuelBound ∧ ∃ Y P B, Y.size = 256 ∧
      PR c P ((generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).syms.toList.map UInt16.toNat) ∧
      SR c B (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).syms.size
        (fun x => (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).freq[x]!) ∧
      At32 B (c.so + 124) (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).nInUse ∧
      ∀ fuel, (lifted E (fuel + k) (.mem c.sb (c.so : Int))).run c.m =
        .ok ((), killStack c.m.size (memA c Y P B)) := by
  obtain ⟨hsy, hcnt, hnu⟩ := generateMtf_eq (bwtOf c) (makeMaps_e.inUseOf c.u) (inUse_bwtOf h)
  rw [llsOf_bwtOf] at hsy
  obtain ⟨k, hk, Y, P, B, hY, hP, hB, hrun⟩ := run_all E hmm c hs h
  refine ⟨k, hk, Y, P, B, hY.1, by rw [hsy]; exact hP, ?_, ?_, hrun⟩
  · have hlen : (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).syms.size =
        (mfinal (mfold ((List.range' 0 c.n).map (llC c)) (N c)) (N c)).length := by
      rw [← hsy]; simp
    refine ⟨hB.1, hB.2.1, hlen ▸ hB.2.2.1, fun x hx => ?_⟩
    show At32 B _ (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).freq[x]!
    rw [hcnt.2 x hx, hsy]
    exact hB.2.2.2 x hx
  · rw [hnu]
    intro k hk'
    rw [hB.2.1 _ (by rw [hB.1]; have := h.ssize; omega) (by omega)]
    exact Bm_nInUse c h.ssize k hk'

/-- **L1: `generateMTFValues` is safe and returns** (`compress.c:119-231`): no undefined
behaviour and no running out of fuel, from `generateMTFValues_refines`. -/
theorem generateMTFValues_safe (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e"))
    (c : Ctx) (hs : StackRoom E c.m 272) (h : Hyps E c) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem c.sb (c.so : Int))).run c.m = .ok (r, m') := by
  obtain ⟨k, -, Y, P, B, -, -, -, -, hrun⟩ := generateMTFValues_refines E hmm c hs h
  exact ⟨k, fun fuel => ⟨(), _, hrun fuel⟩⟩

end Bzip2.Bridge.Fn.generateMTFValues

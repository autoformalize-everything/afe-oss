import fn.generateMTFValues.Iter

/-!
# The main loop of `generateMTFValues` (`compress.c:163-209`), one iteration and all of them

`iter` takes the loop head `bb41` at `i < nblock` to the loop head at `i + 1`, keeping the
invariant of `Iter.lean`, with the state `(out, zPend, yy)` going to `mstep` of it on
`ll_i = llC c i` (`OracleLoop.lean`); `main_loop` runs it `nblock - i` times, by induction, to the
exit `bb135`, the state the fold of `mstep`. Each iteration takes at most `iterBound c` blocks.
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

/-- `ll_i = unseqToSeq[block[j]]` for `j = jOf c i` (`compress.c:166-167`): the sequence
number of the `i`-th byte of the column. -/
def llC (c : Ctx) (i : Nat) : Nat := ((R c).1[(c.blk (jOf c i)).toNat]!).toNat

/-- The blocks of fuel one iteration takes at most. -/
def iterBound (c : Ctx) : Nat := 600 + 4 * c.n

section
variable (E : Env) {c : Ctx}

/-- One iteration of the main loop (`compress.c:164-208`). -/
theorem iter (h : Hyps E c) (i : Nat) (hi : i < c.n) (out : List Nat) (z : Nat) (L : List Nat)
    (Y P B : Array Byte) (hw : out.length + z ≤ i) (hL : L.Perm (List.range (N c)))
    (hY : YR Y (N c) (fun q => L[q]!)) (hP : PR c P out) (hB : FR c B (N c + 2) out) :
    ∃ (k : Nat) (out' : List Nat) (z' : Nat) (L' : List Nat) (Y' P' B' : Array Byte),
      (out', z', L') = mstep (out, z, L) (llC c i) ∧ k ≤ iterBound c ∧
      out'.length + z' ≤ i + 1 ∧ L'.Perm (List.range (N c)) ∧
      YR Y' (N c) (fun q => L'[q]!) ∧ PR c P' out' ∧ FR c B' (N c + 2) out' ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb41 (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 z)
          (BitVec.ofNat 32 i) sP yP pP bP pP eob)).run (memA c Y P B) =
        (Step.run (step E) fuel (.bb41 (BitVec.ofNat 32 out'.length) (BitVec.ofNat 32 z')
          (BitVec.ofNat 32 (i + 1)) sP yP pP bP pP eob)).run (memA c Y' P' B') := by
  have hN := N_le c
  have hs := h.ssize
  have hal := h.salign
  have hn := h.nlt
  have hBs := hB.1
  have hLlen : L.length = N c := by simpa using hL.length_eq
  have hnd : L.Nodup := hL.nodup_iff.2 List.nodup_range
  have hLlt : ∀ q < N c, L[q]! < N c := fun q hq => by
    rw [getElem!_pos L q (by omega)]
    simpa using hL.mem_iff.1 (List.getElem_mem (show q < L.length by omega))
  obtain ⟨k1, hk1b, hk1⟩ := head_block E h i hi (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 z)
    Y P B out (N c + 2) out hP (by omega) hB
  have hj := jOf_lt E h i hi
  have hxu := h.blk_used (jOf c i) hj
  have hxlt : (c.blk (jOf c i)).toNat < 256 := (c.blk (jOf c i)).isLt
  have hinuse : (makeMaps_e.inUseOf c.u)[(c.blk (jOf c i)).toNat]! = true := by
    rw [inUseOf_get _ _ hxlt]; simpa using hxu
  have hll := seq_lt c _ hxlt hxu
  -- `bb55`: `ll_i = unseqToSeq[block[j]]`, compared with `yy[0]`
  have g384 := gep1 (memA_s h Y P B) h.slive c.so 384 (c.so + 384) (by push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have gj := gep1 (memA_b h Y P B) h.blive c.bo ((BitVec.ofNat 32 (jOf c i)).signExtend 64).toInt
    (c.bo + jOf c i) (by rw [toInt_signExtend_ofNat32 _ (by omega)]; push_cast; ring)
    (by have := h.bsize; omega) (by have := h.bsize; omega)
  have lb := load8 (memA_b h Y P B) h.blive (c.bo + jOf c i) 1 (by have := h.bsize; omega)
    (by omega) _ (h.fblk _ hj)
  have gu := gep1 (memA_s h Y P B) h.slive (c.so + 384) ((c.blk (jOf c i)).setWidth 64).toInt
    (c.so + 384 + (c.blk (jOf c i)).toNat) (by rw [toInt_setWidth8']; push_cast; ring)
    (by dsimp only; omega) (by dsimp only; omega)
  have lu := load8 (memA_s h Y P B) h.slive (c.so + 384 + (c.blk (jOf c i)).toNat) 1
    (by dsimp only; omega) (by omega) (BitVec.ofNat 8 ((R c).1[(c.blk (jOf c i)).toNat]!).toNat)
    (by rw [FR_unseq h hB _ hxlt hinuse, toBitVec_u8])
  have l0 := loady0 E h Y P B hY.1 (BitVec.ofNat 8 L[0]!) (hY.2 0 (by omega))
  by_cases hA : L[0]! = ((R c).1[(c.blk (jOf c i)).toNat]!).toNat
  · -- `yy[0] == ll_i`: `zPend++` (`compress.c:170-171`)
    refine ⟨k1 + 3, out, z + 1, L, Y, P, B, (mstep_front out z L _ hA).symm,
      by unfold iterBound; omega,
      by omega, hL, hY, hP, hB, fun fuel => ?_⟩
    rw [show fuel + (k1 + 3) = fuel + 1 + 1 + 1 + k1 by omega, hk1, run_step_succ]
    simp only [step, bb55, bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_pure, g384,
      gj, lb, gu, lu, gepy0 E h, l0, hA, beq_self_eq_true, ↓reduceIte]
    rw [run_step_succ]
    simp only [step, bb68, bits_simp, run_bind, run_pure, run_add_nsw (nov_one z (by omega)),
      ofNat_add_one32]
    rw [run_step_succ]
    simp only [step, bb133, bits_simp, run_bind, run_pure, run_add_nsw (nov_one i (by omega)),
      ofNat_add_one32]
  · -- move `ll_i` to the front (`compress.c:172-207`)
    set ll := ((R c).1[(c.blk (jOf c i)).toNat]!).toNat with hll_def
    have hmem : ll ∈ L := hL.mem_iff.2 (List.mem_range.2 hll)
    obtain ⟨kk, hkkdef⟩ : ∃ kk, kk = L.idxOf ll := ⟨_, rfl⟩
    have hkkl : kk < L.length := hkkdef ▸ List.idxOf_lt_length_of_mem hmem
    have hkkv : L[kk] = ll := by subst hkkdef; exact List.getElem_idxOf hkkl
    have hk : L[kk]! = ll := by rw [getElem!_pos L kk hkkl]; exact hkkv
    have hkk0 : kk ≠ 0 := by
      rintro rfl; exact hA hk
    have hne : ∀ q, 1 ≤ q → q < kk → L[q]! ≠ ll := by
      intro q _ hq e
      rw [getElem!_pos L q (by omega), ← hkkv] at e
      have := (hnd.getElem_inj_iff).1 e
      omega
    have h2 : 2 ≤ N c := by omega
    have step55 : ∀ (fuel : Nat), (Step.run (step E) (fuel + 1) (.bb55 (BitVec.ofNat 32 (jOf c i))
        sP yP pP bP pP eob (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 z)
        (BitVec.ofNat 32 i))).run (memA c Y P B) =
        (Step.run (step E) fuel (.bb70 sP yP pP bP pP eob (BitVec.ofNat 32 out.length)
          (BitVec.ofNat 32 z) (BitVec.ofNat 32 i) (BitVec.ofNat 8 ll))).run (memA c Y P B) := by
      intro fuel
      rw [run_step_succ]
      simp only [step, bb55, bits_simp, Bits.run_branch, Bits.run_index, run_bind, run_pure, g384,
        gj, lb, gu, lu, gepy0 E h, l0, eq8 L[0]! ll (by have := hLlt 0 (by omega); omega)
          (by omega), decide_eq_false hA, Bool.false_eq_true, ↓reduceIte]
    -- the run to `bb100`, with the pending run written, then the move to front
    have finish : ∀ (out2 : List Nat) (P2 B2 : Array Byte), out2.length ≤ i →
        PR c P2 out2 → FR c B2 (N c + 2) out2 →
        ∃ k Y' P' B', k ≤ 515 ∧ YR Y' (N c) (fun q => (ll :: L.eraseIdx kk)[q]!) ∧
          PR c P' (out2 ++ [kk + 1]) ∧ FR c B' (N c + 2) (out2 ++ [kk + 1]) ∧ ∀ fuel,
          (Step.run (step E) (fuel + k) (.bb100 (BitVec.ofNat 32 out2.length) (BitVec.ofNat 32 0)
            sP yP pP bP pP eob (BitVec.ofNat 32 i) (BitVec.ofNat 8 ll))).run (memA c Y P2 B2) =
          (Step.run (step E) fuel (.bb41 (BitVec.ofNat 32 (out2 ++ [kk + 1]).length)
            (BitVec.ofNat 32 0) (BitVec.ofNat 32 (i + 1)) sP yP pP bP pP eob)).run
            (memA c Y' P' B') := by
      intro out2 P2 B2 hl2 hP2 hB2
      obtain ⟨Y3, hY3, hf⟩ := front_block E h P2 B2 (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 out2.length) (BitVec.ofNat 32 0) (BitVec.ofNat 8 ll) L h2 Y hY
      obtain ⟨k4, Y4, hk4b, hY4, hk4⟩ := search_loop E h P2 B2 (BitVec.ofNat 32 i)
        (BitVec.ofNat 32 out2.length) (BitVec.ofNat 32 0) L ll kk hLlen hLlt (by omega) hk hne
        (kk - 1) 1 Y3 (by omega) le_rfl hY3
      obtain ⟨Y5, P5, B5, hY5, hP5, hB5, hk5⟩ := tail_block E h L hLlen kk ll (by omega) hk out2 i
        hi hl2 (BitVec.ofNat 32 0) Y4 P2 B2 hY4 hP2 hB2
      refine ⟨2 + k4 + 1, Y5, P5, B5, by omega, hY5, hP5, hB5, fun fuel => ?_⟩
      rw [show fuel + (2 + k4 + 1) = fuel + 2 + k4 + 1 by omega, hf, hk4, hk5]
    have hperm := mtf_perm L (N c) kk hL hkkl
    rw [hk] at hperm
    by_cases hz : 0 < z
    · obtain ⟨k2, out2, P2, B2, he2, hk2b, hl2, hP2, hB2, hk2⟩ := flush_loop E h Y
        (BitVec.ofNat 32 i) (BitVec.ofNat 8 ll) i (by omega) (z - 1) out P B (by omega) hP hB
      obtain ⟨k3, Y', P', B', hk3b, hY', hP', hB', hk3⟩ := finish out2 P2 B2 hl2 hP2 hB2
      refine ⟨k1 + 1 + 2 + k2 + k3, out2 ++ [kk + 1], 0, _, Y', P', B', ?_,
        by unfold iterBound; omega, by simp; omega, hperm, hY', hP', hB', fun fuel => ?_⟩
      · rw [he2, show z - 1 + 1 = z by omega, hkkdef, show llC c i = ll from rfl,
          mstep_move _ _ _ _ hA]
      rw [show fuel + (k1 + 1 + 2 + k2 + k3) = fuel + k3 + k2 + 1 + 1 + 1 + k1 by omega, hk1,
        step55, run_step_succ]
      simp only [step, bb70, bits_simp, Bits.run_branch, run_bind, run_pure, zero32,
        slt_ofNat32 0 z (by omega) (by omega), hz, decide_true, ↓reduceIte]
      rw [run_step_succ]
      simp only [step, bb72, bits_simp, run_bind, run_pure,
        run_add_nsw (a := BitVec.ofNat 32 z) (b := BitVec.ofInt 32 (-1))
          (by rw [saddOverflow_m1 z hz (by omega)]; simp), add_m1 z hz (by omega)]
      rw [hk2, hk3]
    · have hz0 : z = 0 := by omega
      subst hz0
      obtain ⟨k3, Y', P', B', hk3b, hY', hP', hB', hk3⟩ := finish out P B (by omega) hP hB
      refine ⟨k1 + 1 + 1 + k3, out ++ [kk + 1], 0, _, Y', P', B', ?_,
        by unfold iterBound; omega, by simp; omega, hperm, hY', hP', hB', fun fuel => ?_⟩
      · rw [hkkdef, show llC c i = ll from rfl, mstep_move _ _ _ _ hA, runDigits_zero,
          List.append_nil]
      rw [show fuel + (k1 + 1 + 1 + k3) = fuel + k3 + 1 + 1 + k1 by omega, hk1, step55,
        run_step_succ]
      simp only [step, bb70, bits_simp, Bits.run_branch, run_bind, run_pure, zero32,
        slt_ofNat32 0 0 (by omega) (by omega), lt_irrefl, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [hk3]

/-- The main loop, from `i` to its exit at `i = nblock` (`compress.c:163`): the state is `mstep`
over the sequence numbers `llC c i'` of the passes left, `i ≤ i' < nblock`. -/
theorem main_loop (h : Hyps E c) :
    ∀ (r i : Nat) (out : List Nat) (z : Nat) (L : List Nat) (Y P B : Array Byte), i + r = c.n →
      out.length + z ≤ i → L.Perm (List.range (N c)) →
      YR Y (N c) (fun q => L[q]!) → PR c P out → FR c B (N c + 2) out →
      ∃ k out' z' L' Y' P' B',
        (out', z', L') = ((List.range' i r).map (llC c)).foldl mstep (out, z, L) ∧
        k ≤ r * iterBound c + 1 ∧ out'.length + z' ≤ c.n ∧ YR Y' (N c) (fun q => L'[q]!) ∧
        PR c P' out' ∧ FR c B' (N c + 2) out' ∧ ∀ fuel,
          (Step.run (step E) (fuel + k) (.bb41 (BitVec.ofNat 32 out.length) (BitVec.ofNat 32 z)
            (BitVec.ofNat 32 i) sP yP pP bP pP eob)).run (memA c Y P B) =
          (Step.run (step E) fuel (.bb135 sP pP eob (BitVec.ofNat 32 out'.length)
            (BitVec.ofNat 32 z'))).run (memA c Y' P' B') := by
  have hs := h.ssize
  have hal := h.salign
  have hn := h.nlt
  intro r
  induction r with
  | zero =>
    intro i out z L Y P B hi hw hL hY hP hB
    have hi' : i = c.n := by omega
    subst hi'
    refine ⟨1, out, z, L, Y, P, B, by simp, by omega, hw, hY, hP, hB, fun fuel => ?_⟩
    have hBs := hB.1
    have g108 := gep1 (memA_s h Y P B) h.slive c.so 108 (c.so + 108) (by push_cast; ring)
      (by dsimp only; omega) (by dsimp only; omega)
    have l108 := load32 (memA_s h Y P B) h.slive (c.so + 108) 4 (by dsimp only; omega)
      (by omega) c.n (FR_nblock h hB)
    rw [run_step_succ]
    simp only [step, bb41, bits_simp, Bits.run_branch, run_bind, run_pure, g108, l108,
      slt_ofNat32 c.n c.n (by omega) (by omega), lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte]
  | succ r ih =>
    intro i out z L Y P B hi hw hL hY hP hB
    obtain ⟨k1, out1, z1, L1, Y1, P1, B1, he1, hk1b, hw1, hL1, hY1, hP1, hB1, hk1⟩ :=
      iter E h i (by omega) out z L Y P B hw hL hY hP hB
    obtain ⟨k2, out', z', L', Y', P', B', he', hk2b, hw', hY', hP', hB', hk2⟩ :=
      ih (i + 1) out1 z1 L1 Y1 P1 B1 (by omega) hw1 hL1 hY1 hP1 hB1
    refine ⟨k2 + k1, out', z', L', Y', P', B', ?_, by rw [Nat.add_mul, Nat.one_mul]; omega, hw',
      hY', hP', hB', fun fuel => ?_⟩
    · rw [he', he1, List.range'_succ, List.map_cons, List.foldl_cons]
    · rw [show fuel + (k2 + k1) = fuel + k2 + k1 by omega, hk1, hk2]

end

end Bzip2.Bridge.Fn.generateMTFValues

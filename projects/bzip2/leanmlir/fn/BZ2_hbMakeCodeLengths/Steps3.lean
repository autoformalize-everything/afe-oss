import BZ2_hbMakeCodeLengths.Steps2

/-!
# `BZ2_hbMakeCodeLengths`: one step of nodes 36 to 49, lengths and scaling

* 36 `bb265`: `AssertH(nNodes < 516, 2002)` (`huffman.c:112`), the passing branch to `bb268`
  (the failing one, nodes 37 to 39, calls `BZ2_bz__AssertH__fail`, which the proof never reaches);
* 40 `bb268`: `tooLong = False; i = 1` (`huffman.c:114-115`);
* 41 `bb269`: `i <= alphaSize`, with `j = 0; k = i` (`huffman.c:115-117`);
* 42 `bb272`, 43 `bb277`: `while (parent[k] >= 0) { k = parent[k]; j++; }` (`huffman.c:118`);
* 44 `bb282`: `len[i-1] = j; if (j > maxLen) tooLong = True; i++` (`huffman.c:119-120`);
* 45 `bb292`: `if (! tooLong) break;` (`huffman.c:123`), else `i = 1`;
* 46 `bb296`, 47 `bb298`: `weight[i] = (1 + (weight[i] >> 8) / 2) << 8` for `i = 1 ..
  alphaSize` (`huffman.c:142-146`), then back to `bb40` (node 5);
* 48 `bb311`, 49: the return.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG

set_option linter.unusedSimpArgs false

theorem nodes36 : fn.nodes[36]? = some (.code [10] [] node36) := rfl
theorem nodes40 : fn.nodes[40]? = some (.code [] [17, 18] node40) := rfl
theorem nodes41 : fn.nodes[41]? = some (.code [2, 18, 19, 20] [19, 20] node41) := rfl
theorem nodes42 : fn.nodes[42]? = some (.code [19, 24] [] node42) := rfl
theorem nodes43 : fn.nodes[43]? = some (.code [19, 24, 20] [19, 20] node43) := rfl
theorem nodes44 : fn.nodes[44]? = some (.code [20, 18, 0, 3, 17] [17, 18] node44) := rfl
theorem nodes45 : fn.nodes[45]? = some (.code [17, 21] [21] node45) := rfl
theorem nodes46 : fn.nodes[46]? = some (.code [2, 21] [] node46) := rfl
theorem nodes47 : fn.nodes[47]? = some (.code [21, 22] [21] node47) := rfl
theorem nodes48 : fn.nodes[48]? = some (.code [] [] node48) := rfl
theorem nodes49 : fn.nodes[49]? = some .ret := rfl

/-- The `i8` value of `tooLong`. -/
abbrev f8 (b : Bool) : LLVM.IntW 8 :=
  PoisonOr.value (if b then BitVec.ofInt 8 1 else BitVec.ofInt 8 0)

section
variable (env : Env)

/-- `bb265`: `nNodes < 516` passes `AssertH` (`huffman.c:112`): on to `bb268`. -/
theorem step36 (st : St) (s : GlobalState) (N : Nat) (hN : N < 516) (h10 : st 10 = v32 N) :
    (fn.step env 36 st : StateT GlobalState PoisonOr _) s = .value (.inl (40, st), s) := by
  rw [Fn.step_code env fn nodes36]
  simp only [pick_cons, pick_nil]
  rw [h10]
  simp only [node36, op]; mcl_denote
  simp only [slt_true (x := (N : Int)) (y := 516) (R32.of_nat (by omega)) ⟨by decide, by decide⟩
      (by omega), and_false, ite_true, ite_false, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_nil, pure_run, PoisonOr.value_bind]
  rfl

/-- `bb268`: `tooLong = False; i = 1`, on to `bb269`. -/
theorem step40 (st : St) (s : GlobalState) :
    (fn.step env 40 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (41, Function.update (Function.update st 17 (f8 false)) 18 (v32 1)), s) := by
  rw [Fn.step_code env fn nodes40]
  simp only [pick_cons, pick_nil]
  simp only [node40, op]; mcl_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil,
    Bool.false_eq_true, ite_false]
  rfl

/-- `bb269`: `i <= alphaSize` decides between `bb272` (with `k = i`, `j = 0`) and `bb292`. -/
theorem step41 (st : St) (s : GlobalState) (al i : Nat) (hal : al < 2 ^ 31) (hi : i < 2 ^ 31)
    (h2 : st 2 = v32 al) (h18 : st 18 = v32 i) :
    (fn.step env 41 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if i ≤ al then 42 else 45,
        if i ≤ al then Function.update (Function.update st 19 (v32 i)) 20 (v32 0)
        else Function.update (Function.update st 19 (st 19)) 20 (st 20)), s) := by
  rw [Fn.step_code env fn nodes41]
  simp only [pick_cons, pick_nil]
  rw [h2, h18]
  simp only [node41, op]; mcl_denote
  by_cases hc : i ≤ al
  · simp only [sle_true (x := (i : Int)) (y := (al : Int)) (R32.of_nat hi) (R32.of_nat hal)
      (by omega), ite_eq_left hc, and_false, ite_true, ite_false, hvector_head_cons, hvector_tail_cons,
      getOrUB_value, write_cons, write_nil, pure_run, PoisonOr.value_bind]
    rfl
  · simp only [sle_false (x := (i : Int)) (y := (al : Int)) (R32.of_nat hi) (R32.of_nat hal)
      (by omega), ite_eq_right hc, and_false, Bool.false_eq_true, ite_true, ite_false,
      hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil, pure_run,
      PoisonOr.value_bind]
    cases h19 : st 19; cases h20 : st 20; rfl

/-- `bb272`: `parent[k] >= 0` decides between `bb277` and `bb282`. -/
theorem step42 (st : St) (s : GlobalState) (a k : Nat) {H W P : Nat → Int} (m : Mem3 s a H W P)
    (hk : k < 516) (hr : R32 (P k)) (h19 : st 19 = v32 k)
    (h24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr)) :
    (fn.step env 42 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if 0 ≤ P k then 43 else 44, st), s) := by
  have l1 := m.p.load hk
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (k : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes42]
  simp only [pick_cons, pick_nil]
  rw [h19, h24]
  simp only [node42, op]; mcl_denote
  simp only [ptradd_val, l1, PoisonOr.value_bind,
    sle_ofInt (x := 0) (y := P k) ⟨by decide, by decide⟩ hr, decide_eq_true_eq, and_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb277`: `k = parent[k]; j++`, back to `bb272`. -/
theorem step43 (st : St) (s : GlobalState) (a k j : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hk : k < 516) (hj : j + 1 < 2 ^ 31) (h19 : st 19 = v32 k)
    (h24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr)) (h20 : st 20 = v32 j) :
    (fn.step env 43 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (42, Function.update (Function.update st 19 (v32 (P k))) 20
        (v32 (j + 1 : Nat))), s) := by
  have l1 := m.p.load hk
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (k : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes43]
  simp only [pick_cons, pick_nil]
  rw [h19, h24, h20]
  simp only [node43, op]; mcl_denote
  simp only [saddOverflow_one_nat hj, add_one_nat, Bool.false_eq_true, ite_false, ptradd_val,
    l1, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil]
  rfl

/-- `bb282`: `len[i-1] = j; if (j > maxLen) tooLong = True; i++`, back to `bb269`. -/
theorem step44 (st : St) (s : GlobalState) (i j mx : Nat) (ln : Pointer) (hi1 : 1 ≤ i)
    (hi : i + 1 < 2 ^ 31) (hj : j < 2 ^ 31) (hmx : mx < 2 ^ 31) (h20 : st 20 = v32 j)
    (h18 : st 18 = v32 i) (h0 : st 0 = (PoisonOr.value ln : SLLVM.Ptr)) (h3 : st 3 = v32 mx)
    (h64 : ln.offset.toNat + (i - 1) < 2 ^ 64) (u : BitVec 8)
    (hb : Bits s ln.id (8 * (ln.offset.toNat + (i - 1))) 8 u) :
    ∃ s', (fn.step env 44 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (41, Function.update (Function.update st 17
        (if mx < j then f8 true else st 17)) 18 (v32 (i + 1 : Nat))), s') ∧
      Stored s s' ln.id (8 * (ln.offset.toNat + (i - 1))) 8 (BitVec.ofNat 8 j) := by
  obtain ⟨s', e, hS⟩ := store_at s ln.id
    (ln.offset + BitVec.signExtend 64 (BitVec.ofInt 32 ((i - 1 : Nat) : Int)))
    (ln.offset.toNat + (i - 1)) 8 (BitVec.ofNat 8 j) u
    (offset_byte _ _ (by omega) h64) hb
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn nodes44]
  simp only [pick_cons, pick_nil]
  rw [h20, h18, h0, h3]
  simp only [node44, op]; mcl_denote
  simp only [trunc_nat, ssubOverflow_one_nat hi1 (by omega), sub_one_nat i hi1,
    Bool.false_eq_true, ite_false, ptradd_val, e, PoisonOr.value_bind,
    slt_ofInt (R32.of_nat hmx) (R32.of_nat hj), decide_eq_true_eq, Nat.cast_lt, and_false,
    saddOverflow_one_nat (i := i) (by omega), add_one_nat, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  by_cases hc : mx < j
  · simp only [ite_eq_left hc, ite_true]
    rfl
  · simp only [ite_eq_right hc, ite_false]
    cases h17 : st 17; rfl

/-- `bb292`: `tooLong` decides between `bb296` (with `i = 1`) and `bb311`. -/
theorem step45 (st : St) (s : GlobalState) (b : Bool) (h17 : st 17 = f8 b) :
    (fn.step env 45 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if b then 46 else 48,
        Function.update st 21 (if b then v32 1 else st 21)), s) := by
  rw [Fn.step_code env fn nodes45]
  simp only [pick_cons, pick_nil]
  rw [h17]
  simp only [node45, op]; mcl_denote
  cases b
  · simp only [Bool.false_eq_true, ite_false, and_false]
    have : (BitVec.ofInt 8 0 != BitVec.ofInt 8 0) = false := by decide
    simp only [this, Bool.false_eq_true, ite_false, hvector_head_cons, hvector_tail_cons,
      getOrUB_value, write_cons, write_nil, pure_run, PoisonOr.value_bind]
    cases h21 : st 21; rfl
  · simp only [ite_true, and_false]
    have : (BitVec.ofInt 8 1 != BitVec.ofInt 8 0) = true := by decide
    simp only [this, ite_true, ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value,
      write_cons, write_nil, pure_run, PoisonOr.value_bind]
    rfl

/-- `bb296`: `i <= alphaSize` decides between `bb298` and `bb40` (node 5, the next trip). -/
theorem step46 (st : St) (s : GlobalState) (al i : Nat) (hal : al < 2 ^ 31) (hi : i < 2 ^ 31)
    (h2 : st 2 = v32 al) (h21 : st 21 = v32 i) :
    (fn.step env 46 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if i ≤ al then 47 else 5, st), s) := by
  rw [Fn.step_code env fn nodes46]
  simp only [pick_cons, pick_nil]
  rw [h2, h21]
  simp only [node46, op]; mcl_denote
  simp only [sle_ofInt (R32.of_nat hi) (R32.of_nat hal), decide_eq_true_eq, Nat.cast_le,
    and_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, pure_run,
    PoisonOr.value_bind]
  split_ifs <;> rfl

/-- `bb298`: `weight[i] = (1 + (weight[i] >> 8) / 2) << 8; i++`, back to `bb296`. -/
theorem step47 (st : St) (s : GlobalState) (a i w : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hi : i < 516) (hw : W i = (w : Int)) (hw31 : w < 2 ^ 31)
    (h21 : st 21 = v32 i) (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 47 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (46, Function.update st 21 (v32 (i + 1 : Nat))), s') ∧
      Mem3 s' a H (Function.update W i (((1 + w / 256 / 2) * 256 : Nat) : Int)) P ∧
      Same s s' a := by
  have l1 := m.w.load hi
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hw] at l1
  obtain ⟨s', e, m', hs⟩ := m.storeW hi
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (((1 + w / 256 / 2) * 256 : Nat) : Int)
  refine ⟨s', ?_, m', hs⟩
  have hsh : BitVec.ofInt 32 (((1 + w / 256 / 2 : Nat) : Int)) <<< BitVec.ofInt 32 8 =
      BitVec.ofInt 32 (((1 + w / 256 / 2) * 256 : Nat) : Int) := by
    rw [shl_eight]; push_cast; rfl
  have hdiv := sdiv_nat (w / 256) 2 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hdiv
  rw [Fn.step_code env fn nodes47]
  simp only [pick_cons, pick_nil]
  rw [h21, h22]
  simp only [node47, op]; mcl_denote
  simp only [ptradd_val, l1, PoisonOr.value_bind, ge32_eight, ite_false, ashr_eight w hw31,
    sdiv_two_ok w hw31, two_ne_zero32, false_or, Bool.false_eq_true, hdiv, pure_run,
    saddOverflow_one_nat' (i := w / 256 / 2) (by omega), one_add_nat, hsh, e,
    saddOverflow_one_nat (i := i) (by omega), add_one_nat, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb311`: on to the return. -/
theorem step48 (st : St) (s : GlobalState) :
    (fn.step env 48 st : StateT GlobalState PoisonOr _) s = .value (.inl (49, st), s) := by
  rw [Fn.step_code env fn nodes48]
  simp only [pick_cons, pick_nil]
  simp only [node48, op]; mcl_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- At node 49 (`ret`) the run returns, with no UB. -/
theorem runFuel_ret (m : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (m + 1) 49 st : StateT GlobalState PoisonOr _) s = .value (some .nil, s) := by
  rw [Fn.runFuel_succ, Fn.step_ret env fn nodes49]
  rfl

end

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

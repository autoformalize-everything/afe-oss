import BZ2_hbMakeCodeLengths.Steps1

/-!
# `BZ2_hbMakeCodeLengths`: one step of nodes 17 to 35, the merge loop

One pass of `while (nHeap > 1)` (`huffman.c:100-110`):
* 17 `bb86`: `n1 = heap[1]; heap[1] = heap[nHeap]; nHeap--` and `DOWNHEAP(1)` starts
  (`huffman.c:101`, `zz = 1`, `tmp = heap[1]`);
* 18 `bb97` to 22 `bb132`: `DOWNHEAP`'s loop (`huffman.c:48-57`): 18 `yy = zz << 1; if (yy >
  nHeap) break`, 19 `yy < nHeap`, 20 the smaller child, 21 `if (weight[tmp] < weight[heap[yy]])
  break`, 22 `heap[zz] = heap[yy]; zz = yy`;
* 23 `bb138`: `heap[zz] = tmp` (`huffman.c:58`), then `n2 = heap[1]; heap[1] = heap[nHeap];
  nHeap--` and the second `DOWNHEAP(1)` (`huffman.c:102`);
* 24 `bb151` to 28 `bb186`: the second `DOWNHEAP`'s loop;
* 29 `bb192`: `heap[zz] = tmp; nNodes++; parent[n1] = parent[n2] = nNodes` and the first half
  of `ADDWEIGHTS` (`huffman.c:29-31`, `103-105`); 30 `bb218`, 31 `bb223`: `MYMAX` of the depths;
* 32 `bb228`: `weight[nNodes] = ...; parent[nNodes] = -1; nHeap++; heap[nHeap] = nNodes` and
  `UPHEAP(nHeap)` starts (`huffman.c:105-109`);
* 33 `bb242`, 34 `bb254`: `UPHEAP`'s loop; 35 `bb262`: `heap[zz] = tmp`, back to `bb84`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG

set_option linter.unusedSimpArgs false

theorem nodes17 : fn.nodes[17]? = some (.code [23, 9] [11, 35, 28, 29] node17) := rfl
theorem nodes18 : fn.nodes[18]? = some (.code [11, 28] [27] node18) := rfl
theorem nodes19 : fn.nodes[19]? = some (.code [28, 27, 12] [12] node19) := rfl
theorem nodes20 : fn.nodes[20]? = some (.code [27, 23, 22] [12] node20) := rfl
theorem nodes21 : fn.nodes[21]? = some (.code [29, 22, 12, 23] [] node21) := rfl
theorem nodes22 : fn.nodes[22]? = some (.code [12, 23, 11] [11] node22) := rfl
theorem nodes23 : fn.nodes[23]? = some (.code [11, 23, 29, 28] [13, 33, 31, 32] node23) := rfl
theorem nodes24 : fn.nodes[24]? = some (.code [13, 31] [30] node24) := rfl
theorem nodes25 : fn.nodes[25]? = some (.code [31, 30, 14] [14] node25) := rfl
theorem nodes26 : fn.nodes[26]? = some (.code [30, 23, 22] [14] node26) := rfl
theorem nodes27 : fn.nodes[27]? = some (.code [32, 22, 14, 23] [] node27) := rfl
theorem nodes28 : fn.nodes[28]? = some (.code [14, 23, 13] [13] node28) := rfl
theorem nodes29 : fn.nodes[29]? =
    some (.code [13, 23, 32, 10, 33, 24, 35, 22] [34, 36] node29) := rfl
theorem nodes30 : fn.nodes[30]? = some (.code [35, 22] [15] node30) := rfl
theorem nodes31 : fn.nodes[31]? = some (.code [33, 22] [15] node31) := rfl
theorem nodes32 : fn.nodes[32]? = some (.code [15, 36, 34, 22, 24, 31, 23] [16, 37, 38] node32) :=
  rfl
theorem nodes33 : fn.nodes[33]? = some (.code [38, 22, 16, 23] [] node33) := rfl
theorem nodes34 : fn.nodes[34]? = some (.code [16, 23] [16] node34) := rfl
theorem nodes35 : fn.nodes[35]? = some (.code [16, 23, 38, 37, 34] [9, 10] node35) := rfl

theorem shl_one_nat (zz : Nat) :
    BitVec.ofInt 32 (zz : Int) <<< BitVec.ofInt 32 1 = BitVec.ofInt 32 ((zz * 2 : Nat) : Int) := by
  rw [shl_ofInt_one]; push_cast; rfl

theorem off_four : ((0 : BitVec 64) + BitVec.ofInt 64 4).toNat = 4 * 1 := by decide
theorem off_one :
    ((0 : BitVec 64) + BitVec.signExtend 64 (BitVec.ofInt 32 1) * BitVec.ofInt 64 4).toNat =
      4 * 1 := by decide

theorem lo_byte (w : Nat) :
    BitVec.ofNat 32 w &&& BitVec.ofInt 32 255 = BitVec.ofNat 32 (w % 256) := by
  rw [c255, and_ofNat]
  have : (0xff : Nat) = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem hi_bytes (w : Nat) :
    BitVec.ofNat 32 w &&& BitVec.ofInt 32 (-256) = BitVec.ofNat 32 (w &&& 0xffffff00) := by
  rw [neg256, and_ofNat]

section
variable (env : Env)

/-- `bb86`: `n1 = heap[1]; heap[1] = heap[nHeap]; nHeap--`, then `DOWNHEAP(1)` starts: on to
`bb97` with `zz = 1`, `tmp = heap[1]`. -/
theorem step17 (st : St) (s : GlobalState) (a n : Nat) {H W P : Nat → Int} (m : Mem3 s a H W P)
    (hn1 : 1 ≤ n) (hn : n < 260) (h9 : st 9 = v32 n)
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 17 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (18, Function.update (Function.update (Function.update (Function.update st 11
        (v32 1)) 35 (v32 (H 1))) 28 (v32 (n - 1 : Nat))) 29 (v32 (H n))), s') ∧
      Mem3 s' a (Function.update H 1 (H n)) W P ∧ Same s s' a := by
  have l1 := m.h.load (j := 1) (by omega) _ off_four
  have l2 := m.h.load (j := n) hn
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  obtain ⟨s', e, m', hs⟩ := m.storeH (k := 1) (by omega) _ off_four (H n)
  have l3 := m'.h.load (j := 1) (by omega) _ off_one
  simp only [Function.update_self] at l3
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes17]
  simp only [pick_cons, pick_nil]
  rw [h9, h23]
  simp only [node17, op]; mcl_denote
  rw [m1_eq]
  simp only [saddOverflow_neg_one_nat hn1 (by omega), add_neg_one_nat n hn1, Bool.false_eq_true,
    ite_false, ptradd_val, l1, l2, e, l3, PoisonOr.value_bind, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb97`: `yy = zz << 1`; `yy > nHeap` decides between `bb138` (break) and `bb101`. -/
theorem step18 (st : St) (s : GlobalState) (zz n : Nat) (hzz : zz * 2 < 2 ^ 31)
    (hn : n < 2 ^ 31) (h11 : st 11 = v32 zz) (h28 : st 28 = v32 n) :
    (fn.step env 18 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if n < zz * 2 then 23 else 19,
        Function.update st 27 (v32 (zz * 2 : Nat))), s) := by
  rw [Fn.step_code env fn nodes18]
  simp only [pick_cons, pick_nil]
  rw [h11, h28]
  simp only [node18, op]; mcl_denote
  simp only [ge32_one, ite_false, shl_one_nat, slt_ofInt (R32.of_nat hn) (R32.of_nat hzz),
    decide_eq_true_eq, Nat.cast_lt, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_cons, write_nil, pure_run, PoisonOr.value_bind]
  split_ifs <;> rfl

/-- `bb101`: `yy < nHeap` decides between `bb103` and `bb120` (with `%.03 = yy`). -/
theorem step19 (st : St) (s : GlobalState) (yy n : Nat) (hyy : yy < 2 ^ 31) (hn : n < 2 ^ 31)
    (h28 : st 28 = v32 n) (h27 : st 27 = v32 yy) :
    (fn.step env 19 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if yy < n then 20 else 21,
        Function.update st 12 (if yy < n then st 12 else v32 yy)), s) := by
  rw [Fn.step_code env fn nodes19]
  simp only [pick_cons, pick_nil]
  rw [h28, h27]
  simp only [node19, op]; mcl_denote
  by_cases hc : yy < n
  · simp only [slt_true (x := (yy : Int)) (y := (n : Int)) (R32.of_nat hyy) (R32.of_nat hn)
      (by omega), not_true1, ite_true, ite_false, ite_eq_left hc, hvector_head_cons, hvector_tail_cons,
      getOrUB_value, write_cons, write_nil, pure_run, PoisonOr.value_bind]
    rfl
  · simp only [slt_false (x := (yy : Int)) (y := (n : Int)) (R32.of_nat hyy) (R32.of_nat hn)
      (by omega), not_false1, Bool.false_eq_true, ite_true, ite_false, ite_eq_right hc,
      hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil, pure_run,
      PoisonOr.value_bind]
    rfl

/-- `bb103`: the child with the smaller weight, the right one `yy + 1` only if strictly smaller
(`huffman.c:51-53`); on to `bb120`. -/
theorem step20 (st : St) (s : GlobalState) (a yy c1 c2 : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hyy : yy + 1 < 260) (hc1 : H (yy + 1) = (c1 : Int))
    (hc2 : H yy = (c2 : Int)) (hc1' : c1 < 516) (hc2' : c2 < 516) (hr1 : R32 (W c1))
    (hr2 : R32 (W c2)) (h27 : st 27 = v32 yy) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr))
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    (fn.step env 20 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (21, Function.update st 12
        (if W c1 < W c2 then v32 (yy + 1 : Nat) else v32 yy)), s) := by
  have l1 := m.h.load (j := yy + 1) hyy
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((yy + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hc1] at l1
  have l2 := m.w.load hc1'
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (c1 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  have l3 := m.h.load (j := yy) (by omega)
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (yy : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hc2] at l3
  have l4 := m.w.load hc2'
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (c2 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes20]
  simp only [pick_cons, pick_nil]
  rw [h27, h23, h22]
  simp only [node20, op]; mcl_denote
  simp only [saddOverflow_one_nat (i := yy) (by omega), add_one_nat, Bool.false_eq_true,
    ite_false, ptradd_val, l1, l2, l3, l4, PoisonOr.value_bind, slt_ofInt hr1 hr2,
    decide_eq_true_eq, and_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb120`: `weight[tmp] < weight[heap[yy]]` decides between `bb138` (break) and `bb132`. -/
theorem step21 (st : St) (s : GlobalState) (a tmp yy c : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (htmp : tmp < 516) (hyy : yy < 260) (hc : H yy = (c : Int))
    (hc' : c < 516) (hr1 : R32 (W tmp)) (hr2 : R32 (W c)) (h29 : st 29 = v32 tmp)
    (h12 : st 12 = v32 yy) (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr))
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    (fn.step env 21 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if W tmp < W c then 23 else 22, st), s) := by
  have l1 := m.w.load htmp
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (tmp : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  have l2 := m.h.load hyy
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (yy : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hc] at l2
  have l3 := m.w.load hc'
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (c : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes21]
  simp only [pick_cons, pick_nil]
  rw [h29, h22, h12, h23]
  simp only [node21, op]; mcl_denote
  simp only [ptradd_val, l1, l2, l3, PoisonOr.value_bind, slt_ofInt hr1 hr2, decide_eq_true_eq,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb132`: `heap[zz] = heap[yy]; zz = yy`, back to `bb97`. -/
theorem step22 (st : St) (s : GlobalState) (a yy zz : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hyy : yy < 260) (hzz : zz < 260) (h12 : st 12 = v32 yy)
    (h11 : st 11 = v32 zz) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 22 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (18, Function.update st 11 (v32 yy)), s') ∧
      Mem3 s' a (Function.update H zz (H yy)) W P ∧ Same s s' a := by
  have l1 := m.h.load hyy
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (yy : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  obtain ⟨s', e, m', hs⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (H yy)
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes22]
  simp only [pick_cons, pick_nil]
  rw [h12, h23, h11]
  simp only [node22, op]; mcl_denote
  simp only [ptradd_val, l1, e, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb138`: `heap[zz] = tmp` ends the first `DOWNHEAP`; then `n2 = heap[1]; heap[1] =
heap[nHeap]; nHeap--` and the second `DOWNHEAP(1)` starts: on to `bb151`. -/
theorem step23 (st : St) (s : GlobalState) (a zz n : Nat) (tmp : Int) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hzz : zz < 260) (hn1 : 1 ≤ n) (hn : n < 260) (h11 : st 11 = v32 zz)
    (h29 : st 29 = v32 tmp) (h28 : st 28 = v32 n)
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 23 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (24, Function.update (Function.update (Function.update (Function.update st 13
        (v32 1)) 33 (v32 (Function.update H zz tmp 1))) 31 (v32 (n - 1 : Nat)))
        32 (v32 (Function.update H zz tmp n))), s') ∧
      Mem3 s' a (Function.update (Function.update H zz tmp) 1 (Function.update H zz tmp n)) W P ∧
      Same s s' a := by
  obtain ⟨s1, e1, m1, hs1⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) tmp
  have l1 := m1.h.load (j := 1) (by omega) _ off_four
  have l2 := m1.h.load (j := n) hn
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  obtain ⟨s2, e2, m2, hs2⟩ := m1.storeH (k := 1) (by omega) _ off_four
    (Function.update H zz tmp n)
  have l3 := m2.h.load (j := 1) (by omega) _ off_one
  simp only [Function.update_self] at l3
  refine ⟨s2, ?_, m2, hs1.trans hs2⟩
  rw [Fn.step_code env fn nodes23]
  simp only [pick_cons, pick_nil]
  rw [h11, h23, h29, h28]
  simp only [node23, op]; mcl_denote
  rw [m1_eq]
  simp only [saddOverflow_neg_one_nat hn1 (by omega), add_neg_one_nat n hn1, Bool.false_eq_true,
    ite_false, ptradd_val, e1, l1, l2, e2, l3, PoisonOr.value_bind, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb151`: `yy = zz << 1`; `yy > nHeap` decides between `bb192` (break) and `bb155`. -/
theorem step24 (st : St) (s : GlobalState) (zz n : Nat) (hzz : zz * 2 < 2 ^ 31)
    (hn : n < 2 ^ 31) (h13 : st 13 = v32 zz) (h31 : st 31 = v32 n) :
    (fn.step env 24 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if n < zz * 2 then 29 else 25,
        Function.update st 30 (v32 (zz * 2 : Nat))), s) := by
  rw [Fn.step_code env fn nodes24]
  simp only [pick_cons, pick_nil]
  rw [h13, h31]
  simp only [node24, op]; mcl_denote
  simp only [ge32_one, ite_false, shl_one_nat, slt_ofInt (R32.of_nat hn) (R32.of_nat hzz),
    decide_eq_true_eq, Nat.cast_lt, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_cons, write_nil, pure_run, PoisonOr.value_bind]
  split_ifs <;> rfl

/-- `bb155`: `yy < nHeap` decides between `bb157` and `bb174` (with `%.01 = yy`). -/
theorem step25 (st : St) (s : GlobalState) (yy n : Nat) (hyy : yy < 2 ^ 31) (hn : n < 2 ^ 31)
    (h31 : st 31 = v32 n) (h30 : st 30 = v32 yy) :
    (fn.step env 25 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if yy < n then 26 else 27,
        Function.update st 14 (if yy < n then st 14 else v32 yy)), s) := by
  rw [Fn.step_code env fn nodes25]
  simp only [pick_cons, pick_nil]
  rw [h31, h30]
  simp only [node25, op]; mcl_denote
  by_cases hc : yy < n
  · simp only [slt_true (x := (yy : Int)) (y := (n : Int)) (R32.of_nat hyy) (R32.of_nat hn)
      (by omega), not_true1, ite_true, ite_false, ite_eq_left hc, hvector_head_cons, hvector_tail_cons,
      getOrUB_value, write_cons, write_nil, pure_run, PoisonOr.value_bind]
    rfl
  · simp only [slt_false (x := (yy : Int)) (y := (n : Int)) (R32.of_nat hyy) (R32.of_nat hn)
      (by omega), not_false1, Bool.false_eq_true, ite_true, ite_false, ite_eq_right hc,
      hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil, pure_run,
      PoisonOr.value_bind]
    rfl

/-- `bb157`: the child with the smaller weight; on to `bb174`. -/
theorem step26 (st : St) (s : GlobalState) (a yy c1 c2 : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hyy : yy + 1 < 260) (hc1 : H (yy + 1) = (c1 : Int))
    (hc2 : H yy = (c2 : Int)) (hc1' : c1 < 516) (hc2' : c2 < 516) (hr1 : R32 (W c1))
    (hr2 : R32 (W c2)) (h30 : st 30 = v32 yy) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr))
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    (fn.step env 26 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (27, Function.update st 14
        (if W c1 < W c2 then v32 (yy + 1 : Nat) else v32 yy)), s) := by
  have l1 := m.h.load (j := yy + 1) hyy
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((yy + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hc1] at l1
  have l2 := m.w.load hc1'
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (c1 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  have l3 := m.h.load (j := yy) (by omega)
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (yy : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hc2] at l3
  have l4 := m.w.load hc2'
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (c2 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes26]
  simp only [pick_cons, pick_nil]
  rw [h30, h23, h22]
  simp only [node26, op]; mcl_denote
  simp only [saddOverflow_one_nat (i := yy) (by omega), add_one_nat, Bool.false_eq_true,
    ite_false, ptradd_val, l1, l2, l3, l4, PoisonOr.value_bind, slt_ofInt hr1 hr2,
    decide_eq_true_eq, and_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb174`: `weight[tmp] < weight[heap[yy]]` decides between `bb192` (break) and `bb186`. -/
theorem step27 (st : St) (s : GlobalState) (a tmp yy c : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (htmp : tmp < 516) (hyy : yy < 260) (hc : H yy = (c : Int))
    (hc' : c < 516) (hr1 : R32 (W tmp)) (hr2 : R32 (W c)) (h32 : st 32 = v32 tmp)
    (h14 : st 14 = v32 yy) (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr))
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    (fn.step env 27 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if W tmp < W c then 29 else 28, st), s) := by
  have l1 := m.w.load htmp
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (tmp : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  have l2 := m.h.load hyy
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (yy : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hc] at l2
  have l3 := m.w.load hc'
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (c : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes27]
  simp only [pick_cons, pick_nil]
  rw [h32, h22, h14, h23]
  simp only [node27, op]; mcl_denote
  simp only [ptradd_val, l1, l2, l3, PoisonOr.value_bind, slt_ofInt hr1 hr2, decide_eq_true_eq,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb186`: `heap[zz] = heap[yy]; zz = yy`, back to `bb151`. -/
theorem step28 (st : St) (s : GlobalState) (a yy zz : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hyy : yy < 260) (hzz : zz < 260) (h14 : st 14 = v32 yy)
    (h13 : st 13 = v32 zz) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 28 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (24, Function.update st 13 (v32 yy)), s') ∧
      Mem3 s' a (Function.update H zz (H yy)) W P ∧ Same s s' a := by
  have l1 := m.h.load hyy
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (yy : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  obtain ⟨s', e, m', hs⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (H yy)
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes28]
  simp only [pick_cons, pick_nil]
  rw [h14, h23, h13]
  simp only [node28, op]; mcl_denote
  simp only [ptradd_val, l1, e, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

set_option maxRecDepth 100000 in
/-- `bb192`: `heap[zz] = tmp` ends the second `DOWNHEAP`; `nNodes++; parent[n1] = parent[n2] =
nNodes`; the upper bytes of `weight[n1]` and `weight[n2]` added; the depth bytes compared, on to
`bb218` or `bb223`. -/
theorem step29 (st : St) (s : GlobalState) (a zz N n1 n2 w1 w2 : Nat) (tmp : Int)
    {H W P : Nat → Int} (m : Mem3 s a H W P) (hzz : zz < 260) (hN : N + 1 < 516) (hn1 : n1 < 516)
    (hn2 : n2 < 516) (hw1 : W n1 = (w1 : Int)) (hw2 : W n2 = (w2 : Int))
    (h13 : st 13 = v32 zz) (h32 : st 32 = v32 tmp) (h10 : st 10 = v32 N)
    (h33 : st 33 = v32 n2) (h35 : st 35 = v32 n1)
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr))
    (h24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr))
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 29 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if w2 % 256 < w1 % 256 then 30 else 31,
        Function.update (Function.update st 34 (v32 (N + 1 : Nat))) 36
          (.value (BitVec.ofNat 32 ((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00))))), s') ∧
      Mem3 s' a (Function.update H zz tmp) W
        (Function.update (Function.update P n2 (N + 1 : Nat)) n1 (N + 1 : Nat)) ∧
      Same s s' a := by
  obtain ⟨s1, e1, m1, hs1⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) tmp
  obtain ⟨s2, e2, m2, hs2⟩ := m1.storeP hn2
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n2 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) ((N + 1 : Nat) : Int)
  obtain ⟨s3, e3, m3, hs3⟩ := m2.storeP hn1
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n1 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) ((N + 1 : Nat) : Int)
  have l1 := m3.w.load hn1
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n1 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  have l2 := m3.w.load hn2
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n2 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hw1, ofInt_nat w1] at l1
  rw [hw2, ofInt_nat w2] at l2
  refine ⟨s3, ?_, m3, hs1.trans (hs2.trans hs3)⟩
  rw [Fn.step_code env fn nodes29]
  simp only [pick_cons, pick_nil]
  rw [h13, h23, h32, h10, h33, h24, h35, h22]
  simp only [node29, op]; mcl_denote
  simp only [saddOverflow_one_nat (i := N) (by omega), add_one_nat, Bool.false_eq_true,
    ite_false, ptradd_val, e1, e2, e3, l1, l2, PoisonOr.value_bind, hi_bytes, lo_byte, add_ofNat,
    ← ofInt_nat (w1 % 256), ← ofInt_nat (w2 % 256),
    slt_ofInt (R32.of_nat (n := w2 % 256) (by omega)) (R32.of_nat (n := w1 % 256) (by omega)),
    decide_eq_true_eq, Nat.cast_lt, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_cons, write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb218`: `MYMAX` takes the depth of `n1`; on to `bb228`. -/
theorem step30 (st : St) (s : GlobalState) (a n1 w1 : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hn1 : n1 < 516) (hw1 : W n1 = (w1 : Int)) (h35 : st 35 = v32 n1)
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    (fn.step env 30 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (32, Function.update st 15 (.value (BitVec.ofNat 32 (w1 % 256)))), s) := by
  have l1 := m.w.load hn1
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n1 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hw1, ofInt_nat w1] at l1
  rw [Fn.step_code env fn nodes30]
  simp only [pick_cons, pick_nil]
  rw [h35, h22]
  simp only [node30, op]; mcl_denote
  simp only [ptradd_val, l1, PoisonOr.value_bind, lo_byte, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb223`: `MYMAX` takes the depth of `n2`; on to `bb228`. -/
theorem step31 (st : St) (s : GlobalState) (a n2 w2 : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hn2 : n2 < 516) (hw2 : W n2 = (w2 : Int)) (h33 : st 33 = v32 n2)
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    (fn.step env 31 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (32, Function.update st 15 (.value (BitVec.ofNat 32 (w2 % 256)))), s) := by
  have l1 := m.w.load hn2
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (n2 : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hw2, ofInt_nat w2] at l1
  rw [Fn.step_code env fn nodes31]
  simp only [pick_cons, pick_nil]
  rw [h33, h22]
  simp only [node31, op]; mcl_denote
  simp only [ptradd_val, l1, PoisonOr.value_bind, lo_byte, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb228`: `weight[nNodes] = sum | (1 + depth); parent[nNodes] = -1; nHeap++; heap[nHeap] =
nNodes`, then `UPHEAP(nHeap)` starts: on to `bb242` with `zz = nHeap`, `tmp = nNodes`. -/
theorem step32 (st : St) (s : GlobalState) (a d A N n : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hd : d < 256) (hN : N + 1 < 516) (hn : n + 1 < 260)
    (h15 : st 15 = (PoisonOr.value (BitVec.ofNat 32 d) : LLVM.IntW 32))
    (h36 : st 36 = (PoisonOr.value (BitVec.ofNat 32 A) : LLVM.IntW 32))
    (h34 : st 34 = v32 (N + 1 : Nat)) (h31 : st 31 = v32 n)
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr))
    (h24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr))
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 32 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (33, Function.update (Function.update (Function.update st 16
        (v32 (n + 1 : Nat))) 37 (v32 (n + 1 : Nat))) 38 (v32 (N + 1 : Nat))), s') ∧
      Mem3 s' a (Function.update H (n + 1) (N + 1 : Nat))
        (Function.update W (N + 1) ((A ||| (1 + d) : Nat) : Int))
        (Function.update P (N + 1) (-1)) ∧ Same s s' a := by
  obtain ⟨s1, e1, m1, hs1⟩ := m.storeW hN
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((N + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) ((A ||| (1 + d) : Nat) : Int)
  obtain ⟨s2, e2, m2, hs2⟩ := m1.storeP hN
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((N + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (-1)
  obtain ⟨s3, e3, m3, hs3⟩ := m2.storeH hn
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((n + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) ((N + 1 : Nat) : Int)
  have l4 := m3.h.load hn
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((n + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  simp only [Function.update_self] at l4
  rw [ofInt_nat (A ||| (1 + d))] at e1
  refine ⟨s3, ?_, m3, hs1.trans (hs2.trans hs3)⟩
  rw [Fn.step_code env fn nodes32]
  simp only [pick_cons, pick_nil]
  rw [h15, h36, h34, h22, h24, h31, h23]
  simp only [node32, op]; mcl_denote
  rw [m1_eq]
  simp only [← ofInt_nat d, saddOverflow_one_nat' (i := d) (by omega), one_add_nat,
    saddOverflow_one_nat (i := n) (by omega), add_one_nat, Bool.false_eq_true, ite_false,
    ofInt_nat (1 + d), or_ofNat, ptradd_val, e1, e2, e3, l4, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb242`, the test of `UPHEAP`'s loop: `weight[tmp] < weight[heap[zz >> 1]]` decides between
`bb254` and `bb262`. -/
theorem step33 (st : St) (s : GlobalState) (a tmp zz h : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (htmp : tmp < 516) (hzz : zz / 2 < 260) (hz31 : zz < 2 ^ 31)
    (hh : H (zz / 2) = (h : Int)) (hh516 : h < 516) (hr1 : R32 (W tmp)) (hr2 : R32 (W h))
    (h38 : st 38 = v32 tmp) (h16 : st 16 = v32 zz)
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr))
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    (fn.step env 33 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if W tmp < W h then 34 else 35, st), s) := by
  have l1 := m.w.load htmp
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (tmp : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  have l2 := m.h.load hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((zz / 2 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [hh] at l2
  have l3 := m.w.load hh516
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (h : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  rw [Fn.step_code env fn nodes33]
  simp only [pick_cons, pick_nil]
  rw [h38, h16, h22, h23]
  simp only [node33, op]; mcl_denote
  simp only [ge32_one, ite_false, ashr_one zz hz31, ptradd_val, l1, l2, l3, PoisonOr.value_bind,
    slt_ofInt hr1 hr2, decide_eq_true_eq, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb254`: `heap[zz] = heap[zz >> 1]; zz >>= 1`, back to `bb242`. -/
theorem step34 (st : St) (s : GlobalState) (a zz : Nat) {H W P : Nat → Int} (m : Mem3 s a H W P)
    (hzz : zz < 260) (h16 : st 16 = v32 zz) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 34 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (33, Function.update st 16 (v32 (zz / 2 : Nat))), s') ∧
      Mem3 s' a (Function.update H zz (H (zz / 2))) W P ∧ Same s s' a := by
  have l1 := m.h.load (j := zz / 2) (by omega)
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((zz / 2 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  obtain ⟨s', e, m', hs⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (H (zz / 2))
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes34]
  simp only [pick_cons, pick_nil]
  rw [h16, h23]
  simp only [node34, op]; mcl_denote
  simp only [ge32_one, ite_false, ashr_one zz (by omega), ptradd_val, l1, e, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb262`: `heap[zz] = tmp` ends `UPHEAP`; back to `bb84` with `nHeap`, `nNodes`. -/
theorem step35 (st : St) (s : GlobalState) (a zz : Nat) (tmp : Int) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hzz : zz < 260) (h16 : st 16 = v32 zz) (h38 : st 38 = v32 tmp)
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 35 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (16, Function.update (Function.update st 9 (st 37)) 10 (st 34)), s') ∧
      Mem3 s' a (Function.update H zz tmp) W P ∧ Same s s' a := by
  obtain ⟨s', e, m', hs⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) tmp
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes35]
  simp only [pick_cons, pick_nil]
  rw [h16, h23, h38]
  simp only [node35, op]; mcl_denote
  simp only [ptradd_val, e, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

end

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

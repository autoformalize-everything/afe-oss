import BZ2_hbMakeCodeLengths.Arith

/-!
# `BZ2_hbMakeCodeLengths`: one step of nodes 0 to 16

Lemmas about `Fn.step` on `Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths.fn` (`Program.lean`, imported
from `ir.ll`, `huffman.c:63-148`): for each node, what one step does when the slots it reads hold
known values. Slots 0 to 3 are the arguments `len`, `freq`, `alphaSize`, `maxLen`; slots 23, 22
and 24 hold the local arrays `heap`, `weight`, `parent` (`Arr.lean`, blocks `a`, `a + 1`,
`a + 2`). The nodes here (`ir.ll`):
* 0 `bb`: the three `alloca`s (`ir.ll:7-9`);
* 1 `bb19` to 4 `bb31`: `for (i = 0; i < alphaSize; i++) weight[i+1] = (freq[i] == 0 ? 1 :
  freq[i]) << 8` (`huffman.c:79-80`);
* 5 `bb40`: `heap[0] = 0; weight[0] = 0; parent[0] = -2` (`huffman.c:84-89`);
* 6 `bb44` to 10 `bb75`: the loop putting the leaves in the heap, with `UPHEAP`
  (`huffman.c:91-96`; 8 `bb55` and 9 `bb67` are `UPHEAP`'s loop, `huffman.c:37-40`);
* 11 `bb80`: `AssertH ( nHeap < (BZ_MAX_ALPHA_SIZE+2), 2001 )` (`huffman.c:98`), on to 15 `bb83`
  when it holds (12 to 14 call `BZ2_bz__AssertH__fail`, never reached here);
* 15 `bb83`, 16 `bb84`: the head of the merge loop `while (nHeap > 1)` (`huffman.c:100`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG

set_option linter.unusedSimpArgs false

/-- The slots of `fn`. -/
abbrev St := State fn.tys

/-- The local arrays' pointers, for `a` the allocator's next id on entry. -/
abbrev hP (a : Nat) : Pointer := ⟨⟨a⟩, 0⟩
abbrev wP (a : Nat) : Pointer := ⟨⟨a + 1⟩, 0⟩
abbrev pP (a : Nat) : Pointer := ⟨⟨a + 2⟩, 0⟩

theorem nodes0 : fn.nodes[0]? = some (.code [] [4, 23, 22, 24] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some (.code [2, 4] [] node1) := rfl
theorem nodes2 : fn.nodes[2]? = some (.code [4, 1, 5] [5] node2) := rfl
theorem nodes3 : fn.nodes[3]? = some (.code [4, 1] [5] node3) := rfl
theorem nodes4 : fn.nodes[4]? = some (.code [5, 4, 22] [4] node4) := rfl
theorem nodes5 : fn.nodes[5]? = some (.code [23, 22, 24] [6, 7] node5) := rfl
theorem nodes6 : fn.nodes[6]? = some (.code [2, 6] [] node6) := rfl
theorem nodes7 : fn.nodes[7]? = some (.code [6, 24, 7, 23] [8, 25, 26] node7) := rfl
theorem nodes8 : fn.nodes[8]? = some (.code [26, 22, 8, 23] [] node8) := rfl
theorem nodes9 : fn.nodes[9]? = some (.code [8, 23] [8] node9) := rfl
theorem nodes10 : fn.nodes[10]? = some (.code [8, 23, 26, 6, 25] [6, 7] node10) := rfl
theorem nodes11 : fn.nodes[11]? = some (.code [7] [] node11) := rfl
theorem nodes15 : fn.nodes[15]? = some (.code [7, 2] [9, 10] node15) := rfl
theorem nodes16 : fn.nodes[16]? = some (.code [9] [] node16) := rfl

theorem pure_run {α : Type} (v : α) (s : GlobalState) :
    (pure v : StateT GlobalState PoisonOr α) s = .value (v, s) := rfl

theorem m1_eq : (-1#32 : BitVec 32) = BitVec.ofInt 32 (-1) := by decide

section
variable (env : Env)

/-- `bb`: the three `alloca`s; on to `bb19` with `i = 0`. -/
theorem step0 (st : St) (s : GlobalState) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update (Function.update (Function.update (Function.update st 4
        (v32 0)) 23 (.value (hP s.alloc.nextFreeBlock))) 22 (.value (wP s.alloc.nextFreeBlock)))
        24 (.value (pP s.alloc.nextFreeBlock))), alloc3 s) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_nil]
  simp only [node0, op]; mcl_denote
  simp only [alloca_run, PoisonOr.value_bind, allocState_next, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb19`: `i < alphaSize`, on to `bb21`. -/
theorem step1_lt (st : St) (s : GlobalState) (al i : Nat) (hal : al < 2 ^ 31)
    (h2 : st 2 = v32 al) (h4 : st 4 = v32 i) (hlt : i < al) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s = .value (.inl (2, st), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h2, h4]
  simp only [node1, op]; mcl_denote
  simp only [slt_true (x := (i : Int)) (y := (al : Int)) (R32.of_nat (by omega)) (R32.of_nat hal)
    (by omega), ite_true, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb19`: `i >= alphaSize`, on to `bb40`. -/
theorem step1_ge (st : St) (s : GlobalState) (al i : Nat) (hal : al < 2 ^ 31) (hi : i < 2 ^ 31)
    (h2 : st 2 = v32 al) (h4 : st 4 = v32 i) (hge : al ≤ i) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s = .value (.inl (5, st), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h2, h4]
  simp only [node1, op]; mcl_denote
  simp only [slt_false (x := (i : Int)) (y := (al : Int)) (R32.of_nat hi) (R32.of_nat hal)
    (by omega), Bool.false_eq_true, ite_false, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_nil]
  rfl

/-- `bb21`: `freq[i] == 0`, on to `bb31` with `%i32 = 1`. -/
theorem step2_zero (st : St) (s : GlobalState) (i : Nat) (fr : Pointer) (hi : i < 2 ^ 31)
    (h4 : st 4 = v32 i) (h1 : st 1 = (PoisonOr.value fr : SLLVM.Ptr))
    (h64 : fr.offset.toNat + 4 * i < 2 ^ 64)
    (hb : Bits s fr.id (8 * (fr.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 0)) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (4, Function.update st 5 (v32 1)), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h4, h1]
  simp only [node2, op]; mcl_denote
  have hl := load_at s fr.id (fr.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) *
    BitVec.ofInt 64 4) (fr.offset.toNat + 4 * i) 32 _ (offset_word _ _ hi h64) hb
  simp only [ptradd_val, hl, PoisonOr.value_bind, ite_true, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb21`: `freq[i] != 0`, on to `bb27`. -/
theorem step2_pos (st : St) (s : GlobalState) (i x : Nat) (fr : Pointer) (hi : i < 2 ^ 31)
    (hx : x < 2 ^ 31) (hx0 : x ≠ 0)
    (h4 : st 4 = v32 i) (h1 : st 1 = (PoisonOr.value fr : SLLVM.Ptr))
    (h64 : fr.offset.toNat + 4 * i < 2 ^ 64)
    (hb : Bits s fr.id (8 * (fr.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 (x : Int))) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (3, Function.update st 5 (st 5)), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h4, h1]
  simp only [node2, op]; mcl_denote
  have hl := load_at s fr.id (fr.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) *
    BitVec.ofInt 64 4) (fr.offset.toNat + 4 * i) 32 _ (offset_word _ _ hi h64) hb
  have hne : BitVec.ofInt 32 (x : Int) ≠ BitVec.ofInt 32 0 := by
    intro e
    have := (ofInt_eq_ofInt_iff (R32.of_nat hx) ⟨by decide, by decide⟩).1 e
    omega
  simp only [ptradd_val, hl, PoisonOr.value_bind, hne, ite_false, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb27`: `%i30 = freq[i]`, on to `bb31` with `%i32 = freq[i]`. -/
theorem step3 (st : St) (s : GlobalState) (i : Nat) (x : Int) (fr : Pointer) (hi : i < 2 ^ 31)
    (h4 : st 4 = v32 i) (h1 : st 1 = (PoisonOr.value fr : SLLVM.Ptr))
    (h64 : fr.offset.toNat + 4 * i < 2 ^ 64)
    (hb : Bits s fr.id (8 * (fr.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 x)) :
    (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (4, Function.update st 5 (v32 x)), s) := by
  rw [Fn.step_code env fn nodes3]
  simp only [pick_cons, pick_nil]
  rw [h4, h1]
  simp only [node3, op]; mcl_denote
  have hl := load_at s fr.id (fr.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) *
    BitVec.ofInt 64 4) (fr.offset.toNat + 4 * i) 32 _ (offset_word _ _ hi h64) hb
  simp only [ptradd_val, hl, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb31`: `weight[i+1] = %i32 << 8; i++`, back to `bb19`. -/
theorem step4 (st : St) (s : GlobalState) (a i : Nat) (c : Int) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hi : i + 1 < 516) (h5 : st 5 = v32 c) (h4 : st 4 = v32 i)
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 4 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update st 4 (v32 (i + 1 : Nat))), s') ∧
      Mem3 s' a H (Function.update W (i + 1) (c * 256)) P ∧ Same s s' a := by
  obtain ⟨s', e, m', hs⟩ := m.storeW hi
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((i + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (c * 256)
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes4]
  simp only [pick_cons, pick_nil]
  rw [h4, h5, h22]
  simp only [node4, op]; mcl_denote
  simp only [saddOverflow_one_nat (i := i) (by omega), add_one_nat, Bool.false_eq_true,
    ite_false, ge32_eight, shl_eight, ptradd_val, e, PoisonOr.value_bind, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb40`: `heap[0] = 0; weight[0] = 0; parent[0] = -2`, on to `bb44` with `i = 1`,
`nHeap = 0`. -/
theorem step5 (st : St) (s : GlobalState) (a : Nat) {H W P : Nat → Int} (m : Mem3 s a H W P)
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr))
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr))
    (h24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 5 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (6, Function.update (Function.update st 6 (v32 1)) 7 (v32 0)), s') ∧
      Mem3 s' a (Function.update H 0 0) (Function.update W 0 0) (Function.update P 0 (-2)) ∧
      Same s s' a := by
  obtain ⟨s1, e1, m1, hs1⟩ := m.storeH (k := 0) (by omega) 0 rfl 0
  obtain ⟨s2, e2, m2, hs2⟩ := m1.storeW (k := 0) (by omega) 0 rfl 0
  obtain ⟨s3, e3, m3, hs3⟩ := m2.storeP (k := 0) (by omega) 0 rfl (-2)
  refine ⟨s3, ?_, m3, hs1.trans (hs2.trans hs3)⟩
  rw [Fn.step_code env fn nodes5]
  simp only [pick_cons, pick_nil]
  rw [h23, h22, h24]
  simp only [node5, op]; mcl_denote
  simp only [e1, e2, e3, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb44`: `i <= alphaSize` decides between `bb46` and `bb80`. -/
theorem step6 (st : St) (s : GlobalState) (al i : Nat) (hal : al < 2 ^ 31) (hi : i < 2 ^ 31)
    (h2 : st 2 = v32 al) (h6 : st 6 = v32 i) :
    (fn.step env 6 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if i ≤ al then 7 else 11, st), s) := by
  rw [Fn.step_code env fn nodes6]
  simp only [pick_cons, pick_nil]
  rw [h2, h6]
  simp only [node6, op]; mcl_denote
  simp only [sle_ofInt (R32.of_nat hi) (R32.of_nat hal), decide_eq_true_eq, Nat.cast_le,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, pure_run,
    PoisonOr.value_bind]
  split_ifs <;> rfl

/-- `bb46`: `parent[i] = -1; nHeap++; heap[nHeap] = i`, then `UPHEAP(nHeap)` starts: on to
`bb55` with `zz = nHeap`, `tmp = heap[zz] = i`. -/
theorem step7 (st : St) (s : GlobalState) (a i n : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hi : i < 516) (hn : n + 1 < 260) (h6 : st 6 = v32 i)
    (h7 : st 7 = v32 n) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr))
    (h24 : st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 7 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (8, Function.update (Function.update (Function.update st 8
        (v32 (n + 1 : Nat))) 25 (v32 (n + 1 : Nat))) 26 (v32 i)), s') ∧
      Mem3 s' a (Function.update H (n + 1) i) W (Function.update P i (-1)) ∧ Same s s' a := by
  obtain ⟨s1, e1, m1, hs1⟩ := m.storeP hi
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (-1)
  obtain ⟨s2, e2, m2, hs2⟩ := m1.storeH hn
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((n + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (i : Int)
  have l3 := m2.h.load hn
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((n + 1 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  simp only [Function.update_self] at l3
  refine ⟨s2, ?_, m2, hs1.trans hs2⟩
  rw [Fn.step_code env fn nodes7]
  simp only [pick_cons, pick_nil]
  rw [h6, h7, h23, h24]
  simp only [node7, op]; mcl_denote
  rw [m1_eq]
  simp only [saddOverflow_one_nat (i := n) (by omega), add_one_nat, Bool.false_eq_true,
    ite_false, ptradd_val, e1, e2, l3, PoisonOr.value_bind, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb55`, the test of `UPHEAP`'s loop: `weight[tmp] < weight[heap[zz >> 1]]` decides between
`bb67` and `bb75`. -/
theorem step8 (st : St) (s : GlobalState) (a tmp zz h : Nat) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (htmp : tmp < 516) (hzz : zz / 2 < 260) (hz31 : zz < 2 ^ 31)
    (hh : H (zz / 2) = (h : Int)) (hh516 : h < 516) (hr1 : R32 (W tmp)) (hr2 : R32 (W h))
    (h26 : st 26 = v32 tmp) (h8 : st 8 = v32 zz)
    (h22 : st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr))
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    (fn.step env 8 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if W tmp < W h then 9 else 10, st), s) := by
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
  rw [Fn.step_code env fn nodes8]
  simp only [pick_cons, pick_nil]
  rw [h26, h8, h22, h23]
  simp only [node8, op]; mcl_denote
  simp only [ge32_one, ite_false, ashr_one zz hz31, ptradd_val, l1, l2, l3, PoisonOr.value_bind,
    slt_ofInt hr1 hr2, decide_eq_true_eq, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_nil, pure_run]
  split_ifs <;> rfl

/-- `bb67`: `heap[zz] = heap[zz >> 1]; zz >>= 1`, back to `bb55`. -/
theorem step9 (st : St) (s : GlobalState) (a zz : Nat) {H W P : Nat → Int} (m : Mem3 s a H W P)
    (hzz : zz < 260) (h8 : st 8 = v32 zz) (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 9 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (8, Function.update st 8 (v32 (zz / 2 : Nat))), s') ∧
      Mem3 s' a (Function.update H zz (H (zz / 2))) W P ∧ Same s s' a := by
  have l1 := m.h.load (j := zz / 2) (by omega)
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 ((zz / 2 : Nat) : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega))
  obtain ⟨s', e, m', hs⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) (H (zz / 2))
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes9]
  simp only [pick_cons, pick_nil]
  rw [h8, h23]
  simp only [node9, op]; mcl_denote
  simp only [ge32_one, ite_false, ashr_one zz (by omega), ptradd_val, l1, e, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb75`: `heap[zz] = tmp` (the end of `UPHEAP`), `i++`, back to `bb44` with `nHeap`. -/
theorem step10 (st : St) (s : GlobalState) (a zz i : Nat) (tmp : Int) {H W P : Nat → Int}
    (m : Mem3 s a H W P) (hzz : zz < 260) (hi : i + 1 < 2 ^ 31) (h8 : st 8 = v32 zz)
    (h26 : st 26 = v32 tmp) (h6 : st 6 = v32 i)
    (h23 : st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr)) :
    ∃ s', (fn.step env 10 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (6, Function.update (Function.update st 6 (v32 (i + 1 : Nat))) 7 (st 25)), s') ∧
      Mem3 s' a (Function.update H zz tmp) W P ∧ Same s s' a := by
  obtain ⟨s', e, m', hs⟩ := m.storeH hzz
    (0 + BitVec.signExtend 64 (BitVec.ofInt 32 (zz : Int)) * BitVec.ofInt 64 4)
    (off_word _ (by omega)) tmp
  refine ⟨s', ?_, m', hs⟩
  rw [Fn.step_code env fn nodes10]
  simp only [pick_cons, pick_nil]
  rw [h8, h23, h26, h6]
  simp only [node10, op]; mcl_denote
  simp only [saddOverflow_one_nat (i := i) (by omega), add_one_nat, Bool.false_eq_true,
    ite_false, ptradd_val, e, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb80`: the assertion `nHeap < 260` (`huffman.c:98`) holds: on to `bb83`. -/
theorem step11 (st : St) (s : GlobalState) (n : Nat) (hn : n < 260) (h7 : st 7 = v32 n) :
    (fn.step env 11 st : StateT GlobalState PoisonOr _) s = .value (.inl (15, st), s) := by
  rw [Fn.step_code env fn nodes11]
  simp only [pick_cons, pick_nil]
  rw [h7]
  simp only [node11, op]; mcl_denote
  simp only [slt_true (R32.of_nat (by omega)) (R32.of_lt (by decide) (by decide)) (by omega :
      ((n : Nat) : Int) < 260), ite_true, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_nil]
  rfl

/-- `bb83`: on to `bb84` with `%.1 = nHeap`, `%.04 = nNodes = alphaSize`. -/
theorem step15 (st : St) (s : GlobalState) :
    (fn.step env 15 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (16, Function.update (Function.update st 9 (st 7)) 10 (st 2)), s) := by
  rw [Fn.step_code env fn nodes15]
  simp only [pick_cons, pick_nil]
  simp only [node15, op]; mcl_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb84`: `nHeap > 1` decides between `bb86` and `bb265`. -/
theorem step16 (st : St) (s : GlobalState) (n : Nat) (hn : n < 2 ^ 31) (h9 : st 9 = v32 n) :
    (fn.step env 16 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if 1 < n then 17 else 36, st), s) := by
  rw [Fn.step_code env fn nodes16]
  simp only [pick_cons, pick_nil]
  rw [h9]
  simp only [node16, op]; mcl_denote
  simp only [slt_ofInt (x := 1) (y := (n : Int)) (R32.of_lt (by decide) (by decide))
    (R32.of_nat hn), decide_eq_true_eq, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_nil, pure_run, PoisonOr.value_bind]
  by_cases h1 : 1 < n
  · rw [ite_eq_left (by omega : (1 : Int) < (n : Int)), ite_eq_left h1]; rfl
  · rw [ite_eq_right (by omega : ¬ (1 : Int) < (n : Int)), ite_eq_right h1]; rfl

end

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

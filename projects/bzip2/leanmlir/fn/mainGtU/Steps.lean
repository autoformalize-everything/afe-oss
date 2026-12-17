import mainGtU.Basic

/-!
# `mainGtU`: one step of each node of the imported program

Lemmas about `Fn.step` on `Bzip2LeanMLIR.Fn.mainGtU.fn` (`Program.lean`, imported from `ir.ll`,
`blocksort.c:345-469`): for each of the 60 nodes, what one step does when the slots and the memory
it reads hold known values. The run (`Run.lean`) is proved from these, never from the nodes' code.

Slots 0 to 5 are the arguments `i1`, `i2`, `block`, `quadrant`, `nblock` and `budget`; no node
writes them. The nodes are the IR's basic blocks (`ir.ll`), of six kinds:
* a comparison of `block[i1]` and `block[i2]` (`c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`):
  nodes 0 and 25 read the places in their slots, nodes `2 t` (`t = 1..11`) and `25 + 4 u`
  (`u = 1..7`) first do the `i1++; i2++` before them and write the new places; each goes on to
  the node after it if the bytes differ, two nodes on if they are equal;
* a `return (c1 > c2)` (nodes `2 t + 1`, `26 + 4 u`): the byte to return in slot 9, on to node 58;
* a comparison of `quadrant[i1]` and `quadrant[i2]` (nodes `27 + 4 u`), and its
  `return (s1 > s2)` (nodes `28 + 4 u`);
* node 24: the last `i1++; i2++` of the first twelve comparisons and `k = nblock + 8`
  (`blocksort.c:406-408`), into the loop's phis (slots 8, 7 and 6);
* node 57: the end of a round (`blocksort.c:458-466`): the places on by one and brought back below
  `nblock`, `k -= 8`, `(*budget)--`, and back to node 25 if `k >= 0`, else out with `False`;
* node 58 (`bb513`, the return's phi, slot 9, into slot 102) and node 59 (`ret`).

`tools/import_c.py` writes a branch as a `select` of the two node numbers, so a step lemma's next
node is an `if` on the bytes (or quadrant values) being equal.
-/

namespace Bzip2LeanMLIR.Fn.mainGtU

open LeanMLIR Bzip2LeanMLIR.CFG

section
variable (env : Env)

/-- Node 0: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)` (`blocksort.c:360-361`), the first
comparison. -/
theorem step0 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 0 = v32 i) (hJ : st 1 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i < B.size) (hj : j < B.size) (hi' : i < 2 ^ 32) (hj' : j < 2 ^ 32)
    (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! i = B.get! j then 2 else 1,
        write st [10, 11] ((show LLVM.IntW 8 from .value (B.get! i).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! j).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[0]? = some (.code [0, 2, 1] [10, 11] node0) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node0, op]; gtu_denote
  simp only [load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! i = B.get! j <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 1: `return (c1 > c2);` (`blocksort.c:361`) of comparison 1 of the first twelve. -/
theorem step1 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 10 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 11 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[1]? = some (.code [10, 11] [9] node1) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node1, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 2: `i1++; i2++;` (`blocksort.c:362`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:364-365`), comparison 2 of the first twelve. -/
theorem step2 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 0 = v32 i) (hJ : st 1 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 4 else 3,
        write st [12, 13, 14, 15] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[2]? = some (.code [0, 1, 2] [12, 13, 14, 15] node2) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node2, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 3: `return (c1 > c2);` (`blocksort.c:365`) of comparison 2 of the first twelve. -/
theorem step3 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 14 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 15 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[3]? = some (.code [14, 15] [9] node3) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node3, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 4: `i1++; i2++;` (`blocksort.c:366`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:368-369`), comparison 3 of the first twelve. -/
theorem step4 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 12 = v32 i) (hJ : st 13 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 4 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 6 else 5,
        write st [16, 17, 18, 19] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[4]? = some (.code [12, 13, 2] [16, 17, 18, 19] node4) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node4, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 5: `return (c1 > c2);` (`blocksort.c:369`) of comparison 3 of the first twelve. -/
theorem step5 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 18 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 19 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 5 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[5]? = some (.code [18, 19] [9] node5) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node5, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 6: `i1++; i2++;` (`blocksort.c:370`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:372-373`), comparison 4 of the first twelve. -/
theorem step6 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 16 = v32 i) (hJ : st 17 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 6 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 8 else 7,
        write st [20, 21, 22, 23] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[6]? = some (.code [16, 17, 2] [20, 21, 22, 23] node6) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node6, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 7: `return (c1 > c2);` (`blocksort.c:373`) of comparison 4 of the first twelve. -/
theorem step7 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 22 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 23 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 7 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[7]? = some (.code [22, 23] [9] node7) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node7, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 8: `i1++; i2++;` (`blocksort.c:374`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:376-377`), comparison 5 of the first twelve. -/
theorem step8 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 20 = v32 i) (hJ : st 21 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 8 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 10 else 9,
        write st [24, 25, 26, 27] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[8]? = some (.code [20, 21, 2] [24, 25, 26, 27] node8) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node8, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 9: `return (c1 > c2);` (`blocksort.c:377`) of comparison 5 of the first twelve. -/
theorem step9 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 26 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 27 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 9 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[9]? = some (.code [26, 27] [9] node9) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node9, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 10: `i1++; i2++;` (`blocksort.c:378`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:380-381`), comparison 6 of the first twelve. -/
theorem step10 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 24 = v32 i) (hJ : st 25 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 10 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 12 else 11,
        write st [28, 29, 30, 31] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[10]? = some (.code [24, 25, 2] [28, 29, 30, 31] node10) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node10, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 11: `return (c1 > c2);` (`blocksort.c:381`) of comparison 6 of the first twelve. -/
theorem step11 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 30 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 31 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 11 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[11]? = some (.code [30, 31] [9] node11) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node11, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 12: `i1++; i2++;` (`blocksort.c:382`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:384-385`), comparison 7 of the first twelve. -/
theorem step12 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 28 = v32 i) (hJ : st 29 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 12 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 14 else 13,
        write st [32, 33, 34, 35] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[12]? = some (.code [28, 29, 2] [32, 33, 34, 35] node12) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node12, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 13: `return (c1 > c2);` (`blocksort.c:385`) of comparison 7 of the first twelve. -/
theorem step13 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 34 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 35 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 13 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[13]? = some (.code [34, 35] [9] node13) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node13, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 14: `i1++; i2++;` (`blocksort.c:386`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:388-389`), comparison 8 of the first twelve. -/
theorem step14 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 32 = v32 i) (hJ : st 33 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 14 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 16 else 15,
        write st [36, 37, 38, 39] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[14]? = some (.code [32, 33, 2] [36, 37, 38, 39] node14) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node14, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 15: `return (c1 > c2);` (`blocksort.c:389`) of comparison 8 of the first twelve. -/
theorem step15 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 38 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 39 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 15 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[15]? = some (.code [38, 39] [9] node15) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node15, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 16: `i1++; i2++;` (`blocksort.c:390`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:392-393`), comparison 9 of the first twelve. -/
theorem step16 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 36 = v32 i) (hJ : st 37 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 16 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 18 else 17,
        write st [40, 41, 42, 43] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[16]? = some (.code [36, 37, 2] [40, 41, 42, 43] node16) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node16, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 17: `return (c1 > c2);` (`blocksort.c:393`) of comparison 9 of the first twelve. -/
theorem step17 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 42 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 43 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 17 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[17]? = some (.code [42, 43] [9] node17) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node17, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 18: `i1++; i2++;` (`blocksort.c:394`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:396-397`), comparison 10 of the first twelve. -/
theorem step18 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 40 = v32 i) (hJ : st 41 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 18 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 20 else 19,
        write st [44, 45, 46, 47] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[18]? = some (.code [40, 41, 2] [44, 45, 46, 47] node18) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node18, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 19: `return (c1 > c2);` (`blocksort.c:397`) of comparison 10 of the first twelve. -/
theorem step19 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 46 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 47 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 19 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[19]? = some (.code [46, 47] [9] node19) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node19, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 20: `i1++; i2++;` (`blocksort.c:398`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:400-401`), comparison 11 of the first twelve. -/
theorem step20 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 44 = v32 i) (hJ : st 45 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 20 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 22 else 21,
        write st [48, 49, 50, 51] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[20]? = some (.code [44, 45, 2] [48, 49, 50, 51] node20) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node20, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 21: `return (c1 > c2);` (`blocksort.c:401`) of comparison 11 of the first twelve. -/
theorem step21 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 50 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 51 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 21 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[21]? = some (.code [50, 51] [9] node21) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node21, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 22: `i1++; i2++;` (`blocksort.c:402`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:404-405`), comparison 12 of the first twelve. -/
theorem step22 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 48 = v32 i) (hJ : st 49 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 22 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 24 else 23,
        write st [52, 53, 54, 55] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[22]? = some (.code [48, 49, 2] [52, 53, 54, 55] node22) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node22, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 23: `return (c1 > c2);` (`blocksort.c:405`) of comparison 12 of the first twelve. -/
theorem step23 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 54 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 55 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 23 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[23]? = some (.code [54, 55] [9] node23) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node23, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 24: the last `i1++; i2++;` of the first twelve comparisons (`blocksort.c:406`) and
`k = nblock + 8;` (`blocksort.c:408`), into the phis of `bb226` (slots 6, 7 and 8: `k`, `i2`,
`i1`). -/
theorem step24 (st : St) (s : GlobalState) (i j n : Nat)
    (hI : st 52 = v32 i) (hJ : st 53 = v32 j) (hN : st 4 = v32 n) :
    (fn.step env 24 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (25, write st [6, 7, 8] ((show LLVM.IntW 32 from v32 (n + 8)) ::ₕ
        (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
        (show LLVM.IntW 32 from v32 (i + 1)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[24]? = some (.code [52, 53, 4] [6, 7, 8] node24) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hN]
  simp only [node24, op]; gtu_denote
  simp only [add_one32, add_eight32, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 25: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)` (`blocksort.c:412-413`), the first
comparison of a round. -/
theorem step25 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 8 = v32 i) (hJ : st 7 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i < B.size) (hj : j < B.size) (hi' : i < 2 ^ 32) (hj' : j < 2 ^ 32)
    (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 25 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! i = B.get! j then 27 else 26,
        write st [56, 57] ((show LLVM.IntW 8 from .value (B.get! i).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! j).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[25]? = some (.code [8, 2, 7] [56, 57] node25) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node25, op]; gtu_denote
  simp only [load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! i = B.get! j <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 26: `return (c1 > c2);` (`blocksort.c:413`) of comparison 1 of a round. -/
theorem step26 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 56 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 57 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 26 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[26]? = some (.code [56, 57] [9] node26) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node26, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 27: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:414-415`),
comparison 1 of a round. -/
theorem step27 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 8 = v32 i) (hJ : st 7 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 27 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 29 else 28,
        write st [58, 59] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[27]? = some (.code [8, 3, 7] [58, 59] node27) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node27, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 28: `return (s1 > s2);` (`blocksort.c:415`) of comparison 1 of a round. -/
theorem step28 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 58 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 59 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 28 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[28]? = some (.code [58, 59] [9] node28) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node28, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 29: `i1++; i2++;` (`blocksort.c:416`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:418-419`), comparison 2 of a round. -/
theorem step29 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 8 = v32 i) (hJ : st 7 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 29 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 31 else 30,
        write st [60, 61, 62, 63] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[29]? = some (.code [8, 7, 2] [60, 61, 62, 63] node29) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node29, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 30: `return (c1 > c2);` (`blocksort.c:419`) of comparison 2 of a round. -/
theorem step30 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 62 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 63 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 30 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[30]? = some (.code [62, 63] [9] node30) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node30, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 31: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:420-421`),
comparison 2 of a round. -/
theorem step31 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 60 = v32 i) (hJ : st 61 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 31 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 33 else 32,
        write st [64, 65] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[31]? = some (.code [60, 3, 61] [64, 65] node31) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node31, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 32: `return (s1 > s2);` (`blocksort.c:421`) of comparison 2 of a round. -/
theorem step32 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 64 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 65 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 32 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[32]? = some (.code [64, 65] [9] node32) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node32, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 33: `i1++; i2++;` (`blocksort.c:422`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:424-425`), comparison 3 of a round. -/
theorem step33 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 60 = v32 i) (hJ : st 61 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 33 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 35 else 34,
        write st [66, 67, 68, 69] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[33]? = some (.code [60, 61, 2] [66, 67, 68, 69] node33) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node33, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 34: `return (c1 > c2);` (`blocksort.c:425`) of comparison 3 of a round. -/
theorem step34 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 68 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 69 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 34 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[34]? = some (.code [68, 69] [9] node34) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node34, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 35: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:426-427`),
comparison 3 of a round. -/
theorem step35 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 66 = v32 i) (hJ : st 67 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 35 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 37 else 36,
        write st [70, 71] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[35]? = some (.code [66, 3, 67] [70, 71] node35) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node35, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 36: `return (s1 > s2);` (`blocksort.c:427`) of comparison 3 of a round. -/
theorem step36 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 70 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 71 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 36 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[36]? = some (.code [70, 71] [9] node36) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node36, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 37: `i1++; i2++;` (`blocksort.c:428`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:430-431`), comparison 4 of a round. -/
theorem step37 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 66 = v32 i) (hJ : st 67 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 37 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 39 else 38,
        write st [72, 73, 74, 75] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[37]? = some (.code [66, 67, 2] [72, 73, 74, 75] node37) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node37, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 38: `return (c1 > c2);` (`blocksort.c:431`) of comparison 4 of a round. -/
theorem step38 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 74 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 75 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 38 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[38]? = some (.code [74, 75] [9] node38) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node38, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 39: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:432-433`),
comparison 4 of a round. -/
theorem step39 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 72 = v32 i) (hJ : st 73 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 39 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 41 else 40,
        write st [76, 77] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[39]? = some (.code [72, 3, 73] [76, 77] node39) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node39, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 40: `return (s1 > s2);` (`blocksort.c:433`) of comparison 4 of a round. -/
theorem step40 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 76 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 77 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 40 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[40]? = some (.code [76, 77] [9] node40) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node40, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 41: `i1++; i2++;` (`blocksort.c:434`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:436-437`), comparison 5 of a round. -/
theorem step41 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 72 = v32 i) (hJ : st 73 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 41 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 43 else 42,
        write st [78, 79, 80, 81] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[41]? = some (.code [72, 73, 2] [78, 79, 80, 81] node41) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node41, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 42: `return (c1 > c2);` (`blocksort.c:437`) of comparison 5 of a round. -/
theorem step42 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 80 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 81 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 42 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[42]? = some (.code [80, 81] [9] node42) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node42, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 43: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:438-439`),
comparison 5 of a round. -/
theorem step43 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 78 = v32 i) (hJ : st 79 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 43 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 45 else 44,
        write st [82, 83] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[43]? = some (.code [78, 3, 79] [82, 83] node43) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node43, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 44: `return (s1 > s2);` (`blocksort.c:439`) of comparison 5 of a round. -/
theorem step44 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 82 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 83 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 44 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[44]? = some (.code [82, 83] [9] node44) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node44, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 45: `i1++; i2++;` (`blocksort.c:440`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:442-443`), comparison 6 of a round. -/
theorem step45 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 78 = v32 i) (hJ : st 79 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 45 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 47 else 46,
        write st [84, 85, 86, 87] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[45]? = some (.code [78, 79, 2] [84, 85, 86, 87] node45) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node45, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 46: `return (c1 > c2);` (`blocksort.c:443`) of comparison 6 of a round. -/
theorem step46 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 86 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 87 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 46 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[46]? = some (.code [86, 87] [9] node46) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node46, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 47: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:444-445`),
comparison 6 of a round. -/
theorem step47 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 84 = v32 i) (hJ : st 85 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 47 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 49 else 48,
        write st [88, 89] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[47]? = some (.code [84, 3, 85] [88, 89] node47) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node47, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 48: `return (s1 > s2);` (`blocksort.c:445`) of comparison 6 of a round. -/
theorem step48 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 88 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 89 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 48 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[48]? = some (.code [88, 89] [9] node48) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node48, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 49: `i1++; i2++;` (`blocksort.c:446`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:448-449`), comparison 7 of a round. -/
theorem step49 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 84 = v32 i) (hJ : st 85 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 49 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 51 else 50,
        write st [90, 91, 92, 93] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[49]? = some (.code [84, 85, 2] [90, 91, 92, 93] node49) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node49, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 50: `return (c1 > c2);` (`blocksort.c:449`) of comparison 7 of a round. -/
theorem step50 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 92 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 93 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 50 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[50]? = some (.code [92, 93] [9] node50) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node50, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 51: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:450-451`),
comparison 7 of a round. -/
theorem step51 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 90 = v32 i) (hJ : st 91 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 51 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 53 else 52,
        write st [94, 95] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[51]? = some (.code [90, 3, 91] [94, 95] node51) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node51, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 52: `return (s1 > s2);` (`blocksort.c:451`) of comparison 7 of a round. -/
theorem step52 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 94 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 95 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 52 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[52]? = some (.code [94, 95] [9] node52) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node52, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 53: `i1++; i2++;` (`blocksort.c:452`), then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`
(`blocksort.c:454-455`), comparison 8 of a round. -/
theorem step53 (st : St) (s : GlobalState) (p : Pointer) (B : ByteArray) (i j : Nat)
    (hI : st 90 = v32 i) (hJ : st 91 = v32 j) (hP : st 2 = (PoisonOr.value p : SLLVM.Ptr))
    (hB : Blk s p B) (hi : i + 1 < B.size) (hj : j + 1 < B.size) (hi' : i + 1 < 2 ^ 32)
    (hj' : j + 1 < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (fn.step env 53 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if B.get! (i + 1) = B.get! (j + 1) then 55 else 54,
        write st [96, 97, 98, 99] ((show LLVM.IntW 32 from v32 (i + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (j + 1)) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (i + 1)).toBitVec) ::ₕ
          (show LLVM.IntW 8 from .value (B.get! (j + 1)).toBitVec) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[53]? = some (.code [90, 91, 2] [96, 97, 98, 99] node53) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node53, op]; gtu_denote
  simp only [add_one32, load_byte hB hi hi' hp, load_byte hB hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 8 ≤ 32),
    UInt8.toBitVec_inj, effect_pure]
  by_cases h : B.get! (i + 1) = B.get! (j + 1) <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 54: `return (c1 > c2);` (`blocksort.c:455`) of comparison 8 of a round. -/
theorem step54 (st : St) (s : GlobalState) (x y : BitVec 8)
    (hX : st 98 = (PoisonOr.value x : LLVM.IntW 8))
    (hY : st 99 = (PoisonOr.value y : LLVM.IntW 8)) :
    (fn.step env 54 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[54]? = some (.code [98, 99] [9] node54) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node54, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 8 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 55: `s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)` (`blocksort.c:456-457`),
comparison 8 of a round. -/
theorem step55 (st : St) (s : GlobalState) (p : Pointer) (Q : Array Nat) (i j : Nat)
    (hI : st 96 = v32 i) (hJ : st 97 = v32 j) (hP : st 3 = (PoisonOr.value p : SLLVM.Ptr))
    (hQ : Quad s p Q) (hi : i < Q.size) (hj : j < Q.size) (hi' : i < 2 ^ 32)
    (hj' : j < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (fn.step env 55 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! then 57 else 56,
        write st [100, 101] ((show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[i]!)) ::ₕ
          (show LLVM.IntW 16 from .value (BitVec.ofNat 16 Q[j]!)) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn
    (show fn.nodes[55]? = some (.code [96, 3, 97] [100, 101] node55) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hI, hJ, hP]
  simp only [node55, op]; gtu_denote
  simp only [load_quad hQ hi hi' hp, load_quad hQ hj hj' hp, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, zext_eq_iff (by norm_num : 16 ≤ 32),
    effect_pure]
  by_cases h : BitVec.ofNat 16 Q[i]! = BitVec.ofNat 16 Q[j]! <;>
    simp only [h, not_true, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- Node 56: `return (s1 > s2);` (`blocksort.c:457`) of comparison 8 of a round. -/
theorem step56 (st : St) (s : GlobalState) (x y : BitVec 16)
    (hX : st 100 = (PoisonOr.value x : LLVM.IntW 16))
    (hY : st 101 = (PoisonOr.value y : LLVM.IntW 16)) :
    (fn.step env 56 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9]
        ((show LLVM.IntW 8 from .value (rv (decide (x.toNat > y.toNat)))) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[56]? = some (.code [100, 101] [9] node56) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY]
  simp only [node56, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value,
    zext_slt (by norm_num : 16 ≤ 16), trunc_ofBool, effect_pure, PoisonOr.value_bind]
  rfl

/-- Node 57 when the loop goes on (`k >= 8`): `i1++; i2++;` (`blocksort.c:458`), each place
brought back below `nblock` if it reached it (`blocksort.c:460-461`), `k -= 8` (`blocksort.c:463`),
`(*budget)--` (`blocksort.c:464`, a load and a store of the `Int32` at `budget`), and back to
node 25 (`while (k >= 0)`, `blocksort.c:466`) with the new `k`, `i2` and `i1` in slots 6, 7 and 8.
The memory afterwards is `Stored`: the budget's four bytes hold `bud - 1`, nothing else changed. -/
theorem step57_go (st : St) (s : GlobalState) (p : Pointer) (x y n k : Nat) (bud : Int)
    (i0 j0 : BitVec 32) (v9 : LLVM.IntW 8)
    (hX : st 96 = v32 x) (hY : st 97 = v32 y) (hN : st 4 = v32 n) (hK : st 6 = v32 k)
    (hP : st 5 = (PoisonOr.value p : SLLVM.Ptr)) (hJ0 : st 7 = (PoisonOr.value j0 : LLVM.IntW 32))
    (hI0 : st 8 = (PoisonOr.value i0 : LLVM.IntW 32)) (h9 : st 9 = v9)
    (hU : Bud s p bud) (hb1 : -2 ^ 31 < bud) (hb2 : bud < 2 ^ 31) (hk : k < 2 ^ 31) (hk8 : 8 ≤ k)
    (hn : n < 2 ^ 32) (hx : x + 1 < 2 ^ 32) (hy : y + 1 < 2 ^ 32) :
    ∃ s', (fn.step env 57 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (25, write st [6, 7, 8, 9] ((show LLVM.IntW 32 from v32 (k - 8)) ::ₕ
          (show LLVM.IntW 32 from v32 (if n ≤ y + 1 then y + 1 - n else y + 1)) ::ₕ
          (show LLVM.IntW 32 from v32 (if n ≤ x + 1 then x + 1 - n else x + 1)) ::ₕ
          (show LLVM.IntW 8 from v9) ::ₕ .nil)), s') ∧
      Stored s s' p.id (8 * p.offset.toNat) 32 (BitVec.ofInt 32 (bud - 1)) := by
  obtain ⟨s', hst, hS⟩ :=
    store_at s p.id p.offset (p.offset.toNat) 32 (BitVec.ofInt 32 (bud - 1)) _ rfl hU
  have hst' : (liftM (SLLVM.store (PoisonOr.value p) (PoisonOr.value (BitVec.ofInt 32 (bud - 1)))) :
      EffectM Unit) s = .value ((), s') := hst
  have hl : (liftM (SLLVM.load (PoisonOr.value p) 32) : EffectM (LLVM.IntW 32)) s =
      .value (.value (BitVec.ofInt 32 bud), s) := load_at s p.id p.offset p.offset.toNat 32 _ rfl hU
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn (show fn.nodes[57]? =
    some (.code [96, 97, 4, 6, 5, 7, 8, 9] [6, 7, 8, 9] node57) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY, hN, hK, hP, hJ0, hI0, h9]
  simp only [node57, op]; gtu_denote
  simp only [hl, PoisonOr.value_bind, sadd_m1 bud hb1 hb2, add_m1, Bool.false_eq_true, ite_false,
    hst', ssub8 k hk, sub8 k hk8, sle0 (k - 8) (by omega), ite_true, add_one32,
    wrap32 n (x + 1) hn hx, wrap32 n (y + 1) hn hy, and_false, ofBool_xor_one, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, effect_pure, Bool.true_eq_false]
  rfl

/-- Node 57 when the loop ends (`k < 8`, so `k - 8 < 0`): the same, but on to node 58 with
`False` (0) in slot 9 (`return False;`, `blocksort.c:468`); slots 6, 7 and 8 keep their values. -/
theorem step57_exit (st : St) (s : GlobalState) (p : Pointer) (x y n k : Nat) (bud : Int)
    (i0 j0 : BitVec 32) (v9 : LLVM.IntW 8)
    (hX : st 96 = v32 x) (hY : st 97 = v32 y) (hN : st 4 = v32 n) (hK : st 6 = v32 k)
    (hP : st 5 = (PoisonOr.value p : SLLVM.Ptr)) (hJ0 : st 7 = (PoisonOr.value j0 : LLVM.IntW 32))
    (hI0 : st 8 = (PoisonOr.value i0 : LLVM.IntW 32)) (h9 : st 9 = v9)
    (hU : Bud s p bud) (hb1 : -2 ^ 31 < bud) (hb2 : bud < 2 ^ 31) (hk : k < 2 ^ 31) (hk8 : k < 8) :
    ∃ s', (fn.step env 57 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [6, 7, 8, 9] ((show LLVM.IntW 32 from v32 k) ::ₕ
          (show LLVM.IntW 32 from .value j0) ::ₕ
          (show LLVM.IntW 32 from .value i0) ::ₕ
          (show LLVM.IntW 8 from .value (rv false)) ::ₕ .nil)), s') ∧
      Stored s s' p.id (8 * p.offset.toNat) 32 (BitVec.ofInt 32 (bud - 1)) := by
  obtain ⟨s', hst, hS⟩ :=
    store_at s p.id p.offset (p.offset.toNat) 32 (BitVec.ofInt 32 (bud - 1)) _ rfl hU
  have hst' : (liftM (SLLVM.store (PoisonOr.value p) (PoisonOr.value (BitVec.ofInt 32 (bud - 1)))) :
      EffectM Unit) s = .value ((), s') := hst
  have hl : (liftM (SLLVM.load (PoisonOr.value p) 32) : EffectM (LLVM.IntW 32)) s =
      .value (.value (BitVec.ofInt 32 bud), s) := load_at s p.id p.offset p.offset.toNat 32 _ rfl hU
  have hk8' : ¬ 8 ≤ k := by omega
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn (show fn.nodes[57]? =
    some (.code [96, 97, 4, 6, 5, 7, 8, 9] [6, 7, 8, 9] node57) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [hX, hY, hN, hK, hP, hJ0, hI0, h9]
  simp only [node57, op]; gtu_denote
  simp only [hl, PoisonOr.value_bind, sadd_m1 bud hb1 hb2, add_m1, Bool.false_eq_true, ite_false,
    hst', ssub8 k hk, sle_sub8 k hk, hk8', decide_false, ite_true, false_and,
    ofBool_xor_one, hvector_head_cons, hvector_tail_cons, getOrUB_value, effect_pure]
  rfl

/-- Node 58 (`bb513`): the phi `%.0` (slot 9) becomes the return value (slot 102). -/
theorem step58 (st : St) (s : GlobalState) (v : LLVM.IntW 8) (h9 : st 9 = v) :
    (fn.step env 58 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (59, write st [102] ((show LLVM.IntW 8 from v) ::ₕ .nil)), s) := by
  rw [Fn.step_code env fn (show fn.nodes[58]? = some (.code [9] [102] node58) from rfl)]
  simp only [pick_cons, pick_nil]
  rw [h9]
  simp only [node58, op]; gtu_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, effect_pure,
    PoisonOr.value_bind]
  rfl

/-- Node 59: `ret i8 %.0`, the value in slot 102. -/
theorem step59 (st : St) (s : GlobalState) :
    (fn.step env 59 st : StateT GlobalState PoisonOr _) s = .value (.inr (pick st fn.ret), s) := by
  rw [Fn.step_ret env fn (show fn.nodes[59]? = some .ret from rfl)]
  rfl

end

end Bzip2LeanMLIR.Fn.mainGtU

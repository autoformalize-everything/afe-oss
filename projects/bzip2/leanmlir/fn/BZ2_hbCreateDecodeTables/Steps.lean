import BZ2_hbCreateDecodeTables.Mem

/-!
# `BZ2_hbCreateDecodeTables`: one step of each node of the imported program

Lemmas about `Fn.step` on `Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables.fn` (`Program.lean`,
imported from `ir.ll`, `huffman.c:170-200`): for each node, what one step does when the slots
it reads hold known values. The loops (`Loops.lean`) are proved from these, never from the
nodes' code.

Slots 0 to 6 are the arguments `limit`, `base`, `perm`, `length`, `minLen`, `maxLen`,
`alphaSize`. The nodes are the IR's basic blocks (`ir.ll`):
* 0 `bb`: `pp = 0; i = minLen` (`huffman.c:180-181`);
* 1 `bb12`: `i <= maxLen` (`huffman.c:181`), on to `bb14` with `j = 0` or to `bb33`;
* 2 `bb14`: `j < alphaSize` (`huffman.c:182`);
* 3 `bb16`: `length[j] == i` (`huffman.c:183`);
* 4 `bb22`: `perm[pp] = j; pp++` (`huffman.c:183`);
* 5 `bb27`: `j++`; 6 `bb30`: `i++`;
* 7 `bb33`, 8 `bb35`: `for (i = 0; i < BZ_MAX_CODE_LEN; i++) base[i] = 0` (`huffman.c:185`);
* 9 `bb41`, 10 `bb43`: `for (i = 0; i < alphaSize; i++) base[length[i]+1]++` (`huffman.c:186`);
* 11 `bb56`, 12 `bb58`: `for (i = 1; i < BZ_MAX_CODE_LEN; i++) base[i] += base[i-1]`
  (`huffman.c:188`);
* 13 `bb70`, 14 `bb72`: `for (i = 0; i < BZ_MAX_CODE_LEN; i++) limit[i] = 0` (`huffman.c:190`),
  then `vec = 0` (`huffman.c:191`) and `i = minLen` on the way out;
* 15 `bb78`, 16 `bb80`: the loop computing `limit` (`huffman.c:193-197`);
* 17 `bb96`: `i = minLen + 1` (`huffman.c:198`);
* 18 `bb98`, 19 `bb100`: the loop fixing `base` (`huffman.c:198-199`);
* 20 `bb115`: on to node 21, `ret void`.

A 32-bit slot holds `v32 z`, the `Int32` `z`; counters are natural numbers `v32 (n : Int)`.
Loads and stores are stated with `Bits` (`Mem.lean`): what the bits at the address hold.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

open LeanMLIR Bzip2LeanMLIR.CFG

set_option linter.unusedSimpArgs false

/-- The slots of `fn`. -/
abbrev St := State fn.tys

theorem nodes0 : fn.nodes[0]? = some (.code [4] [7, 8] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some (.code [5, 8, 9, 7, 10, 12] [9, 10, 12] node1) := rfl
theorem nodes2 : fn.nodes[2]? = some (.code [6, 10] [] node2) := rfl
theorem nodes3 : fn.nodes[3]? = some (.code [10, 3, 8, 11, 9] [11] node3) := rfl
theorem nodes4 : fn.nodes[4]? = some (.code [9, 2, 10] [11] node4) := rfl
theorem nodes5 : fn.nodes[5]? = some (.code [10, 11] [9, 10] node5) := rfl
theorem nodes6 : fn.nodes[6]? = some (.code [8, 9] [7, 8] node6) := rfl
theorem nodes7 : fn.nodes[7]? = some (.code [12, 13] [13] node7) := rfl
theorem nodes8 : fn.nodes[8]? = some (.code [12, 1] [12] node8) := rfl
theorem nodes9 : fn.nodes[9]? = some (.code [6, 13, 14] [14] node9) := rfl
theorem nodes10 : fn.nodes[10]? = some (.code [13, 3, 1] [13] node10) := rfl
theorem nodes11 : fn.nodes[11]? = some (.code [14, 15] [15] node11) := rfl
theorem nodes12 : fn.nodes[12]? = some (.code [14, 1] [14] node12) := rfl
theorem nodes13 : fn.nodes[13]? = some (.code [15, 16, 4, 17] [16, 17] node13) := rfl
theorem nodes14 : fn.nodes[14]? = some (.code [15, 0] [15] node14) := rfl
theorem nodes15 : fn.nodes[15]? = some (.code [5, 16] [] node15) := rfl
theorem nodes16 : fn.nodes[16]? = some (.code [16, 1, 17, 0] [16, 17] node16) := rfl
theorem nodes17 : fn.nodes[17]? = some (.code [4] [18] node17) := rfl
theorem nodes18 : fn.nodes[18]? = some (.code [5, 18] [] node18) := rfl
theorem nodes19 : fn.nodes[19]? = some (.code [18, 0, 1] [18] node19) := rfl
theorem nodes20 : fn.nodes[20]? = some (.code [] [] node20) := rfl
theorem nodes21 : fn.nodes[21]? = some .ret := rfl

/-! ### 32-bit facts in the forms the nodes produce -/

theorem R32.of_lt {z : Int} (h0 : 0 ≤ z) (h : z < 2 ^ 31) : R32 z := ⟨by omega, h⟩

theorem slt_true {x y : Int} (hx : R32 x) (hy : R32 y) (h : x < y) :
    (BitVec.ofInt 32 x <ₛ BitVec.ofInt 32 y) = true := by
  rw [slt_ofInt hx hy]; simp [h]

theorem slt_false {x y : Int} (hx : R32 x) (hy : R32 y) (h : y ≤ x) :
    (BitVec.ofInt 32 x <ₛ BitVec.ofInt 32 y) = false := by
  rw [slt_ofInt hx hy]; simp; omega

theorem sle_true {x y : Int} (hx : R32 x) (hy : R32 y) (h : x ≤ y) :
    (BitVec.ofInt 32 x ≤ₛ BitVec.ofInt 32 y) = true := by
  rw [sle_ofInt hx hy]; simp [h]

theorem sle_false {x y : Int} (hx : R32 x) (hy : R32 y) (h : y < x) :
    (BitVec.ofInt 32 x ≤ₛ BitVec.ofInt 32 y) = false := by
  rw [sle_ofInt hx hy]; simp; omega

theorem slt_23_true {k : Nat} (hk : k < 23) :
    (BitVec.ofInt 32 (k : Int) <ₛ BitVec.ofInt 32 23) = true :=
  slt_true (R32.of_nat (by omega)) (R32.of_lt (by decide) (by decide)) (by omega)

theorem slt_23_false {k : Nat} (hk : 23 ≤ k) (hk' : k < 2 ^ 31) :
    (BitVec.ofInt 32 (k : Int) <ₛ BitVec.ofInt 32 23) = false :=
  slt_false (R32.of_nat hk') (R32.of_lt (by decide) (by decide)) (by omega)

theorem add_one_nat (i : Nat) :
    BitVec.ofInt 32 (i : Int) + BitVec.ofInt 32 1 = BitVec.ofInt 32 ((i + 1 : Nat) : Int) := by
  rw [add_ofInt]; push_cast; rfl

theorem saddOverflow_one_nat {i : Nat} (h : i + 1 < 2 ^ 31) :
    (BitVec.ofInt 32 (i : Int)).saddOverflow (BitVec.ofInt 32 1) = false :=
  saddOverflow_ofInt (R32.of_nat (by omega)) ⟨by decide, by decide⟩
    (R32.of_bounds (by omega) (by omega))

theorem zext_eq_nat (b : BitVec 8) (i : Nat) (hi : i < 2 ^ 31) :
    (BitVec.zeroExtend 32 b = BitVec.ofInt 32 (i : Int)) ↔ b.toNat = i := by
  rw [zext_byte, ofInt_eq_ofInt_iff (R32.of_nat (by have := b.isLt; omega)) (R32.of_nat hi)]
  omega

theorem ptradd_val (p : Pointer) (x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value p) (PoisonOr.value x) =
      PoisonOr.value ({ id := p.id, offset := p.offset + x } : Pointer) := rfl

/-- The 64-bit index `sext (zext b + 1)` of `base[length[i]+1]` (`ir.ll`, `bb43`). -/
theorem sext_byte_succ (b : BitVec 8) :
    BitVec.signExtend 64 (BitVec.zeroExtend 32 b + BitVec.ofInt 32 1) =
      BitVec.signExtend 64 (BitVec.ofInt 32 ((b.toNat + 1 : Nat) : Int)) := by
  rw [zext_byte, add_one_nat]

theorem saddOverflow_byte_one (b : BitVec 8) :
    (BitVec.zeroExtend 32 b).saddOverflow (BitVec.ofInt 32 1) = false := by
  rw [zext_byte]
  exact saddOverflow_one_nat (by have := b.isLt; omega)

/-- `i - 1` for a counter `i ≥ 1`. -/
theorem sub_one_nat (i : Nat) (h : 1 ≤ i) :
    BitVec.ofInt 32 (i : Int) - BitVec.ofInt 32 1 = BitVec.ofInt 32 ((i - 1 : Nat) : Int) := by
  rw [sub_ofInt]; congr 1; omega

theorem ssubOverflow_one_nat {i : Nat} (h : 1 ≤ i) (h' : i < 2 ^ 31) :
    (BitVec.ofInt 32 (i : Int)).ssubOverflow (BitVec.ofInt 32 1) = false :=
  ssubOverflow_ofInt (R32.of_nat h') ⟨by decide, by decide⟩
    (R32.of_bounds (by omega) (by omega))

/-! ### One step of each node -/

section
variable (env : Env)

/-- `bb`: `pp = 0`, `i = minLen`. -/
theorem step0 (st : St) (s : GlobalState) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update (Function.update st 7 (v32 0)) 8 (st 4)), s) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_cons, pick_nil]
  simp only [node0, op]; cdt_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb12` with `i <= maxLen`: on to `bb14` with `%.14 = pp`, `j = 0`. -/
theorem step1_le (st : St) (s : GlobalState) (mx i : Nat) (hmx : mx < 2 ^ 31) (hi : i < 2 ^ 31)
    (h5 : st 5 = v32 mx) (h8 : st 8 = v32 i) (hle : i ≤ mx) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (2, Function.update (Function.update (Function.update st 9 (st 7)) 10
        (v32 0)) 12 (st 12)), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h5, h8]
  simp only [node1, op]; cdt_denote
  simp only [sle_true (R32.of_nat hi) (R32.of_nat hmx) (by omega), ite_true, not_true1, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb12` with `i > maxLen`: on to `bb33` with `i = 0` (slot 12). -/
theorem step1_gt (st : St) (s : GlobalState) (mx i : Nat) (hmx : mx < 2 ^ 31) (hi : i < 2 ^ 31)
    (h5 : st 5 = v32 mx) (h8 : st 8 = v32 i) (hgt : mx < i) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (7, Function.update (Function.update (Function.update st 9 (st 9)) 10
        (st 10)) 12 (v32 0)), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h5, h8]
  simp only [node1, op]; cdt_denote
  simp only [sle_false (R32.of_nat hi) (R32.of_nat hmx) (by omega), Bool.false_eq_true, ite_false,
    not_false1, ite_true, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil]
  rfl

/-- `bb14` with `j < alphaSize`: on to `bb16`. -/
theorem step2_lt (st : St) (s : GlobalState) (a j : Nat) (ha : a < 2 ^ 31) (hj : j < 2 ^ 31)
    (h6 : st 6 = v32 a) (h10 : st 10 = v32 j) (hlt : j < a) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s = .value (.inl (3, st), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h6, h10]
  simp only [node2, op]; cdt_denote
  simp only [slt_true (R32.of_nat hj) (R32.of_nat ha) (by omega), ite_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb14` with `j >= alphaSize`: on to `bb30`. -/
theorem step2_ge (st : St) (s : GlobalState) (a j : Nat) (ha : a < 2 ^ 31) (hj : j < 2 ^ 31)
    (h6 : st 6 = v32 a) (h10 : st 10 = v32 j) (hge : a ≤ j) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s = .value (.inl (6, st), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h6, h10]
  simp only [node2, op]; cdt_denote
  simp only [slt_false (R32.of_nat hj) (R32.of_nat ha) (by omega), Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb16` when `length[j] == i`: on to `bb22`. -/
theorem step3_eq (st : St) (s : GlobalState) (j i : Nat) (len : Pointer) (b : BitVec 8)
    (hj : j < 2 ^ 31) (hi : i < 2 ^ 31)
    (h10 : st 10 = v32 j) (h3 : st 3 = (PoisonOr.value len : SLLVM.Ptr)) (h8 : st 8 = v32 i)
    (h64 : len.offset.toNat + j < 2 ^ 64) (hb : Bits s len.id (8 * (len.offset.toNat + j)) 8 b)
    (heq : b.toNat = i) :
    (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (4, Function.update st 11 (st 11)), s) := by
  rw [Fn.step_code env fn nodes3]
  simp only [pick_cons, pick_nil]
  rw [h10, h3, h8]
  simp only [node3, op]; cdt_denote
  have hl := load_at s len.id (len.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (j : Int)))
    (len.offset.toNat + j) 8 b (offset_byte _ _ hj h64) hb
  simp only [ptradd_val, hl]
  have hz : BitVec.zeroExtend 32 b = BitVec.ofInt 32 (i : Int) := (zext_eq_nat b i hi).2 heq
  simp only [PoisonOr.value_bind, hz, ite_true, beq_self_eq_true, not_true1, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb16` when `length[j] != i`: on to `bb27` with `%.25 = pp`. -/
theorem step3_ne (st : St) (s : GlobalState) (j i : Nat) (len : Pointer) (b : BitVec 8)
    (hj : j < 2 ^ 31) (hi : i < 2 ^ 31)
    (h10 : st 10 = v32 j) (h3 : st 3 = (PoisonOr.value len : SLLVM.Ptr)) (h8 : st 8 = v32 i)
    (h64 : len.offset.toNat + j < 2 ^ 64) (hb : Bits s len.id (8 * (len.offset.toNat + j)) 8 b)
    (hne : b.toNat ≠ i) :
    (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (5, Function.update st 11 (st 9)), s) := by
  rw [Fn.step_code env fn nodes3]
  simp only [pick_cons, pick_nil]
  rw [h10, h3, h8]
  simp only [node3, op]; cdt_denote
  have hl := load_at s len.id (len.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (j : Int)))
    (len.offset.toNat + j) 8 b (offset_byte _ _ hj h64) hb
  simp only [ptradd_val, hl]
  have hz : BitVec.zeroExtend 32 b ≠ BitVec.ofInt 32 (i : Int) :=
    fun h => hne ((zext_eq_nat b i hi).1 h)
  have hzb : (BitVec.zeroExtend 32 b == BitVec.ofInt 32 (i : Int)) = false := by simpa using hz
  simp only [PoisonOr.value_bind, hz, hzb, not_false1, ite_false, ite_true,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb22`: `perm[pp] = j; pp++`, on to `bb27` with `%.25 = pp + 1`. -/
theorem step4 (st : St) (s : GlobalState) (pp j : Nat) (perm : Pointer) (u : BitVec 32)
    (hpp : pp + 1 < 2 ^ 31) (h9 : st 9 = v32 pp) (h2 : st 2 = (PoisonOr.value perm : SLLVM.Ptr))
    (h10 : st 10 = v32 j) (h64 : perm.offset.toNat + 4 * pp < 2 ^ 64)
    (hu : Bits s perm.id (8 * (perm.offset.toNat + 4 * pp)) 32 u) :
    ∃ s', (fn.step env 4 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (5, Function.update st 11 (v32 (pp + 1 : Nat))), s') ∧
      Stored s s' perm.id (8 * (perm.offset.toNat + 4 * pp)) 32 (BitVec.ofInt 32 (j : Int)) := by
  obtain ⟨s', hs, hS⟩ := store_at s perm.id
    (perm.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (pp : Int)) * BitVec.ofInt 64 4)
    (perm.offset.toNat + 4 * pp) 32 (BitVec.ofInt 32 (j : Int)) u
    (offset_word _ _ (by omega) h64) hu
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn nodes4]
  simp only [pick_cons, pick_nil]
  rw [h9, h2, h10]
  simp only [node4, op]; cdt_denote
  simp only [ptradd_val, hs, saddOverflow_one_nat hpp, add_one_nat, Bool.false_eq_true, ite_false,
    PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb27`: `j++`, back to `bb14` with `%.14 = %.25`. -/
theorem step5 (st : St) (s : GlobalState) (j : Nat) (hj : j + 1 < 2 ^ 31) (h10 : st 10 = v32 j) :
    (fn.step env 5 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (2, Function.update (Function.update st 9 (st 11)) 10 (v32 (j + 1 : Nat))),
        s) := by
  rw [Fn.step_code env fn nodes5]
  simp only [pick_cons, pick_nil]
  rw [h10]
  simp only [node5, op]; cdt_denote
  simp only [saddOverflow_one_nat hj, add_one_nat, Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb30`: `i++`, back to `bb12` with `%.03 = %.14`. -/
theorem step6 (st : St) (s : GlobalState) (i : Nat) (hi : i + 1 < 2 ^ 31) (h8 : st 8 = v32 i) :
    (fn.step env 6 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update (Function.update st 7 (st 9)) 8 (v32 (i + 1 : Nat))),
        s) := by
  rw [Fn.step_code env fn nodes6]
  simp only [pick_cons, pick_nil]
  rw [h8]
  simp only [node6, op]; cdt_denote
  simp only [saddOverflow_one_nat hi, add_one_nat, Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb33` with `i < 23`: on to `bb35`. -/
theorem step7_lt (st : St) (s : GlobalState) (k : Nat) (hk : k < 23) (h12 : st 12 = v32 k) :
    (fn.step env 7 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (8, Function.update st 13 (st 13)), s) := by
  rw [Fn.step_code env fn nodes7]
  simp only [pick_cons, pick_nil]
  rw [h12]
  simp only [node7, op]; cdt_denote
  simp only [slt_23_true hk, ite_true, not_true1, ite_false, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb33` with `i >= 23`: on to `bb41` with `i = 0` (slot 13). -/
theorem step7_ge (st : St) (s : GlobalState) (k : Nat) (hk : 23 ≤ k) (hk' : k < 2 ^ 31)
    (h12 : st 12 = v32 k) :
    (fn.step env 7 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (9, Function.update st 13 (v32 0)), s) := by
  rw [Fn.step_code env fn nodes7]
  simp only [pick_cons, pick_nil]
  rw [h12]
  simp only [node7, op]; cdt_denote
  simp only [slt_23_false hk hk', Bool.false_eq_true, ite_false, not_false1, ite_true, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb35`: `base[k] = 0; k++`. -/
theorem step8 (st : St) (s : GlobalState) (k : Nat) (base : Pointer) (u : BitVec 32)
    (hk : k + 1 < 2 ^ 31) (h12 : st 12 = v32 k) (h1 : st 1 = (PoisonOr.value base : SLLVM.Ptr))
    (h64 : base.offset.toNat + 4 * k < 2 ^ 64)
    (hu : Bits s base.id (8 * (base.offset.toNat + 4 * k)) 32 u) :
    ∃ s', (fn.step env 8 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (7, Function.update st 12 (v32 (k + 1 : Nat))), s') ∧
      Stored s s' base.id (8 * (base.offset.toNat + 4 * k)) 32 (BitVec.ofInt 32 0) := by
  obtain ⟨s', hs, hS⟩ := store_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (k : Int)) * BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * k) 32 (BitVec.ofInt 32 0) u (offset_word _ _ (by omega) h64) hu
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn nodes8]
  simp only [pick_cons, pick_nil]
  rw [h12, h1]
  simp only [node8, op]; cdt_denote
  simp only [ptradd_val, hs, saddOverflow_one_nat hk, add_one_nat, Bool.false_eq_true, ite_false,
    PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb41` with `i < alphaSize`: on to `bb43`. -/
theorem step9_lt (st : St) (s : GlobalState) (a i : Nat) (ha : a < 2 ^ 31) (hi : i < 2 ^ 31)
    (h6 : st 6 = v32 a) (h13 : st 13 = v32 i) (hlt : i < a) :
    (fn.step env 9 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (10, Function.update st 14 (st 14)), s) := by
  rw [Fn.step_code env fn nodes9]
  simp only [pick_cons, pick_nil]
  rw [h6, h13]
  simp only [node9, op]; cdt_denote
  simp only [slt_true (R32.of_nat hi) (R32.of_nat ha) (by omega), ite_true, not_true1, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb41` with `i >= alphaSize`: on to `bb56` with `i = 1` (slot 14). -/
theorem step9_ge (st : St) (s : GlobalState) (a i : Nat) (ha : a < 2 ^ 31) (hi : i < 2 ^ 31)
    (h6 : st 6 = v32 a) (h13 : st 13 = v32 i) (hge : a ≤ i) :
    (fn.step env 9 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (11, Function.update st 14 (v32 1)), s) := by
  rw [Fn.step_code env fn nodes9]
  simp only [pick_cons, pick_nil]
  rw [h6, h13]
  simp only [node9, op]; cdt_denote
  simp only [slt_false (R32.of_nat hi) (R32.of_nat ha) (by omega), Bool.false_eq_true, ite_false,
    not_false1, ite_true, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil]
  rfl

/-- `bb43`: `base[length[i]+1]++; i++`. -/
theorem step10 (st : St) (s : GlobalState) (i : Nat) (len base : Pointer) (b : BitVec 8) (z : Int)
    (hi : i + 1 < 2 ^ 31) (h13 : st 13 = v32 i) (h3 : st 3 = (PoisonOr.value len : SLLVM.Ptr))
    (h1 : st 1 = (PoisonOr.value base : SLLVM.Ptr))
    (hl64 : len.offset.toNat + i < 2 ^ 64) (hb : Bits s len.id (8 * (len.offset.toNat + i)) 8 b)
    (hb64 : base.offset.toNat + 4 * (b.toNat + 1) < 2 ^ 64)
    (hz : Bits s base.id (8 * (base.offset.toNat + 4 * (b.toNat + 1))) 32 (BitVec.ofInt 32 z))
    (hzR : R32 z) (hz1 : R32 (z + 1)) :
    ∃ s', (fn.step env 10 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (9, Function.update st 13 (v32 (i + 1 : Nat))), s') ∧
      Stored s s' base.id (8 * (base.offset.toNat + 4 * (b.toNat + 1))) 32
        (BitVec.ofInt 32 (z + 1)) := by
  have hbn : b.toNat + 1 < 2 ^ 31 := by have := b.isLt; omega
  have ho := offset_word base.offset (b.toNat + 1) hbn hb64
  obtain ⟨s', hs, hS⟩ := store_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 ((b.toNat + 1 : Nat) : Int)) *
      BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * (b.toNat + 1)) 32 (BitVec.ofInt 32 (z + 1)) _ ho hz
  refine ⟨s', ?_, hS⟩
  have hl := load_at s len.id (len.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)))
    (len.offset.toNat + i) 8 b (offset_byte _ _ (by omega) hl64) hb
  have hl2 := load_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 ((b.toNat + 1 : Nat) : Int)) *
      BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * (b.toNat + 1)) 32 _ ho hz
  have hov : (BitVec.ofInt 32 z).saddOverflow (BitVec.ofInt 32 1) = false :=
    saddOverflow_ofInt hzR ⟨by decide, by decide⟩ hz1
  rw [Fn.step_code env fn nodes10]
  simp only [pick_cons, pick_nil]
  rw [h13, h3, h1]
  simp only [node10, op]; cdt_denote
  simp only [ptradd_val, hl, PoisonOr.value_bind, saddOverflow_byte_one, Bool.false_eq_true,
    ite_false, sext_byte_succ, hl2, saddOverflow_one_nat hi, add_one_nat]
  simp only [hov, add_ofInt, hs, Bool.false_eq_true, ite_false, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb56` with `i < 23`: on to `bb58`. -/
theorem step11_lt (st : St) (s : GlobalState) (k : Nat) (hk : k < 23) (h14 : st 14 = v32 k) :
    (fn.step env 11 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (12, Function.update st 15 (st 15)), s) := by
  rw [Fn.step_code env fn nodes11]
  simp only [pick_cons, pick_nil]
  rw [h14]
  simp only [node11, op]; cdt_denote
  simp only [slt_23_true hk, ite_true, not_true1, ite_false, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb56` with `i >= 23`: on to `bb70` with `i = 0` (slot 15). -/
theorem step11_ge (st : St) (s : GlobalState) (k : Nat) (hk : 23 ≤ k) (hk' : k < 2 ^ 31)
    (h14 : st 14 = v32 k) :
    (fn.step env 11 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (13, Function.update st 15 (v32 0)), s) := by
  rw [Fn.step_code env fn nodes11]
  simp only [pick_cons, pick_nil]
  rw [h14]
  simp only [node11, op]; cdt_denote
  simp only [slt_23_false hk hk', Bool.false_eq_true, ite_false, not_false1, ite_true, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb58`: `base[i] += base[i-1]; i++`. -/
theorem step12 (st : St) (s : GlobalState) (i : Nat) (base : Pointer) (x y : Int)
    (hi1 : 1 ≤ i) (hi : i + 1 < 2 ^ 31) (h14 : st 14 = v32 i)
    (h1 : st 1 = (PoisonOr.value base : SLLVM.Ptr)) (h64 : base.offset.toNat + 4 * i < 2 ^ 64)
    (hx : Bits s base.id (8 * (base.offset.toNat + 4 * (i - 1))) 32 (BitVec.ofInt 32 x))
    (hy : Bits s base.id (8 * (base.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 y))
    (hxR : R32 x) (hyR : R32 y) (hyx : R32 (y + x)) :
    ∃ s', (fn.step env 12 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (11, Function.update st 14 (v32 (i + 1 : Nat))), s') ∧
      Stored s s' base.id (8 * (base.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 (y + x)) := by
  have ho := offset_word base.offset i (by omega) h64
  obtain ⟨s', hs, hS⟩ := store_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * i) 32 (BitVec.ofInt 32 (y + x)) _ ho hy
  refine ⟨s', ?_, hS⟩
  have hx' := load_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 ((i - 1 : Nat) : Int)) *
      BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * (i - 1)) 32 _ (offset_word _ _ (by omega) (by omega)) hx
  have hy' := load_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * i) 32 _ ho hy
  have hov : (BitVec.ofInt 32 y).saddOverflow (BitVec.ofInt 32 x) = false :=
    saddOverflow_ofInt hyR hxR hyx
  rw [Fn.step_code env fn nodes12]
  simp only [pick_cons, pick_nil]
  rw [h14, h1]
  simp only [node12, op]; cdt_denote
  simp only [ssubOverflow_one_nat hi1 (by omega), sub_one_nat i hi1, saddOverflow_one_nat hi,
    add_one_nat, Bool.false_eq_true, ite_false, ptradd_val, hx', hy', PoisonOr.value_bind]
  simp only [hov, add_ofInt, hs, Bool.false_eq_true, ite_false, PoisonOr.value_bind,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb70` with `i < 23`: on to `bb72`. -/
theorem step13_lt (st : St) (s : GlobalState) (k : Nat) (hk : k < 23) (h15 : st 15 = v32 k) :
    (fn.step env 13 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (14, Function.update (Function.update st 16 (st 16)) 17 (st 17)), s) := by
  rw [Fn.step_code env fn nodes13]
  simp only [pick_cons, pick_nil]
  rw [h15]
  simp only [node13, op]; cdt_denote
  simp only [slt_23_true hk, ite_true, not_true1, ite_false, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb70` with `i >= 23`: `vec = 0`, on to `bb78` with `i = minLen` (slot 16). -/
theorem step13_ge (st : St) (s : GlobalState) (k : Nat) (hk : 23 ≤ k) (hk' : k < 2 ^ 31)
    (h15 : st 15 = v32 k) :
    (fn.step env 13 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (15, Function.update (Function.update st 16 (st 4)) 17 (v32 0)), s) := by
  rw [Fn.step_code env fn nodes13]
  simp only [pick_cons, pick_nil]
  rw [h15]
  simp only [node13, op]; cdt_denote
  simp only [slt_23_false hk hk', Bool.false_eq_true, ite_false, not_false1, ite_true, hvector_head_cons, hvector_tail_cons,
    getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb72`: `limit[k] = 0; k++`. -/
theorem step14 (st : St) (s : GlobalState) (k : Nat) (limit : Pointer) (u : BitVec 32)
    (hk : k + 1 < 2 ^ 31) (h15 : st 15 = v32 k) (h0 : st 0 = (PoisonOr.value limit : SLLVM.Ptr))
    (h64 : limit.offset.toNat + 4 * k < 2 ^ 64)
    (hu : Bits s limit.id (8 * (limit.offset.toNat + 4 * k)) 32 u) :
    ∃ s', (fn.step env 14 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (13, Function.update st 15 (v32 (k + 1 : Nat))), s') ∧
      Stored s s' limit.id (8 * (limit.offset.toNat + 4 * k)) 32 (BitVec.ofInt 32 0) := by
  obtain ⟨s', hs, hS⟩ := store_at s limit.id
    (limit.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (k : Int)) * BitVec.ofInt 64 4)
    (limit.offset.toNat + 4 * k) 32 (BitVec.ofInt 32 0) u (offset_word _ _ (by omega) h64) hu
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn nodes14]
  simp only [pick_cons, pick_nil]
  rw [h15, h0]
  simp only [node14, op]; cdt_denote
  simp only [ptradd_val, hs, saddOverflow_one_nat hk, add_one_nat, Bool.false_eq_true, ite_false,
    PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb78` with `i <= maxLen`: on to `bb80`. -/
theorem step15_le (st : St) (s : GlobalState) (mx i : Nat) (hmx : mx < 2 ^ 31) (hi : i < 2 ^ 31)
    (h5 : st 5 = v32 mx) (h16 : st 16 = v32 i) (hle : i ≤ mx) :
    (fn.step env 15 st : StateT GlobalState PoisonOr _) s = .value (.inl (16, st), s) := by
  rw [Fn.step_code env fn nodes15]
  simp only [pick_cons, pick_nil]
  rw [h5, h16]
  simp only [node15, op]; cdt_denote
  simp only [sle_true (R32.of_nat hi) (R32.of_nat hmx) (by omega), ite_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb78` with `i > maxLen`: on to `bb96`. -/
theorem step15_gt (st : St) (s : GlobalState) (mx i : Nat) (hmx : mx < 2 ^ 31) (hi : i < 2 ^ 31)
    (h5 : st 5 = v32 mx) (h16 : st 16 = v32 i) (hgt : mx < i) :
    (fn.step env 15 st : StateT GlobalState PoisonOr _) s = .value (.inl (17, st), s) := by
  rw [Fn.step_code env fn nodes15]
  simp only [pick_cons, pick_nil]
  rw [h5, h16]
  simp only [node15, op]; cdt_denote
  simp only [sle_false (R32.of_nat hi) (R32.of_nat hmx) (by omega), Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb80`: `vec += base[i+1] - base[i]; limit[i] = vec - 1; vec <<= 1; i++`. -/
theorem step16 (st : St) (s : GlobalState) (i : Nat) (v x y : Int) (limit base : Pointer)
    (u : BitVec 32) (hi : i + 1 < 2 ^ 31) (h16 : st 16 = v32 i)
    (h1 : st 1 = (PoisonOr.value base : SLLVM.Ptr)) (h17 : st 17 = v32 v)
    (h0 : st 0 = (PoisonOr.value limit : SLLVM.Ptr))
    (hb64 : base.offset.toNat + 4 * (i + 1) < 2 ^ 64) (hl64 : limit.offset.toNat + 4 * i < 2 ^ 64)
    (hx : Bits s base.id (8 * (base.offset.toNat + 4 * (i + 1))) 32 (BitVec.ofInt 32 x))
    (hy : Bits s base.id (8 * (base.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 y))
    (hu : Bits s limit.id (8 * (limit.offset.toNat + 4 * i)) 32 u)
    (hxR : R32 x) (hyR : R32 y) (hxy : R32 (x - y)) (hvR : R32 v) (hw : R32 (v + (x - y)))
    (hw1 : R32 (v + (x - y) - 1)) :
    ∃ s', (fn.step env 16 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (15, Function.update (Function.update st 16 (v32 (i + 1 : Nat))) 17
        (v32 ((v + (x - y)) * 2))), s') ∧
      Stored s s' limit.id (8 * (limit.offset.toNat + 4 * i)) 32
        (BitVec.ofInt 32 (v + (x - y) - 1)) := by
  have hob := offset_word base.offset (i + 1) (by omega) hb64
  have hoy := offset_word base.offset i (by omega) (by omega)
  have hol := offset_word limit.offset i (by omega) hl64
  obtain ⟨s', hs, hS⟩ := store_at s limit.id
    (limit.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (limit.offset.toNat + 4 * i) 32 (BitVec.ofInt 32 (v + (x - y) - 1)) u hol hu
  refine ⟨s', ?_, hS⟩
  have hx' := load_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 ((i + 1 : Nat) : Int)) *
      BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * (i + 1)) 32 _ hob hx
  have hy' := load_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * i) 32 _ hoy hy
  have ho1 : (BitVec.ofInt 32 x).ssubOverflow (BitVec.ofInt 32 y) = false :=
    ssubOverflow_ofInt hxR hyR hxy
  have ho2 : (BitVec.ofInt 32 v).saddOverflow (BitVec.ofInt 32 (x - y)) = false :=
    saddOverflow_ofInt hvR hxy hw
  have ho3 : (BitVec.ofInt 32 (v + (x - y))).ssubOverflow (BitVec.ofInt 32 1) = false :=
    ssubOverflow_ofInt hw ⟨by decide, by decide⟩ hw1
  rw [Fn.step_code env fn nodes16]
  simp only [pick_cons, pick_nil]
  rw [h16, h1, h17, h0]
  simp only [node16, op]; cdt_denote
  simp only [saddOverflow_one_nat hi, add_one_nat, Bool.false_eq_true, ite_false, ptradd_val, hx',
    hy', PoisonOr.value_bind]
  simp only [ho1, sub_ofInt, ho2, add_ofInt, ho3, hs, shl_one_ok, Bool.false_eq_true, ite_false,
    PoisonOr.value_bind, shl_ofInt_one, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_cons, write_nil]
  rfl

/-- `bb96`: `i = minLen + 1`, on to `bb98`. -/
theorem step17 (st : St) (s : GlobalState) (mn : Nat) (hmn : mn + 1 < 2 ^ 31)
    (h4 : st 4 = v32 mn) :
    (fn.step env 17 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (18, Function.update st 18 (v32 (mn + 1 : Nat))), s) := by
  rw [Fn.step_code env fn nodes17]
  simp only [pick_cons, pick_nil]
  rw [h4]
  simp only [node17, op]; cdt_denote
  simp only [saddOverflow_one_nat hmn, add_one_nat, Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb98` with `i <= maxLen`: on to `bb100`. -/
theorem step18_le (st : St) (s : GlobalState) (mx i : Nat) (hmx : mx < 2 ^ 31) (hi : i < 2 ^ 31)
    (h5 : st 5 = v32 mx) (h18 : st 18 = v32 i) (hle : i ≤ mx) :
    (fn.step env 18 st : StateT GlobalState PoisonOr _) s = .value (.inl (19, st), s) := by
  rw [Fn.step_code env fn nodes18]
  simp only [pick_cons, pick_nil]
  rw [h5, h18]
  simp only [node18, op]; cdt_denote
  simp only [sle_true (R32.of_nat hi) (R32.of_nat hmx) (by omega), ite_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb98` with `i > maxLen`: on to `bb115`. -/
theorem step18_gt (st : St) (s : GlobalState) (mx i : Nat) (hmx : mx < 2 ^ 31) (hi : i < 2 ^ 31)
    (h5 : st 5 = v32 mx) (h18 : st 18 = v32 i) (hgt : mx < i) :
    (fn.step env 18 st : StateT GlobalState PoisonOr _) s = .value (.inl (20, st), s) := by
  rw [Fn.step_code env fn nodes18]
  simp only [pick_cons, pick_nil]
  rw [h5, h18]
  simp only [node18, op]; cdt_denote
  simp only [sle_false (R32.of_nat hi) (R32.of_nat hmx) (by omega), Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb100`: `base[i] = ((limit[i-1] + 1) << 1) - base[i]; i++`. -/
theorem step19 (st : St) (s : GlobalState) (i : Nat) (x y : Int) (limit base : Pointer)
    (hi1 : 1 ≤ i) (hi : i + 1 < 2 ^ 31) (h18 : st 18 = v32 i)
    (h0 : st 0 = (PoisonOr.value limit : SLLVM.Ptr)) (h1 : st 1 = (PoisonOr.value base : SLLVM.Ptr))
    (hl64 : limit.offset.toNat + 4 * i < 2 ^ 64) (hb64 : base.offset.toNat + 4 * i < 2 ^ 64)
    (hx : Bits s limit.id (8 * (limit.offset.toNat + 4 * (i - 1))) 32 (BitVec.ofInt 32 x))
    (hy : Bits s base.id (8 * (base.offset.toNat + 4 * i)) 32 (BitVec.ofInt 32 y))
    (hxR : R32 x) (hyR : R32 y) (hx1 : R32 (x + 1)) (hx2 : R32 ((x + 1) * 2))
    (hr : R32 ((x + 1) * 2 - y)) :
    ∃ s', (fn.step env 19 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (18, Function.update st 18 (v32 (i + 1 : Nat))), s') ∧
      Stored s s' base.id (8 * (base.offset.toNat + 4 * i)) 32
        (BitVec.ofInt 32 ((x + 1) * 2 - y)) := by
  have hob := offset_word base.offset i (by omega) hb64
  obtain ⟨s', hs, hS⟩ := store_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * i) 32 (BitVec.ofInt 32 ((x + 1) * 2 - y)) _ hob hy
  refine ⟨s', ?_, hS⟩
  have hx' := load_at s limit.id
    (limit.offset + BitVec.signExtend 64 (BitVec.ofInt 32 ((i - 1 : Nat) : Int)) *
      BitVec.ofInt 64 4)
    (limit.offset.toNat + 4 * (i - 1)) 32 _ (offset_word _ _ (by omega) (by omega)) hx
  have hy' := load_at s base.id
    (base.offset + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4)
    (base.offset.toNat + 4 * i) 32 _ hob hy
  have ho1 : (BitVec.ofInt 32 x).saddOverflow (BitVec.ofInt 32 1) = false :=
    saddOverflow_ofInt hxR ⟨by decide, by decide⟩ hx1
  have ho2 : (BitVec.ofInt 32 ((x + 1) * 2)).ssubOverflow (BitVec.ofInt 32 y) = false :=
    ssubOverflow_ofInt hx2 hyR hr
  rw [Fn.step_code env fn nodes19]
  simp only [pick_cons, pick_nil]
  rw [h18, h0, h1]
  simp only [node19, op]; cdt_denote
  simp only [ssubOverflow_one_nat hi1 (by omega), sub_one_nat i hi1, saddOverflow_one_nat hi,
    add_one_nat, Bool.false_eq_true, ite_false, ptradd_val, hx', hy', PoisonOr.value_bind]
  simp only [ho1, add_ofInt, shl_one_ok, shl_ofInt_one, ho2, sub_ofInt, hs, Bool.false_eq_true,
    ite_false, PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_cons, write_nil]
  rfl

/-- `bb115`: on to the `ret` node. -/
theorem step20 (st : St) (s : GlobalState) :
    (fn.step env 20 st : StateT GlobalState PoisonOr _) s = .value (.inl (21, st), s) := by
  rw [Fn.step_code env fn nodes20]
  simp only [pick_nil]
  simp only [node20, op]; cdt_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

theorem step21 (st : St) (s : GlobalState) :
    (fn.step env 21 st : StateT GlobalState PoisonOr _) s = .value (.inr .nil, s) := by
  rw [Fn.step_ret env fn nodes21]
  rfl

end

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

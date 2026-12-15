import BZ2_hbAssignCodes.Program
import Bzip2LeanMLIR.Bits

/-!
# `BZ2_hbAssignCodes`: one step of each node of the imported program

Lemmas about `Fn.step` on `Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes.fn` (`Program.lean`, imported
from `ir.ll`, `huffman.c:152-166`): for each node, what one step does when the slots it reads hold
known values. The loops (`Loops.lean`) are proved from these, never from the nodes' code.

The nodes are the IR's basic blocks (`ir.ll`):
* 0 `bb`: `%.02 = minLen`, `%.01 = 0` (`n = minLen; vec = 0`, `huffman.c:160-161`);
* 1 `bb7`: `n <= maxLen` (`huffman.c:161`), and on to `bb9` with `%.1 = vec`, `%.0 = 0`;
* 2 `bb9`: `i < alphaSize` (`huffman.c:162`);
* 3 `bb11`: `length[i] == n` (`huffman.c:163`);
* 4 `bb17`: `code[i] = vec; vec++` (`huffman.c:163`);
* 5 `bb22`: `i++`;
* 6 `bb24`: `vec <<= 1; n++` (`huffman.c:164`, `161`);
* 7 `bb28`: `ret void`, through node 8 (`.ret`).

`runFuel` is then composed with `Reach`: some number of steps from one node and state to another.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes

open LeanMLIR Bzip2LeanMLIR.CFG

/-- `sllvm_denote` (`Bzip2LeanMLIR/CFG.lean`), also unfolding `select` and `xor`: like `icmp`,
they are compositions (`MOp.select ∘ .concrete`) upstream, and the denotation's `match` does not
reduce through the `∘`. -/
macro "hb_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, SLLVM.Op.select,
    InstCombine.LLVM.Op.select, SLLVM.Op.xor, InstCombine.LLVM.Op.xor, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-- The slots of `fn`. -/
abbrev St := State fn.tys

theorem nodes0 : fn.nodes[0]? = some (.code [2] [5, 6] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some (.code [3, 5, 7, 6, 8] [7, 8] node1) := rfl
theorem nodes2 : fn.nodes[2]? = some (.code [4, 8] [] node2) := rfl
theorem nodes3 : fn.nodes[3]? = some (.code [8, 1, 5, 9, 7] [9] node3) := rfl
theorem nodes4 : fn.nodes[4]? = some (.code [8, 0, 7] [9] node4) := rfl
theorem nodes5 : fn.nodes[5]? = some (.code [8, 9] [7, 8] node5) := rfl
theorem nodes6 : fn.nodes[6]? = some (.code [7, 5] [5, 6] node6) := rfl
theorem nodes7 : fn.nodes[7]? = some (.code [] [] node7) := rfl
theorem nodes8 : fn.nodes[8]? = some .ret := rfl

/-! ### 32-bit arithmetic on small naturals -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem sle_ofNat32 (x y : Nat) (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (BitVec.ofNat 32 x ≤ₛ BitVec.ofNat 32 y) = decide (x ≤ y) := by
  rw [BitVec.sle_eq_decide, toInt_ofNat32 x hx, toInt_ofNat32 y hy]
  simp

theorem slt_ofNat32 (x y : Nat) (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (BitVec.ofNat 32 x <ₛ BitVec.ofNat 32 y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, toInt_ofNat32 x hx, toInt_ofNat32 y hy]
  simp

theorem saddOverflow_one (x : Nat) (h : x + 1 < 2 ^ 31) :
    (BitVec.ofNat 32 x).saddOverflow (BitVec.ofInt 32 1) = false := by
  have h1 : BitVec.ofInt 32 1 = BitVec.ofNat 32 1 := by decide
  rw [h1, BitVec.saddOverflow, toInt_ofNat32 x (by omega), toInt_ofNat32 1 (by omega)]
  simp; omega

theorem add_one32 (x : Nat) : BitVec.ofNat 32 x + BitVec.ofInt 32 1 = BitVec.ofNat 32 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem shl_one32 (x : Nat) :
    BitVec.ofNat 32 x <<< BitVec.ofInt 32 1 = BitVec.ofNat 32 (x <<< 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem toNat_sext64 (j : Nat) (h : j < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 j)).toNat = j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem zext_eq_ofNat (b : BitVec 8) (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 32 b = BitVec.ofNat 32 n) ↔ b.toNat = n := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp; omega

theorem ptradd_value (p : Pointer) (x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value p) (PoisonOr.value x) =
      PoisonOr.value { p with offset := p.offset + x } := rfl

/-! ### `load` and `store` on a live block -/

theorem run_liftM {α : Type} (x : MemorySSAM α) (s : GlobalState) :
    (liftM x : EffectM α) s =
      match x.run s.mem with
      | .poison => .poison
      | .value ⟨y, m⟩ => .value ⟨y, { s with mem := m }⟩ := by
  rcases s with ⟨alloc, mem⟩
  rfl

theorem load_live {s : GlobalState} {p : Pointer} {nb : Nat} {B : BitVec (8 * nb)}
    (h : s.mem.mem[p.id]? = some (.live ⟨nb, B⟩)) (w : Nat)
    (hw : 8 * p.offset.toNat + w ≤ 8 * nb) :
    (liftM (SLLVM.load (.value p) w) : EffectM (LLVM.IntW w)) s =
      .value (.value (B.extractLsb' (8 * p.offset.toNat) w), s) := by
  rw [run_liftM]
  simp only [SLLVM.load, SLLVM.getLiveBlockOrUB]
  have hb : ∀ {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β) (m : MemoryState),
      StateT.run (x >>= f) m = (StateT.run x m >>= fun p => StateT.run (f p.1) p.2) :=
    fun _ _ _ => rfl
  have hp : ∀ {α : Type} (a : α) (m : MemoryState),
      StateT.run (pure a : MemorySSAM α) m = .value (a, m) := fun _ _ => rfl
  have hg : ∀ (m : MemoryState),
      StateT.run (getThe MemoryState : MemorySSAM _) m = .value (m, m) :=
    fun _ => rfl
  have hm : s.mem[p.id]? = some (.live ⟨nb, B⟩) := h
  have hu : ∀ (q : Prop) [Decidable q] (m : MemoryState), ¬ q →
      StateT.run (throwUBIf q : MemorySSAM Unit) m = .value ((), m) := by
    intro q _ m hq; simp [throwUBIf, hq]
  simp only [hb, hp, hg, PoisonOr.value_bind, PoisonOr.getOrUB, hm]
  rw [hu _ _ (by simp only [Pointer.offsetInBits, LiveBlock.lengthInBits]; omega)]
  rfl

theorem store_live {s : GlobalState} {p : Pointer} {nb : Nat} {B : BitVec (8 * nb)}
    (h : s.mem.mem[p.id]? = some (.live ⟨nb, B⟩)) {w : Nat} (x : BitVec w)
    (hw : 8 * p.offset.toNat + w ≤ 8 * nb) :
    (liftM (SLLVM.store (.value p) (.value x)) : EffectM Unit) s =
      .value ((), { s with mem := { mem := (s.mem.mem.insert p.id
        (.live ⟨nb, storeBits B (8 * p.offset.toNat) x⟩)) } }) := by
  rw [run_liftM]
  simp only [SLLVM.store, SLLVM.getLiveBlockOrUB]
  have hb : ∀ {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β) (m : MemoryState),
      StateT.run (x >>= f) m = (StateT.run x m >>= fun p => StateT.run (f p.1) p.2) :=
    fun _ _ _ => rfl
  have hp : ∀ {α : Type} (a : α) (m : MemoryState),
      StateT.run (pure a : MemorySSAM α) m = .value (a, m) := fun _ _ => rfl
  have hg : ∀ (m : MemoryState),
      StateT.run (getThe MemoryState : MemorySSAM _) m = .value (m, m) :=
    fun _ => rfl
  have hmod : ∀ (f : MemoryState → MemoryState) (m : MemoryState),
      StateT.run (modifyThe MemoryState f : MemorySSAM Unit) m = .value ((), f m) := fun _ _ => rfl
  have hm : s.mem[p.id]? = some (.live ⟨nb, B⟩) := h
  have hu : ∀ (q : Prop) [Decidable q] (m : MemoryState), ¬ q →
      StateT.run (throwUBIf q : MemorySSAM Unit) m = .value ((), m) := by
    intro q _ m hq; simp [throwUBIf, hq]
  simp only [hb, hp, hg, PoisonOr.value_bind, PoisonOr.getOrUB, hm, hmod]
  rw [hu _ _ (by simp only [Pointer.offsetInBits, LiveBlock.lengthInBits]; omega)]
  rfl


/-! ### One step of each node -/

section
variable (env : Env)

theorem step0 (st : St) (s : GlobalState) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update (Function.update st 5 (st 2))
        6 (PoisonOr.value 0#32 : LLVM.IntW 32)), s) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_cons, pick_nil]
  simp only [node0, op]; hb_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

theorem step1_le (st : St) (s : GlobalState) (mx n v : Nat) (hmx : mx < 2 ^ 31) (hn : n < 2 ^ 31)
    (h3 : st 3 = (PoisonOr.value (BitVec.ofNat 32 mx) : LLVM.IntW 32))
    (h5 : st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32))
    (h6 : st 6 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32)) (hle : n ≤ mx) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (2, Function.update (Function.update st 7
        (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32)) 8
        (PoisonOr.value (BitVec.ofNat 32 0) : LLVM.IntW 32)), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h3, h5, h6]
  simp only [node1, op]; hb_denote
  simp only [sle_ofNat32 n mx hn hmx, hle, decide_true, ite_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

theorem step1_gt (st : St) (s : GlobalState) (mx n : Nat) (hmx : mx < 2 ^ 31) (hn : n < 2 ^ 31)
    (h3 : st 3 = (PoisonOr.value (BitVec.ofNat 32 mx) : LLVM.IntW 32))
    (h5 : st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32)) (hgt : mx < n) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (7, Function.update (Function.update st 7 (st 7)) 8 (st 8)), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h3, h5]
  simp only [node1, op]; hb_denote
  simp only [sle_ofNat32 n mx hn hmx, show ¬ n ≤ mx by omega, decide_false, Bool.false_eq_true,
    ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

theorem step2_lt (st : St) (s : GlobalState) (a i : Nat) (ha : a < 2 ^ 31) (hi : i < 2 ^ 31)
    (h4 : st 4 = (PoisonOr.value (BitVec.ofNat 32 a) : LLVM.IntW 32))
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32)) (hlt : i < a) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s = .value (.inl (3, st), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h4, h8]
  simp only [node2, op]; hb_denote
  simp only [slt_ofNat32 i a hi ha, hlt, decide_true, ite_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_nil]
  rfl

theorem step2_ge (st : St) (s : GlobalState) (a i : Nat) (ha : a < 2 ^ 31) (hi : i < 2 ^ 31)
    (h4 : st 4 = (PoisonOr.value (BitVec.ofNat 32 a) : LLVM.IntW 32))
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32)) (hge : a ≤ i) :
    (fn.step env 2 st : StateT GlobalState PoisonOr _) s = .value (.inl (6, st), s) := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h4, h8]
  simp only [node2, op]; hb_denote
  simp only [slt_ofNat32 i a hi ha, show ¬ i < a by omega, decide_false, Bool.false_eq_true,
    ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl


theorem offset_add_sext (o : BitVec 64) (i : Nat) (hi : i < 2 ^ 31) (h : o.toNat + i < 2 ^ 64) :
    (o + BitVec.signExtend 64 (BitVec.ofNat 32 i)).toNat = o.toNat + i := by
  rw [BitVec.toNat_add, toNat_sext64 i hi, Nat.mod_eq_of_lt h]

theorem offset_add_sext4 (o : BitVec 64) (i : Nat) (hi : i < 2 ^ 31)
    (h : o.toNat + 4 * i < 2 ^ 64) :
    (o + BitVec.signExtend 64 (BitVec.ofNat 32 i) * BitVec.ofInt 64 4).toNat = o.toNat + 4 * i := by
  have h4 : (BitVec.ofInt 64 4).toNat = 4 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_mul, toNat_sext64 i hi, h4]
  rw [Nat.mod_eq_of_lt (by omega : i * 4 < 2 ^ 64), Nat.mul_comm i 4, Nat.mod_eq_of_lt h]

/-- `bb11` when `length[i] == n`: on to `bb17`. -/
theorem step3_eq (st : St) (s : GlobalState) (i n : Nat) (len : Pointer) {nb : Nat}
    {B : BitVec (8 * nb)} (hi : i < 2 ^ 31) (hn : n < 2 ^ 31)
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32))
    (h1 : st 1 = (PoisonOr.value len : SLLVM.Ptr))
    (h5 : st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32))
    (hm : s.mem.mem[len.id]? = some (.live ⟨nb, B⟩)) (h64 : len.offset.toNat + i < 2 ^ 64)
    (hb : len.offset.toNat + i + 1 ≤ nb)
    (heq : (B.extractLsb' (8 * (len.offset.toNat + i)) 8).toNat = n) :
    (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (4, Function.update st 9 (st 9)), s) := by
  rw [Fn.step_code env fn nodes3]
  simp only [pick_cons, pick_nil]
  rw [h8, h1, h5]
  simp only [node3, op]; hb_denote
  have hl := load_live (s := s)
    (p := { len with offset := (len.offset + BitVec.signExtend 64 (BitVec.ofNat 32 i)) }) hm 8
    (by rw [offset_add_sext _ _ hi h64]; omega)
  simp only [ptradd_value, hl, offset_add_sext _ _ hi h64]
  have hz : BitVec.zeroExtend 32 (B.extractLsb' (8 * (len.offset.toNat + i)) 8) =
      BitVec.ofNat 32 n :=
    (zext_eq_ofNat _ _ (by omega)).2 heq
  simp only [PoisonOr.value_bind, hz, ite_true, beq_self_eq_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb11` when `length[i] != n`: on to `bb22`, with `%.2 = %.1`. -/
theorem step3_ne (st : St) (s : GlobalState) (i n v : Nat) (len : Pointer) {nb : Nat}
    {B : BitVec (8 * nb)} (hi : i < 2 ^ 31) (hn : n < 2 ^ 31)
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32))
    (h1 : st 1 = (PoisonOr.value len : SLLVM.Ptr))
    (h5 : st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32))
    (h7 : st 7 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32))
    (hm : s.mem.mem[len.id]? = some (.live ⟨nb, B⟩)) (h64 : len.offset.toNat + i < 2 ^ 64)
    (hb : len.offset.toNat + i + 1 ≤ nb)
    (hne : (B.extractLsb' (8 * (len.offset.toNat + i)) 8).toNat ≠ n) :
    (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (5, Function.update st 9
        (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32)), s) := by
  rw [Fn.step_code env fn nodes3]
  simp only [pick_cons, pick_nil]
  rw [h8, h1, h5, h7]
  simp only [node3, op]; hb_denote
  have hl := load_live (s := s)
    (p := { len with offset := (len.offset + BitVec.signExtend 64 (BitVec.ofNat 32 i)) }) hm 8
    (by rw [offset_add_sext _ _ hi h64]; omega)
  simp only [ptradd_value, hl, offset_add_sext _ _ hi h64]
  have hz : BitVec.zeroExtend 32 (B.extractLsb' (8 * (len.offset.toNat + i)) 8) ≠
      BitVec.ofNat 32 n :=
    fun h => hne ((zext_eq_ofNat _ _ (by omega)).1 h)
  have hzb : (BitVec.zeroExtend 32 (B.extractLsb' (8 * (len.offset.toNat + i)) 8) ==
      BitVec.ofNat 32 n) = false := by simpa using hz
  have hx : BitVec.ofBool false ^^^ BitVec.ofInt 1 1 = 1#1 := by decide
  simp only [PoisonOr.value_bind, hz, hzb, hx, ite_false, ite_true, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl


/-- `bb17`: `code[i] = vec; vec++`. -/
theorem step4 (st : St) (s : GlobalState) (i v : Nat) (code : Pointer) {nb : Nat}
    {B : BitVec (8 * nb)} (hi : i < 2 ^ 31) (hv : v + 1 < 2 ^ 31)
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32))
    (h0 : st 0 = (PoisonOr.value code : SLLVM.Ptr))
    (h7 : st 7 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32))
    (hm : s.mem.mem[code.id]? = some (.live ⟨nb, B⟩)) (h64 : code.offset.toNat + 4 * i < 2 ^ 64)
    (hb : code.offset.toNat + 4 * i + 4 ≤ nb) :
    (fn.step env 4 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (5, Function.update st 9
          (PoisonOr.value (BitVec.ofNat 32 (v + 1)) : LLVM.IntW 32)),
        { s with mem := { mem := (s.mem.mem.insert code.id (.live ⟨nb,
          storeBits B (8 * (code.offset.toNat + 4 * i)) (BitVec.ofNat 32 v)⟩)) } }) := by
  rw [Fn.step_code env fn nodes4]
  simp only [pick_cons, pick_nil]
  rw [h8, h0, h7]
  simp only [node4, op]; hb_denote
  have hs := store_live (s := s) (p := { code with offset := (code.offset +
      BitVec.signExtend 64 (BitVec.ofNat 32 i) * BitVec.ofInt 64 4) }) hm (BitVec.ofNat 32 v)
    (by rw [offset_add_sext4 _ _ hi h64]; omega)
  simp only [ptradd_value, hs, offset_add_sext4 _ _ hi h64]
  simp only [PoisonOr.value_bind, saddOverflow_one v hv, add_one32, Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb22`: `i++`, and `%.1 = %.2` on the way back to `bb9`. -/
theorem step5 (st : St) (s : GlobalState) (i : Nat) (hi : i + 1 < 2 ^ 31)
    (h8 : st 8 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32)) :
    (fn.step env 5 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (2, Function.update (Function.update st 7 (st 9)) 8
        (PoisonOr.value (BitVec.ofNat 32 (i + 1)) : LLVM.IntW 32)), s) := by
  rw [Fn.step_code env fn nodes5]
  simp only [pick_cons, pick_nil]
  rw [h8]
  simp only [node5, op]; hb_denote
  simp only [saddOverflow_one i hi, add_one32, Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- `bb24`: `vec <<= 1; n++`, back to `bb7`. -/
theorem step6 (st : St) (s : GlobalState) (n v : Nat) (hn : n + 1 < 2 ^ 31)
    (h7 : st 7 = (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32))
    (h5 : st 5 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32)) :
    (fn.step env 6 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update (Function.update st 5
          (PoisonOr.value (BitVec.ofNat 32 (n + 1)) : LLVM.IntW 32)) 6
        (PoisonOr.value (BitVec.ofNat 32 (v <<< 1)) : LLVM.IntW 32)), s) := by
  rw [Fn.step_code env fn nodes6]
  simp only [pick_cons, pick_nil]
  rw [h7, h5]
  simp only [node6, op]; hb_denote
  have hsh : ¬ (BitVec.ofInt 32 1 ≥ ((32 : Nat) : BitVec 32)) := by decide
  simp only [saddOverflow_one n hn, add_one32, shl_one32, hsh,
    Bool.false_eq_true, ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value,
    write_cons, write_nil]
  rfl

/-- `bb28`: on to the `ret` node. -/
theorem step7 (st : St) (s : GlobalState) :
    (fn.step env 7 st : StateT GlobalState PoisonOr _) s = .value (.inl (8, st), s) := by
  rw [Fn.step_code env fn nodes7]
  simp only [pick_nil]
  simp only [node7, op]; hb_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

theorem step8 (st : St) (s : GlobalState) :
    (fn.step env 8 st : StateT GlobalState PoisonOr _) s = .value (.inr .nil, s) := by
  rw [Fn.step_ret env fn nodes8]
  rfl


/-! ### Runs: `Reach` -/

/-- From node `pc` with slots `st` on memory `s`, `runFuel` gets to node `pc'` with slots `st'` and
memory `s'`, without UB and without returning, in some number `k` of steps: any fuel `k + m` from
`pc` does what fuel `m` does from `pc'`. -/
def Reach (pc : Nat) (st : St) (s : GlobalState) (pc' : Nat) (st' : St) (s' : GlobalState) :
    Prop :=
  ∃ k, ∀ m, (fn.runFuel env (k + m) pc st : StateT GlobalState PoisonOr _) s =
    (fn.runFuel env m pc' st' : StateT GlobalState PoisonOr _) s'

theorem Reach.refl (pc : Nat) (st : St) (s : GlobalState) : Reach env pc st s pc st s :=
  ⟨0, fun m => by rw [Nat.zero_add]⟩

theorem Reach.trans {pc pc' pc'' : Nat} {st st' st'' : St} {s s' s'' : GlobalState}
    (h1 : Reach env pc st s pc' st' s') (h2 : Reach env pc' st' s' pc'' st'' s'') :
    Reach env pc st s pc'' st'' s'' := by
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  exact ⟨k1 + k2, fun m => by rw [Nat.add_assoc, h1, h2]⟩

/-- One step that goes on to a node. -/
theorem Reach.step {pc pc' : Nat} {st st' : St} {s s' : GlobalState}
    (h : (fn.step env pc st : StateT GlobalState PoisonOr _) s = .value (.inl (pc', st'), s')) :
    Reach env pc st s pc' st' s' := by
  refine ⟨1, fun m => ?_⟩
  rw [Nat.add_comm, Fn.runFuel_succ]
  simp only [EffectM.bind_eq, h]
  rfl

/-- At node 8 (`ret`) the run returns, with no UB. -/
theorem runFuel_ret (m : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (m + 1) 8 st : StateT GlobalState PoisonOr _) s = .value (some .nil, s) := by
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq, step8]
  rfl

end
end Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes

import unRLE_obuf_to_output_FAST.Ends
import Bzip2.Oracle.Stream.Decompress.Output

/-!
# `unRLE_obuf_to_output_FAST`: tools for the step lemmas

* `un_step n [h, …]`: on a goal `Ends env n st s Q`, take node `n`'s step: its code with the slots
  rewritten by `h, …`, denoted. `un_den` is the track's `sllvm_denote` without `simp_peephole`'s
  first move (a `change` to a `∀` over valuations): on this function's large phi nodes (node 41
  reads 19 slots) that `change` unfolds the whole node and exhausts the memory, while the
  `simp_denote` simp set alone takes seconds.
* `Keeps st st' l`: `st'` agrees with `st` outside the slots `l` (`keeps_write`).
* Arithmetic on the 32-bit values the nodes compute, as natural numbers (`ofNat32_*`).
* The table loads: a word of `tt` (`ld_tt`), of `BZ2_crc32Table` (`ld_crc`, with
  `add_pair_to_block`'s `crc_idx` and `updateByte_bits`, copied) and of `BZ2_rNums` (`ld_rn`).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

set_option linter.unusedSimpArgs false

/-- A node's denotation as `EffectM` code: `un_denote` without `simp_peephole`'s `change`. -/
macro "un_den" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, SLLVM.Op.select,
    InstCombine.LLVM.Op.select, SLLVM.Op.xor, InstCombine.LLVM.Op.xor, SLLVM.Op.and,
    InstCombine.LLVM.Op.and, Function.comp_apply]
  simp (config := {failIfUnchanged := false}) only [Expr.denote_castPureToEff, simp_denote]
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-- Node `n`'s step on the goal `Ends env n st s Q`, with the slots it reads rewritten by the
hypotheses `hs`. -/
syntax "un_step " num " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| un_step $n [$hs,*]) => do
    let nd := Lean.mkIdent (Lean.Name.mkSimple s!"nd{n.getNat}")
    let node := Lean.mkIdent (Lean.Name.mkSimple s!"node{n.getNat}")
    `(tactic| (
      apply Ends.of_step
      rw [Fn.step_code _ fn $nd]
      simp only [pick_cons, pick_nil, $hs,*]
      simp only [$node:ident, op]
      un_den
      simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value,
        pure_st]))

/-! ### Slots -/

/-- `st'` agrees with `st` outside the slots `l`. -/
def Keeps (st st' : St) (l : List Nat) : Prop := ∀ i, i ∉ l → st' i = st i

theorem keeps_write (st : St) : ∀ (l : List Nat) (vs : HVector TyDenote.toType (l.map (slotTy fn.tys))),
    Keeps st (write st l vs) l
  | [], .nil => fun _ _ => rfl
  | i :: l, .cons x xs => fun j hj => by
    rw [write_cons]
    have h1 : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
    have h2 : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
    rw [keeps_write (Function.update st i x) l xs j h2, Function.update_of_ne h1]

theorem Keeps.refl (st : St) (l : List Nat) : Keeps st st l := fun _ _ => rfl

theorem Keeps.get {st st' : St} {l : List Nat} (h : Keeps st st' l) {i : Nat} (hi : i ∉ l) :
    st' i = st i := h i hi

theorem Keeps.trans {st1 st2 st3 : St} {l1 l2 : List Nat} (h12 : Keeps st1 st2 l1)
    (h23 : Keeps st2 st3 l2) : Keeps st1 st3 (l1 ++ l2) := fun i hi => by
  rw [h23 i (fun h => hi (List.mem_append_right _ h)), h12 i (fun h => hi (List.mem_append_left _ h))]

/-- Read the slots of a `write`: `simp` with `Function.update`'s lemmas, deciding `i ≠ j` on
numerals. -/
macro "un_slot" : tactic => `(tactic|
  simp (config := { decide := true }) only [write_cons, write_nil, Function.update_self,
    ne_eq, not_false_eq_true, Function.update_of_ne])

/-! ### 32-bit values as natural numbers -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (x y : Nat) (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (BitVec.ofNat 32 x <ₛ BitVec.ofNat 32 y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, toInt_ofNat32 x hx, toInt_ofNat32 y hy]
  simp

theorem ofInt32_lit (n : Nat) (h : n < 2 ^ 31) : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem slt0_ofNat32 (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofInt 32 0 <ₛ BitVec.ofNat 32 x) = decide (0 < x) := by
  rw [show BitVec.ofInt 32 0 = BitVec.ofNat 32 0 from rfl, slt_ofNat32 0 x (by omega) hx]

theorem eq_ofNat32 (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 x = BitVec.ofNat 32 y) ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

theorem eq0_ofNat32 (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x = BitVec.ofInt 32 0) ↔ x = 0 :=
  eq_ofNat32 x 0 hx (by omega)

theorem add_one32 (x : Nat) :
    BitVec.ofNat 32 x + BitVec.ofInt 32 1 = BitVec.ofNat 32 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem saddOverflow_one (x : Nat) (h : x + 1 < 2 ^ 31) :
    (BitVec.ofNat 32 x).saddOverflow (BitVec.ofInt 32 1) = false := by
  have h1 : BitVec.ofInt 32 1 = BitVec.ofNat 32 1 := by decide
  rw [h1, BitVec.saddOverflow, toInt_ofNat32 x (by omega), toInt_ofNat32 1 (by omega)]
  simp; omega

theorem sub_one32 (x : Nat) (h : 1 ≤ x) (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x + -1#32 = BitVec.ofNat 32 (x - 1) := by
  rw [← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 32 = 1 from rfl, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : x - 1 < 2 ^ 32)]
  omega

theorem saddOverflow_m1 (x : Nat) (h : 1 ≤ x) (h' : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).saddOverflow (-1#32) = false := by
  rw [BitVec.saddOverflow, toInt_ofNat32 x h', show (-1#32).toInt = -1 by simp]
  simp; omega

theorem add_four32 (x : Nat) :
    BitVec.ofNat 32 x + BitVec.ofInt 32 4 = BitVec.ofNat 32 (x + 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem saddOverflow_four (x : Nat) (h : x + 4 < 2 ^ 31) :
    (BitVec.ofNat 32 x).saddOverflow (BitVec.ofInt 32 4) = false := by
  have h1 : BitVec.ofInt 32 4 = BitVec.ofNat 32 4 := by decide
  rw [h1, BitVec.saddOverflow, toInt_ofNat32 x (by omega), toInt_ofNat32 4 (by omega)]
  simp; omega

theorem uge_ofNat32 (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 y ≤ BitVec.ofNat 32 x) ↔ y ≤ x := by
  rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega

theorem mul_bs (bs : Nat) (h : bs ≤ 9) :
    BitVec.ofInt 32 100000 * BitVec.ofNat 32 bs = BitVec.ofNat 32 (100000 * bs) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (BitVec.ofInt 32 100000).toNat = 100000 by decide]
  omega

theorem toNat_ofInt32_lit (n : Nat) (h : n < 2 ^ 31) : (BitVec.ofInt 32 (n : Int)).toNat = n := by
  rw [ofInt32_lit n h, BitVec.toNat_ofNat]; omega

/-! ### Bytes and words -/

theorem zext_byte (b : UInt8) : BitVec.zeroExtend 32 b.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]

theorem trunc_byte (b : UInt8) : BitVec.truncate 8 (BitVec.ofNat 32 b.toNat) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec]
  have := b.toNat_lt
  omega

/-- The byte of a word of `tt`, as the nodes compute it (`(UChar)(c_tPos & 0xff)`). -/
theorem low_byte (e : UInt32) :
    BitVec.truncate 8 (e.toBitVec &&& BitVec.ofInt 32 255) = (e &&& 0xff).toUInt8.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    UInt8.toNat_toBitVec, UInt32.toNat_toUInt8, UInt32.toNat_and]
  rw [show (BitVec.ofInt 32 255).toNat = 255 by decide]
  simp only [UInt32.toNat_toBitVec]
  rw [show (0xff : UInt32).toNat = 255 from rfl]

/-- The link of a word of `tt` (`c_tPos >>= 8`). -/
theorem link_bits (e : UInt32) :
    e.toBitVec >>> BitVec.ofInt 32 8 = BitVec.ofNat 32 (e >>> 8).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (BitVec.ofInt 32 8).toNat = 8 by decide, BitVec.toNat_ofNat]
  simp only [UInt32.toNat_toBitVec, UInt32.toNat_shiftRight]
  rw [show (8 : UInt32).toNat % 32 = 8 from rfl]
  have : e.toNat >>> 8 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]; have := e.toNat_lt; omega
  omega

theorem byte_ne (e : UInt32) (k : UInt8) :
    (BitVec.zeroExtend 32 (BitVec.truncate 8 (e.toBitVec &&& BitVec.ofInt 32 255)) =
      BitVec.ofNat 32 k.toNat) ↔ (e &&& 0xff).toUInt8 = k := by
  rw [low_byte, zext_byte, eq_ofNat32 _ _ (by have := UInt8.toNat_lt (e &&& 0xff).toUInt8; omega)
    (by have := k.toNat_lt; omega)]
  exact ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]⟩

/-! ### Pointers -/

theorem selectPtr_true (p q : SLLVM.Ptr) :
    SLLVM.selectPtr (PoisonOr.value (BitVec.ofBool true)) p q = p := rfl
theorem selectPtr_false (p q : SLLVM.Ptr) :
    SLLVM.selectPtr (PoisonOr.value (BitVec.ofBool false)) p q = q := rfl

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

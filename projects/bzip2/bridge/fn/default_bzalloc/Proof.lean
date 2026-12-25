import Bzip2.Bridge.Proofs.Ops
import Bzip2.Bridge.Link
import fn.default_bzalloc.Lifted
import fn.default_bzalloc.Spec

/-!
# Safety and termination of `default_bzalloc` (`bzlib.c:101-106`)

The lifted function is one block (`bzlib.c:103-104`): `mul nsw` of `items` and `size`, `sext` to
64 bits, `callExt E "malloc"`, and `ret`. One unit of fuel runs it. The theorems assume that
the two integers are fully defined, that their product does not overflow, and that `malloc`
returns a pointer. `fn/default_bzalloc/Example.lean` shows the run stopping with undefined
behaviour when any one of these fails.
-/

namespace Bzip2.Bridge.Fn.default_bzalloc

open Bzip2.Bridge

/-- `NoOverflow` is the absence of the `nsw` overflow of the IR's `mul`. -/
theorem no_smulOverflow {x y : BitVec 32} (hov : NoOverflow x y) :
    ¬ BitVec.smulOverflow x y = true := by
  simp only [BitVec.smulOverflow, NoOverflow] at hov ⊢
  have := hov.1; have := hov.2
  simp only [Nat.add_one_sub_one, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt]
  omega

/-- The `mul nsw` of `bzlib.c:103` on fully defined `int`s (any tag) whose product is an `int`. -/
theorem run_mul_items (a b : Bits 32) (ha : a.mask = BitVec.allOnes 32)
    (hb : b.mask = BitVec.allOnes 32) (hov : NoOverflow a.val b.val) (m : Mem) :
    (mul true false a b).run m = .ok (Bits.ofBitVec (a.val * b.val), m) := by
  simp only [mul, ha, hb, and_self, ↓reduceIte, no_smulOverflow hov, Bool.false_eq_true,
    and_false]
  rfl

/-- The IR's `sext` of the product is `bytes`, the product converted to `size_t`. -/
theorem sext_product {x y : BitVec 32} (hov : NoOverflow x y) :
    (Bits.ofBitVec (x * y)).signExtend 64 = Bits.ofBitVec (bytes x y) := by
  rw [Bits.signExtend_ofBitVec, bytes, BitVec.signExtend,
    BitVec.toInt_mul_of_not_smulOverflow (no_smulOverflow hov)]

/-- One block suffices, with any extra fuel: the result and memory are `malloc`'s. -/
theorem default_bzalloc_returns (E : Env) (m : Mem) (op : Ptr) (a b : Bits 32)
    (_hs : StackRoom E m 0) (ha : a.mask = BitVec.allOnes 32) (hb : b.mask = BitVec.allOnes 32)
    (hov : NoOverflow a.val b.val) (p : Ptr) (m' : Mem) (hm : Malloc E a.val b.val m p m') :
    ∀ fuel, (lifted E (fuel + 1) op a b).run m = .ok (p, m') := by
  intro fuel
  have hcall : (callExt E "malloc" [.int 64 (Bits.ofBitVec (bytes a.val b.val))]).run m =
      .ok (.ptr p, m') := by
    rw [run_callExt (by simp [ArgOk, Bits.ofBitVec])]
    exact hm
  simp only [lifted, Step.run, step, bb, run_bind, run_pure, run_mul_items a b ha hb hov m,
    sext_product hov, hcall, Val.run_asPtr]

/-- **L1: `default_bzalloc` is safe and terminates.** For any `opaque` (`op`), any fully
defined `items` and `size` whose product is an `int` (no signed overflow), and any memory in
which `malloc` of that product returns a pointer, the run returns after one block. -/
theorem default_bzalloc_safe (E : Env) (m : Mem) (op : Ptr) (a b : Bits 32)
    (hs : StackRoom E m 0) (ha : a.mask = BitVec.allOnes 32) (hb : b.mask = BitVec.allOnes 32)
    (hov : NoOverflow a.val b.val) (hm : ∃ p m', Malloc E a.val b.val m p m') :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) op a b).run m = .ok (r, m') := by
  obtain ⟨p, m', hm⟩ := hm
  exact ⟨1, fun fuel => ⟨p, m', default_bzalloc_returns E m op a b hs ha hb hov p m' hm fuel⟩⟩

/-- The lifted entry point meets the caller's specification with at least one unit of fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  intro op a b m hs ha hb hov ⟨p, m', hm⟩
  refine ⟨p, m', ?_, hm⟩
  have hrun := default_bzalloc_returns E m op a b hs ha hb hov p m' hm (fuel - 1)
  rw [Nat.sub_add_cancel hfuel] at hrun
  simp only [entry, run_bind, Val.run_asPtr, Val.run_asInt, hrun, run_pure]

/-- With the track's C library (`Libc.extAt`: `malloc` places its block with `place`), the
`malloc` precondition holds in every memory, and `default_bzalloc` returns `Libc.mallocAt`'s
pointer and memory: null, or a new heap object of `bytes items size` undefined bytes. -/
theorem default_bzalloc_libc (E : Env) (place : Placement) (other : String → List Val → M Val)
    (base : Nat) (hE : E.call "malloc" = fun args => Libc.extAt place other "malloc" args base)
    (m : Mem) (op : Ptr) (a b : Bits 32)
    (hs : StackRoom E m 0) (ha : a.mask = BitVec.allOnes 32) (hb : b.mask = BitVec.allOnes 32)
    (hov : NoOverflow a.val b.val) :
    ∃ p m', (Libc.mallocAt place (bytes a.val b.val) base).run m = .ok (p, m') ∧
      ∀ fuel, (lifted E (fuel + 1) op a b).run m = .ok (p, m') := by
  have hok : ∃ p m', (Libc.mallocAt place (bytes a.val b.val) base).run m = .ok (p, m') := by
    unfold Libc.mallocAt
    simp only [run_bind, run_get]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨p, m', hp⟩ := hok
  refine ⟨p, m', hp, default_bzalloc_returns E m op a b hs ha hb hov p m' ?_⟩
  have hx : (Libc.extAt place other "malloc" [.int 64 (Bits.ofBitVec (bytes a.val b.val))]
      base).run m = (do pure (Val.ptr (← Libc.mallocAt place (bytes a.val b.val) base)) :
        M Val).run m := rfl
  rw [Malloc, hE]
  simp only [hx, run_bind, hp, run_pure]

end Bzip2.Bridge.Fn.default_bzalloc

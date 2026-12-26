import Batteries.Tactic.OpenPrivate
import fn.mmed3.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Compress.MainSort

/-!
# `mmed3` (`blocksort.c:581-592`): the median of three bytes

The C sorts `a` and `b` (`blocksort.c:586`), then, if `b > c`, takes `c` and raises it to `a`
when `a > c` (`blocksort.c:587-590`). After `mem2reg` and `simplifycfg` this is one block of
four `select`s, each `UChar` comparison made on the operands zero-extended to `i32` and compared
signed (`icmp sgt`). For bytes these signed comparisons are the comparisons of the bytes as
natural numbers (`sgt_zext`), and the selected byte is the Oracle's
`med3 a b c = max (min a b) (min (max a b) c)` (`Bzip2.Oracle.Compress.MainSort.med3`, private).

The function reads no memory, calls nothing and allocates nothing: the memory is unchanged.
-/

namespace Bzip2.Bridge.Fn.mmed3

open Bzip2.Bridge
open private med3 from Bzip2.Oracle.Compress.MainSort

/-- `icmp sgt` of two bytes zero-extended to `i32` (`zext i8 ... to i32`) is the comparison of
the bytes as natural numbers: a zero-extended byte is a nonnegative `Int32`. -/
theorem sgt_zext (x y : Nat) (hx : x < 256) (hy : y < 256) :
    ((BitVec.ofNat 8 y).setWidth 32).slt ((BitVec.ofNat 8 x).setWidth 32) = decide (y < x) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := y) (by omega),
    Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := y) (by omega)]
  split <;> split <;> simp <;> omega

/-- `mmed3 (a, b, c)` on three fully defined bytes returns, after its single block, the fully
defined byte `med3 a b c` of the Oracle and leaves the memory as it was. -/
theorem mmed3_refines (E : Env) {m : Mem} (_hs : StackRoom E m 0) (a b c : Nat)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (fuel : Nat) :
    (lifted E (fuel + 1) (BitVec.ofNat 8 a) (BitVec.ofNat 8 b) (BitVec.ofNat 8 c)).run m =
      .ok (BitVec.ofNat 8 (med3 a b c), m) := by
  simp only [lifted, run_step_succ, step, bb, run_bind, bits_simp, Bits.run_select,
    run_pure, sgt_zext a b ha hb]
  by_cases h : b < a
  · simp only [h, decide_true, ↓reduceIte, sgt_zext a c ha hc, sgt_zext b c hb hc]
    simp only [decide_eq_true_eq]
    split_ifs <;> first
      | rw [show med3 a b c = a by unfold med3; omega]
      | rw [show med3 a b c = b by unfold med3; omega]
      | rw [show med3 a b c = c by unfold med3; omega]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, sgt_zext a c ha hc,
      sgt_zext b c hb hc]
    simp only [decide_eq_true_eq]
    split_ifs <;> first
      | rw [show med3 a b c = a by unfold med3; omega]
      | rw [show med3 a b c = b by unfold med3; omega]
      | rw [show med3 a b c = c by unfold med3; omega]

end Bzip2.Bridge.Fn.mmed3

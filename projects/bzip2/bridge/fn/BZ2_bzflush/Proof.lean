import fn.BZ2_bzflush.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Stdio

/-!
# `BZ2_bzflush` refines `Bzip2.Oracle.Stdio.bzflush` (`bzlib.c:1509-1513`)

The C ignores its argument and returns 0. The lifted function is one block that returns the
constant: it reads no memory, writes none and calls nothing.

* `BZ2_bzflush_returns`: for any pointer, the run returns 0 and leaves the memory as it was.
* `BZ2_bzflush_refines` (L2): the result is the value of the oracle's reply, for every handle and
  allocator the oracle may be given, and whatever memory said of them before the call, it says of
  the reply's handle, file and allocator after it.
* `BZ2_bzflush_safe` (L1): no undefined behaviour, and the function returns.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzflush

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Oracle.Stdio (File Handle bzflush)

/-- **The run.** In any `Env`, from any memory `m`, for any pointer `arg` (null, dangling and
invalid ones included) and with one block of fuel or more, the function returns 0, fully defined,
and the memory is `m`. -/
theorem BZ2_bzflush_returns (E : Env) (m : Mem) (_hroom : StackRoom E m 0) (arg : Ptr)
    (fuel : Nat) :
    (lifted E (fuel + 1) arg).run m = .ok (Bits.ofBitVec (0 : BitVec 32), m) := by
  simp only [lifted, run_step_succ, step, bb, run_pure]

/-- **L2: `BZ2_bzflush` refines `bzflush`.** `Rep p h f a m` is any reading of memory: that in `m`
the pointer `p` stands for the handle `h` on the file `f`, and the allocator is `a`. The theorem
holds for every `Rep`, so it does not depend on how a `bzFile` or a `FILE` is laid out. If `m`
represents the oracle's arguments, the run returns the `int` the oracle returns, the memory is `m`
still, and it represents the handle, the file and the allocator of the oracle's reply. The oracle
stores no code (`code = none`), and the C function has no `bzerror` argument to store one in. -/
theorem BZ2_bzflush_refines (E : Env) (m : Mem) (_hroom : StackRoom E m 0) (arg : Ptr)
    (h : Option Handle) (alloc : Alloc)
    (Rep : Ptr → Option Handle → Option File → Alloc → Mem → Prop)
    (hrep : Rep arg h (h.map Handle.file) alloc m) (fuel : Nat) :
    (lifted E (fuel + 1) arg).run m =
        .ok (Bits.ofBitVec (BitVec.ofInt 32 (bzflush h alloc).value), m) ∧
      (bzflush h alloc).code = none ∧
      Rep arg (bzflush h alloc).handle (bzflush h alloc).file (bzflush h alloc).alloc m :=
  ⟨BZ2_bzflush_returns E m _hroom arg fuel, rfl, hrep⟩

/-- **L1, safe**: no undefined behaviour, and the function returns, for any pointer. -/
theorem BZ2_bzflush_safe (E : Env) (m : Mem) (hroom : StackRoom E m 0) (arg : Ptr) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) arg).run m = .ok (r, m') :=
  ⟨1, fun fuel => ⟨_, _, BZ2_bzflush_returns E m hroom arg fuel⟩⟩

end Bzip2.Bridge.Fn.BZ2_bzflush

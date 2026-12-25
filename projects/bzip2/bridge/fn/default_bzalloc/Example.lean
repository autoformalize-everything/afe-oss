import fn.default_bzalloc.Proof
import fn.default_bzalloc.Stack

/-!
# `default_bzalloc` on concrete inputs

Runs of the lifted function that show each precondition of `default_bzalloc_safe` is needed
(an undefined bit in `items` or `size`, a product that overflows, a `malloc` that returns no
pointer: each is undefined behaviour), that `opaque` is not looked at, and that the stack bound,
0 bytes, is reached with nothing to spare.
-/

namespace Bzip2.Bridge.Fn.default_bzalloc.Example

open Bzip2.Bridge

/-- The track's C library (`Libc.ext`, bump `malloc`); any other call is UB. -/
def libc : Env where
  glob _ := .null
  call := Libc.ext (fun f _ => ub s!"{f} called")
  arb _ := 0

/-- An environment whose `malloc` returns an integer instead of a pointer. -/
def badMalloc : Env where
  glob _ := .null
  call _ _ := pure (.int 64 0)
  arb _ := 0

/-- No stack at all (`E.stack = 0`), and a `malloc` that returns null. -/
def noStack : Env where
  glob _ := .null
  call f _ := if f = "malloc" then pure (.ptr .null) else ub s!"{f} called"
  arb _ := 0
  stack := 0

/-- No objects. -/
def empty : Mem := #[]

/-- A dead object, object 0. -/
def dead : Mem := #[{ bytes := Array.replicate 8 (.val 0), kind := .heap, live := false }]

/-- What a run of `default_bzalloc` gives: the pointer, or how it stopped. -/
def run (E : Env) (m : Mem) (a b : Bits 32) (op : Ptr := .null) : Except Stop Ptr :=
  match (lifted E 1 op a b).run m with
  | .ok (p, _) => .ok p
  | .error e => .error e

/-- The size of the object the run leaves at index `i`, if the run returns. -/
def sizeAt (E : Env) (m : Mem) (a b : Bits 32) (i : Nat) : Option Nat :=
  match (lifted E 1 .null a b).run m with
  | .ok (_, m') => m'[i]?.map (·.bytes.size)
  | .error _ => none

-- `BZALLOC(sizeof(EState))`-like call, `items * 1` (`bzlib.c:168`): a new heap object of that size.
#guard run libc empty (Bits.ofBitVec 55768) (Bits.ofBitVec 1) == .ok (.mem 0 0)
#guard sizeAt libc empty (Bits.ofBitVec 55768) (Bits.ofBitVec 1) 0 == some 55768
-- `items * size` with both factors other than 1.
#guard sizeAt libc empty (Bits.ofBitVec 100) (Bits.ofBitVec 4) 0 == some 400
-- `opaque` is not used: a pointer that may only be copied (dead, invalid) is no UB here. (The
-- callers' `callInd` checks it before `default_bzalloc` runs.)
#guard run libc dead (Bits.ofBitVec 4) (Bits.ofBitVec 1) (.mem 0 0) == .ok (.mem 1 0)
#guard run libc empty (Bits.ofBitVec 4) (Bits.ofBitVec 1) .invalid == .ok (.mem 0 0)
-- A negative product is converted to `size_t` (modulo `2 ^ 64`): an impossible size, for which
-- the track's `malloc` returns null (`Libc.mallocAt`).
#guard run libc empty (Bits.ofBitVec (BitVec.ofInt 32 (-1))) (Bits.ofBitVec 1) == .ok .null
#guard bytes (BitVec.ofInt 32 (-1)) 1 == BitVec.ofInt 64 (-1)
-- The extremes of `NoOverflow`: `-2 ^ 31` fits, `2 ^ 31` does not. (With `-2 ^ 31` the track's
-- `malloc` would build an object of `2 ^ 64 - 2 ^ 31` bytes, too big to evaluate, so this run uses
-- `noStack` above, whose `malloc` returns null.)
#guard run noStack empty (Bits.ofBitVec (BitVec.ofInt 32 (-(2 ^ 30)))) (Bits.ofBitVec 2) ==
  .ok .null
#guard bytes (BitVec.ofInt 32 (-(2 ^ 30))) 2 == BitVec.ofInt 64 (-(2 ^ 31))
#guard run libc empty (Bits.ofBitVec (BitVec.ofNat 32 (2 ^ 30))) (Bits.ofBitVec 2) ==
  .error (.ub "mul nsw overflow")
#guard run libc empty (Bits.ofBitVec 65536) (Bits.ofBitVec 65536) ==
  .error (.ub "mul nsw overflow")
-- An undefined bit in `items` or `size`: the product is undefined, and `malloc` may not be
-- passed it (`callExt`).
#guard run libc empty (Bits.undef 0) (Bits.ofBitVec 1) ==
  .error (.ub "undefined bit in an argument of external function malloc")
#guard run libc empty (Bits.ofBitVec 4) ⟨1, 1, .none⟩ ==
  .error (.ub "undefined bit in an argument of external function malloc")
-- A `malloc` that returns no pointer.
#guard run badMalloc empty (Bits.ofBitVec 4) (Bits.ofBitVec 1) ==
  .error (.ub "call: expected a pointer")
-- No fuel, no run.
#guard match (lifted libc 0 .null (Bits.ofBitVec 4) (Bits.ofBitVec 1)).run empty with
  | .error .fuel => true
  | _ => false

/-- The checked examples meet the preconditions of the theorems: `55768 * 1` is an `int`. -/
example : NoOverflow (55768 : BitVec 32) 1 := by unfold NoOverflow; decide

/-- ... and `65536 * 65536` is not. -/
example : ¬ NoOverflow (65536 : BitVec 32) 65536 := by unfold NoOverflow; decide

/-! ## The stack bound is tight

`default_bzalloc_stack` takes `StackRoom E m 0` (and that `malloc` fits, `Env.CallsFit`): the
function allocates no stack object, so the bound is 0 bytes, the least a bound can be. Here it is
reached with nothing to spare: `noStack` has no stack at all (`E.stack = 0`) and `empty` has no
stack object, so `StackRoom noStack empty 0` holds with equality, and the run still returns.
`noStack`'s `malloc` (above) is a stub that fails, returning null and changing nothing (an
allocation may fail, C11 7.22.3.4p3), so that it fits by `Env.CallsFit.of_unchanged`. -/

/-- The room is exactly 0 bytes: `stackUse empty + 0 = noStack.stack`. -/
theorem room : StackRoom noStack empty 0 ∧ Mem.stackUse empty = noStack.stack :=
  ⟨by decide, rfl⟩

/-- The stub `malloc` returns null and changes nothing. -/
theorem malloc_run (args : List Val) (m : Mem) :
    (noStack.call "malloc" args).run m = .ok (.ptr .null, m) := rfl

/-- The call fits: it does not stop with `Stop.stack` and does not change the memory. -/
theorem fits : noStack.CallsFit [("malloc", 0)] := by
  refine Env.CallsFit.of_unchanged (fun f Y hf args m => ?_) (fun f Y hf args m r m' h => ?_)
  all_goals
    have hf : f = "malloc" := by simp at hf; grind
    subst hf
  · rw [malloc_run]; simp
  · rw [malloc_run] at h; exact (congrArg Prod.snd (Except.ok.inj h)).symm

/-- What `default_bzalloc_stack` says of any run from `empty` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run empty ≠ .error .stack :=
  (default_bzalloc_stack noStack fits empty args fuel room.1).1

-- The run returns with no room to spare: `malloc`'s null.
#guard run noStack empty (Bits.ofBitVec 4) (Bits.ofBitVec 1) == .ok .null

end Bzip2.Bridge.Fn.default_bzalloc.Example

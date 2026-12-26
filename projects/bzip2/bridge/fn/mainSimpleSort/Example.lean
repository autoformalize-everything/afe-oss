import fn.mainSimpleSort.Proof
import fn.mainSimpleSort.Stack
import fn.mainGtU.Proof
import Bzip2.Bridge.Lifted.Globals

/-!
# Runs of `mainSimpleSort`, the table `incs`, and the stack bound of 0 bytes

`mainSimpleSort (ptr, block, quadrant, 12, 1, 11, 0, budget)` on a block of 12 bytes and the 34
bytes of overshoot after it, with the rotation map 0, 1, ..., 11: eleven places, so passes with
the gaps 4 and 1. The callee is the lifted `mainGtU`, and `incs` is the global of
`Lifted/Globals.lean`, generated from the C. The `#guard`s check that the run leaves the memory
`mainSimpleSort_refines` states (`after`, with the Oracle's rotation map and budget): with
budgets that last, and with one that runs out, so that the function returns with a negative
budget.

`incs_ok` is the part of `Hyps` about `incs`, proved of the generated global: the C's table holds
the Oracle's gaps.

The runs have no stack at all, so the bound of `mainSimpleSort_stack`, 0 bytes, is reached with
nothing to spare.
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.mainSimpleSort
open private simpleSort gaps from Bzip2.Oracle.Compress.MainSort

/-- The object `incs` starts as. It has no pointer in it, so the globals' addresses are unused. -/
def incs : Obj := Global.obj (fun _ => .null) Globals.blocksort_incs

/-- `Hyps.incs_live`, `incs_size` and `incs_words` hold of the C's initial table. -/
theorem incs_ok : incs.live = true ∧ 56 ≤ incs.bytes.size ∧
    ∀ k < 14, readBytes incs.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!) := by
  decide +kernel

/-- The block: 12 bytes, and its first 34 bytes read cyclically. -/
def block (bs : List UInt8) : ByteArray :=
  ⟨((List.range 46).map fun i => bs[i % 12]!).toArray⟩

/-- The quadrant values: 46 zeros. -/
def quadrant : Array Nat := Array.replicate 46 0

/-- The rotation map before the call. -/
def ptr : Array Nat := Array.range 12

/-- `ptr`, `block`, `quadrant`, `budget` and `incs`, objects 0 to 4. -/
def mem (bs : List UInt8) (budget : Int) : Mem :=
  #[{ bytes := (ptr.toList.flatMap fun v => encode 32 (BitVec.ofNat 32 v)).toArray, kind := .heap },
    { bytes := (block bs).data.map fun b => .val b.toBitVec, kind := .heap },
    { bytes := Array.replicate 92 (.val 0), kind := .heap },
    { bytes := (encode 32 (BitVec.ofInt 32 budget)).toArray, kind := .heap },
    incs]

/-- The callee is the lifted `mainGtU`, `incs` is object 4, and there is no stack. -/
def env : Env where
  glob g := if g = "blocksort.c:incs" then .mem 4 0 else .null
  call f args := if f = "mainGtU" then mainGtU.entry
    { glob := fun _ => .null, call := fun _ _ => ub "no call", arb := fun _ => 0, stack := 0 }
    10000 args else ub "no such function"
  arb _ := 0
  stack := 0

/-- The memory after the call for the places `lo .. hi`, if it returns. -/
def run (bs : List UInt8) (lo hi budget : Int) : Option Mem :=
  match (lifted env 10000 (.mem 0 0) (.mem 1 0) (.mem 2 0) (BitVec.ofNat 32 12)
      (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofNat 32 0) (.mem 3 0)).run
      (mem bs budget) with
  | .ok (_, m') => some m'
  | .error _ => none

/-- The memory `mainSimpleSort_refines` states. -/
def expected (bs : List UInt8) (lo hi budget : Int) : Mem :=
  after (mem bs budget) 0 0 3 0 (mem bs budget)[0]! (mem bs budget)[3]!
    (simpleSort ptr (block bs) quadrant 12 lo hi 0 budget)

/-- Three different rotations, each four times. -/
def periodic : List UInt8 := [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2]

/-- Rotations that differ early. -/
def plain : List UInt8 := [9, 3, 7, 1, 8, 2, 6, 4, 5, 0, 11, 10]

-- The budget lasts, and the map is rearranged: the run leaves the Oracle's memory.
#guard run plain 1 11 100 == some (expected plain 1 11 100)
#guard (simpleSort ptr (block plain) quadrant 12 1 11 0 100).1 ==
  #[0, 9, 3, 5, 1, 7, 8, 6, 2, 4, 11, 10]
-- The budget runs out: the function returns with a negative budget.
#guard run (List.replicate 12 1) 1 11 2 == some (expected (List.replicate 12 1) 1 11 2)
#guard (simpleSort ptr (block (List.replicate 12 1)) quadrant 12 1 11 0 2).2 < 0
-- The budget lasts, with rounds of `mainGtU`'s second loop on the way (`blocksort.c:410-466`).
#guard run periodic 1 11 100 == some (expected periodic 1 11 100)
#guard (simpleSort ptr (block periodic) quadrant 12 1 11 0 100).2 < 100 &&
  0 ≤ (simpleSort ptr (block periodic) quadrant 12 1 11 0 100).2
-- No place at all, as `mainQSort3` may ask (`lo = 0`, `hi = -1`): nothing changes.
#guard run plain 0 (-1) 100 == some (mem plain 100)

/-! ## The stack bound is tight -/

/-- The room is exactly 0 bytes: `stackUse (mem ..) + 0 = env.stack`. The runs above return. -/
theorem room : StackRoom env (mem plain 100) 0 ∧ Mem.stackUse (mem plain 100) = env.stack := by
  decide +kernel

end Bzip2.Bridge.Fn.mainSimpleSort.Example

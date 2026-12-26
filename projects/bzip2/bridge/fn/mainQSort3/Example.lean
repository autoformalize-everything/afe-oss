import fn.mainQSort3.Proof
import fn.mainQSort3.Stack
import fn.mainSimpleSort.Example
import fn.mmed3.Lifted

/-!
# Runs of `mainQSort3`, and the stack bound of 1296 bytes is tight

`mainQSort3 (ptr, block, quadrant, 40, 0, 39, 0, budget)` on a block of 40 bytes and the 34 bytes
of overshoot after it, with the rotation map 0, 1, ..., 39. The range has `hi - lo = 39`, not below
`MAIN_QSORT_SMALL_THRESH` (20, `blocksort.c:616`), so it is partitioned. The callees are the
lifted `mainSimpleSort` (over the lifted `mainGtU`) and `mmed3`. The `#guard`s check that a run
leaves the memory `mainQSort3_refines` states: the caller's objects as `after` has them, with the
Oracle's rotation map and budget, then the six arrays, dead. One block has
bytes below, at and above the pivot, one has the same byte everywhere, so that the range is only
made deeper (`blocksort.c:691-694`) until its depth sends it to `mainSimpleSort`
(`blocksort.c:650-651`), and one budget runs out.

The last section is the stack. The arrays take `3 * 416 + 3 * 16 = 1296` bytes as the layout
reserves them (`Mem.reserve`), the bound of `mainQSort3_stack`. It is the least: the run returns
with exactly that room, and stops with `Stop.stack` with one 16-byte step less.
-/

namespace Bzip2.Bridge.Fn.mainQSort3.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.mainQSort3
open private quickSort from Bzip2.Oracle.Compress.MainSort

/-- The block: 40 bytes, and its first 34 bytes again. -/
def block (bs : List UInt8) : ByteArray :=
  ⟨((List.range 74).map fun i => bs[i % 40]!).toArray⟩

/-- The quadrant values: 74 zeros. -/
def quadrant : Array Nat := Array.replicate 74 0

/-- The rotation map before the call. -/
def ptr : Array Nat := Array.range 40

/-- `ptr`, `block`, `quadrant`, `budget` and `incs`, objects 0 to 4. -/
def mem (bs : List UInt8) (budget : Int) : Mem :=
  #[{ bytes := (ptr.toList.flatMap fun v => encode 32 (BitVec.ofNat 32 v)).toArray, kind := .heap },
    { bytes := (block bs).data.map fun b => .val b.toBitVec, kind := .heap },
    { bytes := Array.replicate 148 (.val 0), kind := .heap },
    { bytes := (encode 32 (BitVec.ofInt 32 budget)).toArray, kind := .heap },
    mainSimpleSort.Example.incs]

/-- The callees are the lifted ones, `incs` is object 4, and the stack has `stack` bytes. -/
def env (stack : Nat) : Env where
  glob g := if g = "blocksort.c:incs" then .mem 4 0 else .null
  call f args :=
    if f = "mainSimpleSort" then
      mainSimpleSort.entry { mainSimpleSort.Example.env with stack := stack } 100000 args
    else if f = "mmed3" then mmed3.entry { mainSimpleSort.Example.env with stack := stack } 100 args
    else ub "no such function"
  arb _ := 0
  stack := stack

/-- The run from the places 0 to 39 with `stack` bytes of stack. -/
def run (stack : Nat) (bs : List UInt8) (budget : Int) : Except Stop (Unit × Mem) :=
  (lifted (env stack) 100000 (.mem 0 0) (.mem 1 0) (.mem 2 0) (BitVec.ofNat 32 40)
    (BitVec.ofNat 32 0) (BitVec.ofNat 32 39) (BitVec.ofNat 32 0) (.mem 3 0)).run (mem bs budget)

/-- The memory after the call, if it returns. -/
def after? (stack : Nat) (bs : List UInt8) (budget : Int) : Option Mem :=
  match run stack bs budget with
  | .ok (_, m') => some m'
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (stack : Nat) (bs : List UInt8) (budget : Int) : Option Stop :=
  match run stack bs budget with
  | .error e => some e
  | .ok _ => none

/-- What the Oracle returns for the call. -/
def oracle (bs : List UInt8) (budget : Int) : Array Nat × Int :=
  quickSort ptr (block bs) quadrant 40 0 39 0 budget

/-- The caller's part of the memory `mainQSort3_refines` states. -/
def expected (bs : List UInt8) (budget : Int) : Mem :=
  mainSimpleSort.after (mem bs budget) 0 0 3 0 (mem bs budget)[0]! (mem bs budget)[3]!
    (oracle bs budget)

/-- The run returns, with the memory `expected` and six dead arrays after it. -/
def good (stack : Nat) (bs : List UInt8) (budget : Int) : Bool :=
  match after? stack bs budget with
  | some m' => m'.extract 0 5 == expected bs budget &&
      (m'.toList.drop 5).map (fun o => (decide (o.kind = .stack), o.live, o.bytes.size)) ==
        [(true, false, 400), (true, false, 400), (true, false, 400), (true, false, 12),
          (true, false, 12), (true, false, 12)]
  | none => false

/-- Bytes below, at and above the first pivot, 3, the median of the bytes 3, 1 and 4 at the places
0, 39 and 19. -/
def mixed : List UInt8 := (List.range 40).map fun i => UInt8.ofNat ((7 * i + 3) % 11)

/-- The same byte everywhere. -/
def equal : List UInt8 := List.replicate 40 7

-- The budget lasts, and the map is rearranged: the run leaves the Oracle's memory.
#guard good 1296 mixed 100000
#guard (oracle mixed 100000).1 != ptr && 0 ≤ (oracle mixed 100000).2
-- Every byte is the pivot, at every depth.
#guard good 1296 equal 100000
-- The budget runs out: the function returns with a negative budget (`blocksort.c:652`).
#guard good 1296 equal 3
#guard (oracle equal 3).2 < 0

/-! ## The stack bound is tight -/

/-- The room of the runs above is exactly 1296 bytes. -/
theorem room_exact : StackRoom (env 1296) (mem mixed 100000) 1296 ∧
    Mem.stackUse (mem mixed 100000) + 1296 = (env 1296).stack := by
  decide +kernel

/-- With 16 bytes less there is no room for 1296. -/
theorem room_short : ¬ StackRoom (env 1280) (mem mixed 100000) 1296 := by decide +kernel

-- With one 16-byte step less the run stops with `Stop.stack` (never with UB): the last array does
-- not fit.
#guard stop? 1280 mixed 100000 == some .stack

end Bzip2.Bridge.Fn.mainQSort3.Example

import fn.fallbackQSort3.Stack

/-!
# A call on eleven equal keys, and the stack bound of 832 bytes is tight

`fallbackQSort3 (fmap, eclass, 0, 10)` with `fmap = [0, 1, ..., 10]` and every `eclass` entry 0:
object 0 is `fmap`, object 1 is `eclass`, eleven 32-bit words each. The range has `hi - lo = 10`,
not below `FALLBACK_QSORT_SMALL_THRESH` (`blocksort.c:114`), so it is partitioned
(`blocksort.c:131-163`). Every key equals the pivot: the first scan moves all of them into the
equal part, `gtHi < ltLo` (`blocksort.c:167`) and nothing is pushed, so the run returns without
calling `fallbackSimpleSort` or `BZ2_bz__AssertH__fail`, and `fmap` is as it was.

The last section is the stack. The two arrays `stackLo` and `stackHi` take `416 + 416 = 832`
bytes as the layout reserves them (`Mem.reserve`), the bound of `fallbackQSort3_stack`. It is the
least: the run returns with exactly that room, and stops with `Stop.stack` with one 16-byte step
less, at the second array.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.fallbackQSort3

/-- A value below 256 as a little-endian 32-bit word. -/
def word (v : Nat) : List Byte := [.val (BitVec.ofNat 8 v), .val 0, .val 0, .val 0]

/-- `fmap = [0, 1, ..., 10]` and `eclass = [0, ..., 0]`: objects 0 and 1. -/
def mem : Mem :=
  #[{ bytes := ((List.range 11).flatMap word).toArray, kind := .heap },
    { bytes := ((List.replicate 11 0).flatMap word).toArray, kind := .heap }]

/-- An `Env` to run with: neither of the function's calls is reached. -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The run of the lifted code on the call in `E`, with enough fuel for it. -/
def run (E : Env) : Except Stop (Unit × Mem) :=
  (lifted E 10000 (.mem 0 0) (.mem 1 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 10)).run mem

/-- The memory the run leaves, if it returns. -/
def after? (E : Env) : Option Mem :=
  match run E with
  | .ok ((), m') => some m'
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (E : Env) : Option Stop :=
  match run E with
  | .error e => some e
  | .ok _ => none

-- The run returns, with `fmap` and `eclass` as they were.
#guard (after? env).map (fun m => m[0]!) == some (mem[0]!)
#guard (after? env).map (fun m => m[1]!) == some (mem[1]!)
-- After the caller's two objects, the two arrays of 400 bytes, dead.
#guard (after? env).map (fun m => m.toList.drop 2 |>.map fun o =>
    (decide (o.kind = .stack), o.live, o.bytes.size)) ==
  some [(true, false, 400), (true, false, 400)]
-- Nothing is live on the stack at the end: as many bytes as at the start.
#guard (after? env).map Mem.stackUse == some (Mem.stackUse mem)

/-! ## The stack bound is tight -/

/-- An `Env` with exactly the room `fallbackQSort3_stack` asks: `StackRoom E mem 832` with
nothing to spare. -/
def exact : Env := { env with stack := Mem.stackUse mem + 832 }

/-- An `Env` with one 16-byte step less room. -/
def short : Env := { env with stack := Mem.stackUse mem + 816 }

/-- The room is exactly 832 bytes. -/
theorem room_exact : StackRoom exact mem 832 ∧ Mem.stackUse mem + 832 = exact.stack :=
  ⟨by decide, rfl⟩

/-- With 16 bytes less there is no room for 832. -/
theorem room_short : ¬ StackRoom short mem 832 := by decide

/-- The call of `env` is undefined behaviour, whatever the function. -/
theorem call_ub (E : Env) (hE : E.call = env.call) (f : String) (args : List Val) (m : Mem) :
    (E.call f args).run m = .error (.ub "no call") := by
  rw [hE]; rfl

/-- Every call in `exact` fits: it is UB, so it neither stops with `Stop.stack` nor returns. -/
theorem fits : exact.CallsFit [("BZ2_bz__AssertH__fail", 0), ("fallbackSimpleSort", 0)] :=
  Env.CallsFit.of_unchanged
    (fun f _ _ args m => by rw [call_ub exact rfl]; simp)
    (fun f _ _ args m r m' h => by rw [call_ub exact rfl] at h; cases h)

/-- What `fallbackQSort3_stack` says of any run from `mem` in `exact`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry exact fuel args).run mem ≠ .error .stack ∧
      ∀ r m', (entry exact fuel args).run mem = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse mem ∧ Mem.Same mem m' :=
  fallbackQSort3_stack exact fits mem args fuel room_exact.1

-- With the room exactly, the run returns: the same memory as in `env`.
#guard (after? exact).isSome
#guard after? exact == after? env
-- With one 16-byte step less it stops with `Stop.stack` (never with UB): the second array does
-- not fit, 416 + 416 > 816.
#guard stop? short == some .stack
-- The first array alone needs 416 bytes; 16 less stops at the first.
#guard stop? { env with stack := 416 } == some .stack
#guard stop? { env with stack := 400 } == some .stack

end Bzip2.Bridge.Fn.fallbackQSort3.Example

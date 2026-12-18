import fn.BZ2_hbMakeCodeLengths.Proof
import fn.BZ2_hbMakeCodeLengths.Stack

/-!
# A call on four counts, and the stack bound of 5216 bytes is tight

`BZ2_hbMakeCodeLengths (len, freq, 4, 17)` on the counts `[3, 1, 2, 1]`: object 0 is `len`, room
for four bytes, none of them defined; object 1 is `freq`, the four counts as 32-bit words. `hyps`
shows the call meets `Hyps`, and the `#guard`s run the lifted code on it: it leaves the Oracle's
lengths in `len` and, after the caller's two objects, its three local arrays (1040, 2064 and 2064
bytes), dead, at the addresses the placement gave them.

The last section is the stack. The function's three arrays take `1056 + 2080 + 2080 = 5216` bytes
as the layout reserves them (`Mem.reserve`), and that is the bound of
`BZ2_hbMakeCodeLengths_stack`. It is the least: the run returns with `StackRoom E m 5216` and
exactly that room, and stops with `Stop.stack` with one 16-byte step less, at the third array.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
open Bzip2.Oracle.Compress.Huffman (makeCodeLengths)

/-- The counts. -/
def F : Array Nat := #[3, 1, 2, 1]

/-- A count below 256 as a little-endian 32-bit word. -/
def word (v : Nat) : List Byte := [.val (BitVec.ofNat 8 v), .val 0, .val 0, .val 0]

/-- `len`, four bytes none of which is defined, and `freq`, the counts: objects 0 and 1. -/
def mem : Mem :=
  #[{ bytes := Array.replicate 4 .undef, kind := .heap },
    { bytes := (F.toList.flatMap word).toArray, kind := .heap }]

/-- The call meets the preconditions. -/
theorem hyps : Hyps mem 0 0 1 0 (mem[0]!) (mem[1]!) F := by
  refine ⟨rfl, rfl, rfl, by decide, rfl, rfl, by decide, by decide, ?_, by decide, by decide, ?_⟩
  · unfold FreqAt; decide
  · decide

/-- An `Env` to run with: the function's one call, `BZ2_bz__AssertH__fail`, is never reached. -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The run of the lifted code on the call in `E`, with enough fuel for it. -/
def run (E : Env) : Except Stop (Unit × Mem) :=
  (lifted E 100000 (.mem 0 0) (.mem 1 0) (BitVec.ofNat 32 4) (BitVec.ofNat 32 17)).run mem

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

-- The Oracle's lengths for these counts: the more often a symbol occurs, the shorter its code.
#guard makeCodeLengths F 17 == #[1, 3, 2, 3]
-- The run leaves them in `len`, as `UChar`s (`putLens`), and `freq` as it was.
#guard (after? env).map (fun m => m[0]!.bytes) ==
  some (putLens (mem[0]!).bytes 0 (makeCodeLengths F 17) 4)
#guard (after? env).map (fun m => m[1]!) == some (mem[1]!)
-- After the caller's two objects, three arrays of 1040, 2064 and 2064 bytes: stack objects whose
-- lifetime has ended, at the addresses the placement gave them: above the live objects, each
-- above the one before.
#guard (after? env).map (fun m => m.toList.drop 2 |>.map fun o =>
    (decide (o.kind = .stack), o.live, o.bytes.size, o.addr)) ==
  some [(true, false, 1040, some 4144), (true, false, 2064, some 5200),
    (true, false, 2064, some 7280)]
-- Nothing is live on the stack at the end: as many bytes as at the start.
#guard (after? env).map Mem.stackUse == some (Mem.stackUse mem)

/-! ## The stack bound is tight -/

/-- An `Env` with exactly the room `BZ2_hbMakeCodeLengths_stack` asks: `StackRoom E mem 5216` with
nothing to spare. -/
def exact : Env := { env with stack := Mem.stackUse mem + 5216 }

/-- An `Env` with one 16-byte step less room. -/
def short : Env := { env with stack := Mem.stackUse mem + 5200 }

/-- The room is exactly 5216 bytes. -/
theorem room_exact : StackRoom exact mem 5216 ∧ Mem.stackUse mem + 5216 = exact.stack :=
  ⟨by decide, rfl⟩

/-- With 16 bytes less there is no room for 5216. -/
theorem room_short : ¬ StackRoom short mem 5216 := by decide

/-- The call of `env` is undefined behaviour, whatever the function. -/
theorem call_ub (E : Env) (hE : E.call = env.call) (f : String) (args : List Val) (m : Mem) :
    (E.call f args).run m = .error (.ub "no call") := by
  rw [hE]; rfl

/-- Every call of `BZ2_bz__AssertH__fail` in `exact` fits: it is UB, so it neither stops with
`Stop.stack` nor returns. -/
theorem fits : exact.CallsFit [("BZ2_bz__AssertH__fail", 0)] :=
  Env.CallsFit.of_unchanged
    (fun f _ _ args m => by rw [call_ub exact rfl]; simp)
    (fun f _ _ args m r m' h => by rw [call_ub exact rfl] at h; cases h)

/-- What `BZ2_hbMakeCodeLengths_stack` says of any run from `mem` in `exact`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry exact fuel args).run mem ≠ .error .stack ∧
      ∀ r m', (entry exact fuel args).run mem = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse mem ∧ Mem.Same mem m' :=
  BZ2_hbMakeCodeLengths_stack exact fits mem args fuel room_exact.1

-- With the room exactly, the run returns: the same memory, addresses and all, as in `env`.
#guard (after? exact).isSome
#guard after? exact == after? env
-- With one 16-byte step less it stops with `Stop.stack` (never with UB): the third array does not
-- fit, 1056 + 2080 + 2080 > 5200.
#guard stop? short == some .stack
-- It is the third `alloca` that stops: with room for the first two, and not for the third.
#guard stop? { env with stack := 1056 + 2080 } == some .stack
#guard stop? { env with stack := 1056 + 2080 - 16 } == some .stack
-- The bound of the first array alone: 1056 bytes; 16 less stops at the first.
#guard stop? { env with stack := 1056 - 16 } == some .stack

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths.Example

import fn.myfeof.Proof
import fn.myfeof.Stack
import Bzip2.Bridge.Stdio.Meets

/-!
# `myfeof` in a C library that meets the contract, and what `callExt` makes undefined behaviour

First the lifted `myfeof` runs in the environment of `Bzip2/Bridge/Stdio/Model.lean`, which meets
the contract its specification assumes, so `myfeof_refines` holds there with no assumption about
the C library left.

The rest is about the checks before a call. The clauses of the contract are stated with
`callExt`, so the stdio calls they describe must meet what `callExt` checks before an environment
sees an argument: the stream `f` must be one that may be used (null, a function, or a pointer into
a live object: C11 6.2.4p2) at both calls, and the character `fgetc` returns must have every bit
defined. The lifted code never dereferences `f`, so nothing else in `myfeof` would stop a run that
breaks them.

There the lifted `myfeof` runs in an environment whose `fgetc` returns a character `c` and whose
`ungetc` returns a chosen integer. Each `#guard` checks a run. A stream that may
not be used, or a character with an undefined bit, is undefined behaviour; the nearest case with a
live stream and a defined character returns.
-/

namespace Bzip2.Bridge.Fn.myfeof.Example

open Bzip2.Bridge

/-! ## In the model of the contract -/

section Model

open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Host)

/-- **`myfeof` on `stdin`, with nothing assumed**: from the memory the model starts with for any
host whose `stdin` is not closed, it does what `File.atEof` does. -/
theorem on_stdin (H : Host) (ho : H.stdin.closed = false)
    (hroom : StackRoom Model.env (Meets.start H) 0) :
    ∃ m', Model.lib.Holds .read (Model.stream 0) (File.atEof { H.stdin with std := true }).2 m' ∧
      ∀ fuel, (lifted Model.env (fuel + 3) (Model.stream 0)).run (Meets.start H) =
        .ok (Bits.ofBitVec (if (File.atEof { H.stdin with std := true }).1 then 1 else 0), m') := by
  have hf : Model.lib.Holds .read (Model.stream 0) { H.stdin with std := true }
      (Meets.start H) := ⟨_, 0, Meets.at_start H, rfl, rfl, fun _ => by simp⟩
  obtain ⟨m', hh, -, -, hrun⟩ :=
    myfeof_refines Model.env Model.lib Meets.contract _ _ _ hroom hf ho
  exact ⟨m', hh, hrun⟩

/-- The result of `myfeof` on `stdin`, and the position and error indicator it leaves. -/
def onStdin (F : File) : Option (BitVec 8 × Nat × Bool) :=
  match (lifted Model.env 3 (Model.stream 0)).run (Meets.start { stdin := F }) with
  | .ok (r, m) => (Model.find m (Model.stream 0)).map fun (_, _, _, F) => (r.val, F.pos, F.error)
  | .error _ => none

-- A byte is left, also the byte 255, which is not EOF: 0, and it is still to be read.
#guard onStdin { data := ⟨#[65, 66]⟩, pos := 1 } == some (0, 1, false)
#guard onStdin { data := ⟨#[255]⟩ } == some (0, 0, false)
-- The end of the input: 1. A read that fails there: 1 too, and the error indicator is set.
#guard onStdin { data := ⟨#[65, 66]⟩, pos := 2 } == some (1, 2, false)
#guard onStdin { data := ⟨#[65, 66]⟩, pos := 1, failAt := some 1 } == some (1, 1, true)

end Model

/-! ## What `callExt` checks -/

/-- An environment whose `fgetc` returns the character `c` (and ends the lifetime of object `kill`,
as `fclose` would), and whose `ungetc` returns `u`. -/
def env (c : Bits 32) (kill : Option Nat := none) (u : Bits 32 := 0) : Env where
  glob _ := .null
  call f _ :=
    if f = "fgetc" then do
      kill.forM fun b => modify fun m => m.modify b fun o => { o with live := false }
      pure (.int 32 c)
    else if f = "ungetc" then pure (.int 32 u)
    else ub s!"{f} called"
  arb _ := 0

/-- The stream: object 0, a live heap object (`myfeof` never reads it). -/
def stream : Mem := #[{ bytes := Array.replicate 8 (.val 0), kind := .heap }]

/-- The same memory after the stream's lifetime ended. -/
def dead : Mem := stream.modify 0 fun o => { o with live := false }

/-- How the run of `myfeof` on the stream `f` stops, if it does not return. -/
def stop (E : Env) (m : Mem) (f : Ptr := .mem 0 0) : Option Stop :=
  match (lifted E 3 f).run m with
  | .ok _ => none
  | .error e => some e

/-- What the run returns, if it does. -/
def result (E : Env) (m : Mem) (f : Ptr := .mem 0 0) : Option (BitVec 8) :=
  match (lifted E 3 f).run m with
  | .ok (r, _) => some r.val
  | .error _ => none

/-- The character `A`, fully defined. -/
def charA : Bits 32 := Bits.ofBitVec 65

/-- EOF, `-1`. -/
def eof : Bits 32 := Bits.ofBitVec (BitVec.ofInt 32 (-1))

-- A live stream, a defined character: `ungetc` is called and the result is 0; at EOF it is 1.
#guard result (env charA) stream == some 0
#guard result (env eof) stream == some 1

-- A stream that may not be used is an argument `callExt` rejects, at `fgetc` ...
#guard stop (env charA) dead ==
  some (.ub "use in an argument of external function fgetc of a pointer to an object whose \
    lifetime ended (C11 6.2.4p2)")
-- ... also when its lifetime ended in the memory `fgetc` leaves (`fclose`), at `ungetc`: the
-- condition on `f` is for `m1`, the memory after `fgetc`, as well as for `m`.
#guard stop (env charA (kill := some 0)) stream ==
  some (.ub "use in an argument of external function ungetc of a pointer to an object whose \
    lifetime ended (C11 6.2.4p2)")
-- At EOF there is no `ungetc`, so the stream's end after `fgetc` does not matter.
#guard result (env eof (kill := some 0)) stream == some 1
-- Null and a function are pointers that may be used; an invalid pointer and one made by
-- `inttoptr` are not.
#guard result (env charA) stream .null == some 0
#guard result (env charA) stream (.fn "stdin") == some 0
#guard stop (env charA) stream .invalid ==
  some (.ub "use in an argument of external function fgetc of an invalid pointer (changed in \
    place: stricter than C)")
#guard stop (env charA) stream .noprov ==
  some (.ub "use in an argument of external function fgetc of a pointer without provenance \
    (inttoptr: stricter than C)")

-- A character with an undefined bit: its comparison with EOF has no defined bit, and a branch on
-- it is undefined behaviour (so `ungetc` is never passed one). With every bit defined it returns.
#guard stop (env ⟨64, 0xFFFFFFFE, .none⟩) stream ==
  some (.ub "undefined bit in a branch condition")
#guard stop (env (Bits.undef 0)) stream == some (.ub "undefined bit in a branch condition")
#guard stop (env ⟨64, 0xFFFFFFFF, .none⟩) stream == none

-- The result of `ungetc` is ignored: the contract allows an undefined one (`Lib.Ungetc`).
#guard result (env charA none (Bits.undef 0)) stream == some 0

/-- The old, unchecked calls both return normally on the dead-stream input. -/
theorem old_calls (kill : Option Nat) (m : Mem)
    (h : ((env charA kill).call "fgetc" [.ptr (.mem 0 0)]).run m = .ok (.int 32 charA, dead)) :
    ((env charA kill).call "fgetc" [.ptr (.mem 0 0)]).run m = .ok (.int 32 charA, dead) ∧
    ((env charA kill).call "ungetc" [.int 32 charA, .ptr (.mem 0 0)]).run dead =
      .ok (.int 32 0, dead) := ⟨h, rfl⟩

example := old_calls none dead rfl
example := old_calls (some 0) stream rfl

/-! ## The stack bound is tight

`myfeof_stack` takes `StackRoom E m 0` (and that the calls to `fgetc` and `ungetc` fit,
`Env.CallsFit`): the function allocates no stack object, so the bound is 0 bytes, the least a bound
can be. Here it is reached with nothing to spare: `noStack` is `env charA` with no stack at all
(`E.stack = 0`) and `stream` has no stack object, so `StackRoom noStack stream 0` holds with
equality, and the run above still returns. -/

/-- `env charA` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env charA with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse stream + 0 = noStack.stack`. -/
theorem room : StackRoom noStack stream 0 ∧ Mem.stackUse stream = noStack.stack :=
  ⟨by decide, rfl⟩

/-- The stub `fgetc` returns the character and changes nothing. -/
theorem fgetc_run (args : List Val) (m : Mem) :
    (noStack.call "fgetc" args).run m = .ok (.int 32 charA, m) := rfl

/-- The stub `ungetc` returns 0 and changes nothing. -/
theorem ungetc_run (args : List Val) (m : Mem) :
    (noStack.call "ungetc" args).run m = .ok (.int 32 0, m) := rfl

/-- The two calls fit: neither stops with `Stop.stack` and neither changes the memory. -/
theorem fits : noStack.CallsFit [("fgetc", 0), ("ungetc", 0)] := by
  refine Env.CallsFit.of_unchanged (fun f Y hf args m => ?_) (fun f Y hf args m r m' h => ?_)
  all_goals
    have hf : f = "fgetc" ∨ f = "ungetc" := by simp at hf; grind
    rcases hf with rfl | rfl
  · rw [fgetc_run]; simp
  · rw [ungetc_run]; simp
  · rw [fgetc_run] at h; exact (congrArg Prod.snd (Except.ok.inj h)).symm
  · rw [ungetc_run] at h; exact (congrArg Prod.snd (Except.ok.inj h)).symm

/-- What `myfeof_stack` says of any run from `stream` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run stream ≠ .error .stack :=
  (myfeof_stack noStack fits stream args fuel room.1).1

-- The run returns with no room to spare, as with room: not at EOF it calls `ungetc` and gives 0.
#guard result noStack stream == some 0 && stop noStack stream == none

end Bzip2.Bridge.Fn.myfeof.Example

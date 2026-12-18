import fn.myfeof.Proof

/-!
# What `callExt` makes undefined behaviour in `myfeof`

`Callees` and `Post` (`Spec.lean`) are stated with `callExt`, so the stdio calls they describe
must meet what `callExt` checks before an environment sees an argument: the stream `f` must be one
that may be used (null, a function, or a pointer into a live object: C11 6.2.4p2) at both calls,
and the character `fgetc` returns must have every bit defined. The lifted code never dereferences
`f`, so nothing else in `myfeof` would stop a run that breaks them.

Here the lifted `myfeof` runs in an environment whose `fgetc` returns a character `c` and whose
`ungetc` returns a chosen integer. Each `#guard` checks a run. A stream that may
not be used, or a character with an undefined bit, is undefined behaviour; the nearest case with a
live stream and a defined character returns.
-/

namespace Bzip2.Bridge.Fn.myfeof.Example

open Bzip2.Bridge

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

/-- The safety theorem itself covers an undefined `ungetc` result. -/
theorem ignores_ungetc : Callees (env charA none (Bits.undef 0)) (.mem 0 0) stream :=
  ⟨charA, stream, rfl, rfl, fun _ => ⟨Bits.undef 0, stream, rfl⟩⟩

#guard result (env charA none (Bits.undef 0)) stream == some 0

/-- The old, unchecked calls both return normally on the dead-stream input. -/
theorem old_calls (kill : Option Nat) (m : Mem)
    (h : ((env charA kill).call "fgetc" [.ptr (.mem 0 0)]).run m = .ok (.int 32 charA, dead)) :
    ((env charA kill).call "fgetc" [.ptr (.mem 0 0)]).run m = .ok (.int 32 charA, dead) ∧
    ((env charA kill).call "ungetc" [.int 32 charA, .ptr (.mem 0 0)]).run dead =
      .ok (.int 32 0, dead) := ⟨h, rfl⟩

example := old_calls none dead rfl
example := old_calls (some 0) stream rfl

end Bzip2.Bridge.Fn.myfeof.Example

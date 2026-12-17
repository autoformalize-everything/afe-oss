import fn.BZ2_bz__AssertH__fail.Spec

/-!
# The hypotheses can all hold

An `Env` and a memory that meet every hypothesis of `assertHFail_exits`, so that the theorem is
not vacuous. Object 0 is `stderr`, holding a pointer to object 1, the stream. In `env`,
`BZ2_bzlibVersion` is its own lifted code, `fprintf` returns 0 and changes nothing (a stand-in:
the bridge has no model of the C library's `fprintf`), and `exit` is the track's (`Libc.ext`).
`callees` and `stderr_holds` check the hypotheses, with `Io := fun _ => True`, `exits` applies the
theorem, and the `#guard`s run the lifted code: both paths stop with `exit(3)`.

`test_layout_ub`: in the layout of the differential test (`bridge/tests/RunLibrary.lean`), where
every C library global is null, the run is undefined behaviour at the load of `stderr`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail

/-- Where the globals are: `stderr` at byte 0 of object 0, every other name null. -/
def glob (name : String) : Ptr := if name = "stderr" then .mem 0 0 else .null

/-- The `Env` that `BZ2_bzlibVersion`'s lifted code runs in: `glob`, and no calls. -/
def base : Env where
  glob := glob
  call _ _ := ub "no call"
  addr _ := 0
  arb _ := 0
  junk _ _ := 0

/-- The `Env` of the example: `BZ2_bzlibVersion` is its lifted code with one block of fuel,
`fprintf` returns 0 and changes nothing, and `exit` and the rest are `Libc.ext`'s. -/
def env : Env :=
  { base with
    call := fun f args =>
      if f = "BZ2_bzlibVersion" then Fn.BZ2_bzlibVersion.entry base 1 args
      else if f = "fprintf" then pure (.int 32 0)
      else Libc.ext base.junk (fun g _ => ub s!"{g} called") f args }

/-- The memory: `stderr` (object 0) holds a pointer to object 1, the stream. -/
def mem : Mem :=
  #[{ bytes := (encodePtr (.mem 1 0)).toArray, kind := .global },
    { bytes := Array.replicate 8 (.val 0), kind := .global }]

/-- `stderr` holds the stream in `mem`. -/
theorem stderr_holds : StderrHolds env.glob mem (.mem 1 0) :=
  ⟨0, 0, _, rfl, rfl, rfl, le_rfl, by decide, rfl, rfl⟩

/-- `env` meets `Callees` for every `errcode`, with `Io := fun _ => True`. -/
theorem callees (arg : BitVec 32) : Callees env (fun _ => True) arg where
  version := by
    have h : env.call "BZ2_bzlibVersion" = Fn.BZ2_bzlibVersion.entry base 1 := rfl
    rw [h]
    exact Fn.BZ2_bzlibVersion.entry_spec base 1 le_rfl
  fprintf1 := fun m s _ hs => ⟨0, m, rfl, trivial, s, hs⟩
  fprintf2 := fun _ m _ _ _ => ⟨0, m, rfl⟩
  exit := fun m => exit_libc base.junk (fun g _ => ub s!"{g} called") m

/-- What `assertHFail_exits` says of this call: with three blocks of fuel or more, the run ends
with `exit(3)`, whatever `errcode`. -/
theorem exits (arg : BitVec 32) (fuel : Nat) :
    (lifted env (fuel + 3) arg).run mem = .error (.exit 3) :=
  assertHFail_exits env (fun _ => True) arg (callees arg) mem _ trivial stderr_holds fuel

/-- How the run with `fuel` blocks of fuel stops, if it does not return. -/
def outcome (fuel : Nat) (arg : BitVec 32) : Option Stop :=
  match (lifted env fuel arg).run mem with
  | .ok _ => none
  | .error e => some e

-- Both paths stop with `exit(3)`: `errcode = 1007` passes three blocks, any other two.
#guard outcome 3 1007 == some (.exit 3)
#guard outcome 2 1007 == some .fuel
#guard outcome 2 1001 == some (.exit 3)
#guard outcome 3 3001 == some (.exit 3)

/-- In the layout of the differential test (`bridge/tests/RunLibrary.lean`: the globals at
`globalAddr Globals.all fun _ => .null`), `stderr` is null, so the run is undefined behaviour at
its first instruction. That test does not model the C library's stdio (its `fprintf` is
undefined behaviour too), so a run of it that reached this function would stop there with
undefined behaviour instead of `exit(3)`. -/
theorem test_layout_ub (E : Env) (hglob : E.glob = globalAddr Globals.all fun _ => .null)
    (arg : BitVec 32) (m : Mem) (fuel : Nat) :
    (lifted E (fuel + 1) arg).run m = .error (.ub "access through the null pointer") :=
  assertHFail_stderr_null E arg m fuel (by rw [hglob, globalAddr_stderr])

end Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail.Example

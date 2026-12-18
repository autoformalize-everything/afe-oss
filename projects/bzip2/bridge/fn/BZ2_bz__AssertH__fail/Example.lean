import fn.BZ2_bz__AssertH__fail.Spec
import fn.BZ2_bz__AssertH__fail.Stack
import fn.BZ2_bzlibVersion.Stack

/-!
# The hypotheses can all hold

An `Env` and a memory that meet every hypothesis of `assertHFail_exits`, so that the theorem is
not vacuous. Object 0 is `stderr`, holding a pointer to object 1, the stream. In `env`,
`BZ2_bzlibVersion` is its own lifted code, `fprintf` returns 0 without changing memory (a stand-in:
the bridge has no model of the C library's `fprintf`), and `exit` is the track's (`Libc.ext`).
`callees`, `io_mem` and `stderr_holds` check the hypotheses, with `Io` the property that the stream
`stderr` holds may be used (`Usable`: what `callExt` needs of `fprintf`'s first argument), `exits`
applies the theorem, and the `#guard`s run the lifted code: both paths stop with `exit(3)`.

`memDead` and `memChanged`: the same runs where `Io` or `StderrHolds` fails, because the stream
`stderr` holds has ended or `stderr` was changed in place, are undefined behaviour at the first
`fprintf` (`callExt` rejects its first argument), so the `Io` that the record asks for is needed.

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
  arb _ := 0

/-- The `Env` of the example: `BZ2_bzlibVersion` is its lifted code with one block of fuel,
`fprintf` returns `v` without changing memory, and `exit` and the rest are `Libc.ext`'s. -/
def withResult (v : Bits 32) : Env :=
  { base with
    call := fun f args =>
      if f = "BZ2_bzlibVersion" then Fn.BZ2_bzlibVersion.entry base 1 args
      else if f = "fprintf" then pure (.int 32 v)
      else Libc.ext (fun g _ => ub s!"{g} called") f args }

/-- A fully defined return value, as in the original model. -/
def env : Env := withResult 0

/-- The memory: `stderr` (object 0) holds a pointer to object 1, the stream. -/
def mem : Mem :=
  #[{ bytes := (encodePtr (.mem 1 0)).toArray, kind := .global },
    { bytes := Array.replicate 8 (.val 0), kind := .global }]

/-- `stderr` holds the stream in `mem`. -/
theorem stderr_holds : StderrHolds env.glob mem (.mem 1 0) :=
  ⟨0, 0, _, rfl, rfl, rfl, le_rfl, by decide, rfl, rfl⟩

/-- What the example's `fprintf` needs of the memory (`Io`): the stream `stderr` holds may be used
(`callExt` makes a call with a pointer into a dead object undefined behaviour). -/
def Io (m : Mem) : Prop := ∀ s, StderrHolds glob m s → Usable m s

/-- In `mem`, the stream `stderr` holds is object 1, which is live. -/
theorem io_mem : Io mem := by
  intro s hs
  obtain ⟨b, o, obj, hg, hb, hl, h0, hn, ha, hr⟩ := hs
  have hg' : glob "stderr" = .mem 0 0 := rfl
  rw [hg'] at hg
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ o = 0 := by simpa [eq_comm] using hg
  have hobj : mem[0]? = some obj := hb
  obtain rfl : obj = { bytes := (encodePtr (.mem 1 0)).toArray, kind := .global } :=
    (Option.some.inj hobj).symm
  have hr' : encodePtr (.mem 1 0) = encodePtr s := hr
  have hs1 : s = .mem 1 0 := by
    have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    have := congrArg List.head? hr'
    simp only [encodePtr, h8, List.map_cons, List.head?_cons, Option.some.injEq,
      Byte.frag.injEq] at this
    exact this.1.symm
  subst hs1
  exact ⟨_, rfl, rfl⟩

/-- `withResult v` meets `Callees` for every `errcode` and every result mask. -/
theorem callees (arg : BitVec 32) (v : Bits 32) : Callees (withResult v) Io arg where
  version := by
    have h : (withResult v).call "BZ2_bzlibVersion" = Fn.BZ2_bzlibVersion.entry base 1 := rfl
    rw [h]
    exact Fn.BZ2_bzlibVersion.entry_spec base 1 le_rfl
  fprintf1 := fun m s hio hs => by
    refine ⟨v, m, ?_, fun _ => ⟨hio, s, hs⟩⟩
    rw [run_callExt]
    · rfl
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hio s hs
      · trivial
      · rfl
      · trivial
  fprintf2 := fun _ m s hio hs => by
    refine ⟨v, m, ?_⟩
    rw [run_callExt]
    · rfl
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hio s hs
      · trivial
  exit := fun m => exit_libc (withResult v) (fun g _ => ub s!"{g} called") rfl m

/-- What `assertHFail_exits` says of this call: with three blocks of fuel or more, the run ends
with `exit(3)`, whatever `errcode`. -/
theorem exits (arg : BitVec 32) (fuel : Nat) :
    (lifted env (fuel + 3) arg).run mem = .error (.exit 3) :=
  assertHFail_exits env Io arg (callees arg 0) mem _ io_mem stderr_holds (by decide) fuel

/-- How the run with `fuel` blocks of fuel in the memory `m` stops, if it does not return. -/
def outcomeIn (m : Mem) (fuel : Nat) (arg : BitVec 32) : Option Stop :=
  match (lifted env fuel arg).run m with
  | .ok _ => none
  | .error e => some e

/-- How the run in `mem` stops, if it does not return. -/
def outcome (fuel : Nat) (arg : BitVec 32) : Option Stop := outcomeIn mem fuel arg

-- Both paths stop with `exit(3)`: `errcode = 1007` passes three blocks, any other two.
#guard outcome 3 1007 == some (.exit 3)
#guard outcome 2 1007 == some .fuel
#guard outcome 2 1001 == some (.exit 3)
#guard outcome 3 3001 == some (.exit 3)

/-! ## Why `Io` says the stream may be used

`fprintf` is a `callExt`, which rejects an argument that is a pointer that may not be used (one
into an object whose lifetime ended, an invalid one) before the `Env` sees it, so no `Env` can make
those calls return. In `memDead` the slot still satisfies `StderrHolds`, but `Io` fails.
In `memChanged` the slot fails `StderrHolds`. Both runs stop at the first call.
The same calls in `mem` reach `exit(3)` as checked above. -/

/-- `mem` after the stream's lifetime ended: object 1 is dead, and `stderr` still holds its
address. -/
def memDead : Mem := mem.modify 1 fun o => { o with live := false }

/-- `mem` with a byte of the pointer `stderr` holds overwritten by an integer: `stderr` loads as an
invalid pointer. -/
def memChanged : Mem :=
  mem.modify 0 fun o => { o with bytes := o.bytes.set! 3 (.val 0) }

-- The stream is dead: the first `fprintf` is passed a pointer into an object whose lifetime ended
-- (with either `errcode`, since it is the first call that stops).
#guard outcomeIn memDead 3 1007 ==
  some (.ub "use in an argument of external function fprintf of a pointer to an object whose \
    lifetime ended (C11 6.2.4p2)")
#guard outcomeIn memDead 2 1001 == outcomeIn memDead 3 1007
-- `stderr` was changed in place: it loads as an invalid pointer, which the call is passed.
#guard outcomeIn memChanged 3 1007 ==
  some (.ub "use in an argument of external function fprintf of an invalid pointer (changed in \
    place: stricter than C)")

/-- Both ignored `fprintf` results can be entirely undefined. -/
example : (lifted (withResult (Bits.undef 0)) 3 1007).run mem = .error (.exit 3) :=
  assertHFail_exits (withResult (Bits.undef 0)) Io 1007 (callees 1007 (Bits.undef 0))
    mem (.mem 1 0) io_mem stderr_holds (by decide) 0

/-- The old assumptions allow `Io := fun _ => True` for this stub. The unchecked
`fprintf` returns a defined integer and preserves every memory and hence `StderrHolds`. -/
theorem old_fprintf (args : List Val) (m : Mem) :
    (env.call "fprintf" args).run m = .ok (.int 32 0, m) := rfl

/-- The dead-stream run still meets the old load hypothesis. -/
theorem dead_stderr_holds : StderrHolds env.glob memDead (.mem 1 0) :=
  ⟨0, 0, _, rfl, rfl, rfl, le_rfl, by decide, rfl, rfl⟩

/-- In the layout of the differential test (`bridge/tests/RunLibrary.lean`: the globals at
`globalAddr Globals.all fun _ => .null`), `stderr` is null, so the run is undefined behaviour at
its first instruction. That test does not model the C library's stdio (its `fprintf` is
undefined behaviour too), so a run of it that reached this function would stop there with
undefined behaviour instead of `exit(3)`. -/
theorem test_layout_ub (E : Env) (hglob : E.glob = globalAddr Globals.all fun _ => .null)
    (arg : BitVec 32) (m : Mem) (hroom : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 1) arg).run m = .error (.ub "access through the null pointer") :=
  assertHFail_stderr_null E arg m hroom fuel (by rw [hglob, globalAddr_stderr])

/-! ## The stack bound is tight

`BZ2_bz__AssertH__fail_stack` takes `StackRoom E m 0` (and that the calls to `BZ2_bzlibVersion`,
`fprintf` and `exit` fit, `Env.CallsFit`): the function allocates no stack object, so the bound is
0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` is `env`
with no stack at all (`E.stack = 0`; `BZ2_bzlibVersion` runs in `noStackBase`) and `mem` has no
stack object, so `StackRoom noStack mem 0` holds with equality, and the run above still ends with
`exit(3)`, not with `Stop.stack`. -/

/-- `base` with no stack at all. -/
def noStackBase : Env := { base with stack := 0 }

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env :=
  { env with
    stack := 0
    call := fun f args =>
      if f = "BZ2_bzlibVersion" then Fn.BZ2_bzlibVersion.entry noStackBase 1 args
      else env.call f args }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- The calls fit: `BZ2_bzlibVersion` by its own bound (0), `fprintf` returns a value and changes
nothing, and `exit` ends the run. -/
theorem fits : noStack.CallsFit (· ∈ ["BZ2_bzlibVersion", "fprintf", "exit"]) := by
  refine Env.CallsFit.of_neutral fun f hf args => ?_
  have hf : f = "BZ2_bzlibVersion" ∨ f = "fprintf" ∨ f = "exit" := by simpa using hf
  rcases hf with rfl | rfl | rfl
  · have h : noStack.call "BZ2_bzlibVersion" args =
        Fn.BZ2_bzlibVersion.entry noStackBase 1 args := by simp [noStack]
    rw [h]
    exact StackNeutral.of_stack_eq (E := noStackBase) (E' := noStack) rfl
      (Fn.BZ2_bzlibVersion.entry_neutral noStackBase 1 args)
  · exact StackNeutral.pure trivial
  · show StackNeutral noStack _ (Libc.ext (fun g _ => ub s!"{g} called") "exit" args)
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact StackNeutral.ub _
    · exact StackNeutral.bind' (StackNeutral.valAsInt_neutral 32 a) fun x =>
        StackNeutral.bind' (StackNeutral.defd_neutral x _) fun y => StackNeutral.throw_exit _
    · exact StackNeutral.ub _

/-- What `BZ2_bz__AssertH__fail_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (BZ2_bz__AssertH__fail_stack noStack fits mem args fuel room.1).1

/-- How the run in `mem` in `noStack` stops, if it does not return. -/
def outcomeNoStack (fuel : Nat) (arg : BitVec 32) : Option Stop :=
  match (lifted noStack fuel arg).run mem with
  | .ok _ => none
  | .error e => some e

-- Both paths end with `exit(3)` with no room to spare, as with room.
#guard outcomeNoStack 3 1007 == some (.exit 3)
#guard outcomeNoStack 2 1001 == some (.exit 3)

end Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail.Example

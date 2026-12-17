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

/-- The `Env` of the example: `BZ2_bzlibVersion` is its lifted code with one block of fuel,
`fprintf` returns 0 and changes nothing, and `exit` and the rest are `Libc.ext`'s. -/
def env : Env :=
  { base with
    call := fun f args =>
      if f = "BZ2_bzlibVersion" then Fn.BZ2_bzlibVersion.entry base 1 args
      else if f = "fprintf" then pure (.int 32 0)
      else Libc.ext (fun g _ => ub s!"{g} called") f args }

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

/-- `env` meets `Callees` for every `errcode`, with `Io` as above. -/
theorem callees (arg : BitVec 32) : Callees env Io arg where
  version := by
    have h : env.call "BZ2_bzlibVersion" = Fn.BZ2_bzlibVersion.entry base 1 := rfl
    rw [h]
    exact Fn.BZ2_bzlibVersion.entry_spec base 1 le_rfl
  fprintf1 := fun m s hio hs => by
    refine ⟨0, m, ?_, hio, s, hs⟩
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
    refine ⟨0, m, ?_⟩
    rw [run_callExt]
    · rfl
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hio s hs
      · trivial
  exit := fun m => exit_libc env (fun g _ => ub s!"{g} called") rfl m

/-- What `assertHFail_exits` says of this call: with three blocks of fuel or more, the run ends
with `exit(3)`, whatever `errcode`. -/
theorem exits (arg : BitVec 32) (fuel : Nat) :
    (lifted env (fuel + 3) arg).run mem = .error (.exit 3) :=
  assertHFail_exits env Io arg (callees arg) mem _ io_mem stderr_holds fuel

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

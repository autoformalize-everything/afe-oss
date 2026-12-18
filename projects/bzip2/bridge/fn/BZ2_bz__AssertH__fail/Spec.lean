import fn.BZ2_bz__AssertH__fail.Proof

/-!
# What a caller may assume of `BZ2_bz__AssertH__fail`

The library calls `BZ2_bz__AssertH__fail` only through the macro `AssertH`
(`bzlib_private.h:59-60`), when one of its internal checks fails, passing the check's number as
`errcode`: an `int` constant, as in `AssertH ( j < 256, 1005 )` (`blocksort.c:328`).
`Spec E Io call` says what `E.call "BZ2_bz__AssertH__fail"` must do: called with one `int`, from a
memory that has `Io`, in which `stderr` holds a stream and that has room for its stack objects
(`StackRoom E m 0`: it has none), it ends the run with `exit(3)`. `entry_spec`: the lifted `entry`
meets it, given three blocks of fuel or more, in an `Env` that meets `Callees E Io errcode` for
every `errcode`.

There is no `Post`: the call does not return, so a caller's run that makes it ends there, with
status 3. A caller whose statement says that its run returns has to show that the call is not
made, that is, that its `AssertH` conditions hold.
-/

namespace Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail

open Bzip2.Bridge

/-- The calls `Spec` speaks of: one `int` argument, `errcode`, of any value, from a memory that
has `Io` and in which `stderr` holds a stream. -/
def Pre (glob : String → Ptr) (Io : Mem → Prop) (args : List Val) (m : Mem) : Prop :=
  ∃ (errcode : BitVec 32) (s : Ptr), args = [.int 32 errcode] ∧ Io m ∧ StderrHolds glob m s

/-- What a caller may assume of `E.call "BZ2_bz__AssertH__fail"`: a call that meets `Pre`, from a
memory with room for its stack objects, ends the run with `exit(3)`. -/
def Spec (E : Env) (Io : Mem → Prop) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E.glob Io args m → (call args).run m = .error (.exit 3)

/-- `entry`, as `Env.call` runs it, with one `int` and three blocks of fuel or more:
`assertHFail_exits`'s outcome. -/
theorem entry_exits (E : Env) (Io : Mem → Prop) (errcode : BitVec 32)
    (hc : Callees E Io errcode) (m : Mem) (s : Ptr) (hio : Io m) (hs : StderrHolds E.glob m s)
    (hroom : StackRoom E m 0) (fuel : Nat) :
    (entry E (fuel + 3) [.int 32 errcode]).run m = .error (.exit 3) := by
  simp only [entry, run_bind, Val.asInt, ↓reduceDIte, run_pure,
    assertHFail_exits E Io errcode hc m s hio hs hroom fuel]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "BZ2_bz__AssertH__fail"`), in
any `Env` whose callees meet `Callees` for every `errcode`, given three blocks of fuel or more. -/
theorem entry_spec (E : Env) (Io : Mem → Prop) (hc : ∀ errcode, Callees E Io errcode)
    (fuel : Nat) (hfuel : 3 ≤ fuel) : Spec E Io (entry E fuel) := by
  rintro args m hroom ⟨errcode, s, rfl, hio, hs⟩
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel - 3, by omega⟩
  exact entry_exits E Io errcode (hc errcode) m s hio hs hroom n

end Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail

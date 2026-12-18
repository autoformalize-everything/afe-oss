import fn.BZ2_bzCompressEnd.Proof

/-!
# Pointers that may not be used: the owner, the target of a free, the opaque pointer

The statement of `BZ2_bzCompressEnd` is narrower than a model without lifetimes would need, in
two places, and each has a run here that is undefined behaviour:

* `BadParameter.wrongOwner` (`Spec.lean`) asks that the owner the state holds (`s->strm`, read at
  `bzlib.c:474`) be `Usable`. The lifted code compares that pointer with the stream (block `bb8`),
  and a comparison that uses a pointer into an object whose lifetime ended is undefined behaviour
  (C11 6.2.4p2, 6.5.9p6): no `BZ_PARAM_ERROR` is returned then, so the statement does not cover it.
* `FreeSpec.callback` is stated with `callExt` (the free through `strm->bzfree`, `callInd`), which
  rejects an argument that is a pointer that may not be used: the target of the free, or the
  `opaque` pointer, after its lifetime ended.

The lifted `BZ2_bzCompressEnd` runs on a stream (object 0) whose state (object 1) holds the owner
in its first field. `result` and `stop` say what the run returns or how it stops. Each run with a
pointer that may not be used (an object whose lifetime ended, an invalid pointer, one without
provenance) is next to the same run with one that may.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd.Example

open Bzip2.Bridge

/-- An environment whose one call is `bzfree`, which returns `void` and changes nothing (a stand-in
for the allocator's callback: the bridge has no model of it). -/
def env : Env where
  glob _ := .null
  call f _ := if f = "bzfree" then pure .void else ub s!"{f} called"
  arb _ := 0

/-- How the run on the stream stops, if it does not return. -/
def stop (m : Mem) : Option Stop :=
  match (lifted env 11 (.mem 0 0)).run m with
  | .ok _ => none
  | .error e => some e

/-- What the run on the stream returns, if it does. -/
def result (m : Mem) : Option (BitVec 32) :=
  match (lifted env 11 (.mem 0 0)).run m with
  | .ok (r, _) => some r.val
  | .error _ => none

/-! ## The owner (parameter error) -/

/-- Object 0 is the stream: 80 bytes, its `state` field (byte 48) holding a pointer to object 1.
Object 1 is the state: its first field (`strm`, the owner) holds `owner`. Object 2 is what the owner
may point into, live or not. -/
def mem (owner : Ptr) (live : Bool) : Mem :=
  #[{ bytes := Array.replicate 48 (.val 0) ++ (encodePtr (.mem 1 0)).toArray ++
        Array.replicate 24 (.val 0), kind := .heap },
    { bytes := (encodePtr owner).toArray ++ Array.replicate 40 (.val 0), kind := .heap },
    { bytes := Array.replicate 8 (.val 0), kind := .heap, live := live }]

-- An owner that is another live object, or null: `BZ_PARAM_ERROR` (`-2`), as `BadParameter` says.
#guard result (mem (.mem 2 0) true) == some (BitVec.ofInt 32 (-2))
#guard result (mem .null true) == some (BitVec.ofInt 32 (-2))
-- An owner that points into an object whose lifetime ended: undefined behaviour at the comparison.
#guard stop (mem (.mem 2 0) false) ==
  some (.ub "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2)")
-- So is one that was changed in place, or made by `inttoptr`.
#guard stop (mem .invalid true) ==
  some (.ub "comparison of an invalid pointer (changed in place: stricter than C)")
#guard stop (mem .noprov true) ==
  some (.ub "comparison of a pointer without provenance (inttoptr: stricter than C)")

/-- With the owner's object live, `BadParameter` holds: the run above returns `BZ_PARAM_ERROR`. -/
theorem live_owner_bad : BadParameter (mem (.mem 2 0) true) (.mem 0 0) :=
  .wrongOwner (b := 0) (off := 0) (s := 1) (stateOff := 0) (owner := .mem 2 0) rfl
    ⟨⟨rfl, by decide, by decide⟩, by decide⟩ rfl ⟨⟨rfl, by decide, by decide⟩, by decide⟩
    ⟨_, rfl, rfl⟩ (by decide)

/-- With its lifetime ended, it does not: the run above is undefined behaviour, and the
parameter-error theorem would give `BZ_PARAM_ERROR` for the same memory. -/
theorem dead_owner_not_bad : ¬ BadParameter (mem (.mem 2 0) false) (.mem 0 0) := by
  intro h
  have h1 := BZ2_bzCompressEnd_param_error env h 0
  have h2 : (lifted env (0 + 4) (.mem 0 0)).run (mem (.mem 2 0) false) =
      .error (.ub "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2)") := rfl
  rw [h2] at h1
  cases h1

/-! ## The free: its target and the opaque pointer -/

/-- A teardown that frees one workspace. Object 0 is the stream (`state` at byte 48 holds object 1,
`bzfree` at 64 the function `bzfree`, `opaque` at 72 object 3). Object 1 is the state (`strm` at
byte 0 holds the stream, `arr1` at 24 object 2, `arr2` at 32 and `ftab` at 40 are null). Objects 2
(the workspace, the target of the free) and 3 (what `opaque` points into) are live or not. -/
def memFree (workspaceLive opaqueLive : Bool) : Mem :=
  #[{ bytes := Array.replicate 48 (.val 0) ++ (encodePtr (.mem 1 0)).toArray ++
        Array.replicate 8 (.val 0) ++ (encodePtr (.fn "bzfree")).toArray ++
        (encodePtr (.mem 3 0)).toArray, kind := .heap },
    { bytes := (encodePtr (.mem 0 0)).toArray ++ Array.replicate 16 (.val 0) ++
        (encodePtr (.mem 2 0)).toArray ++ (encodePtr .null).toArray ++ (encodePtr .null).toArray,
      kind := .heap },
    { bytes := Array.replicate 8 (.val 0), kind := .heap, live := workspaceLive },
    { bytes := Array.replicate 8 (.val 0), kind := .heap, live := opaqueLive }]

-- The workspace and the opaque pointer's object live: the free is called, `BZ_OK` (`0`).
#guard result (memFree true true) == some 0
-- The workspace has had its lifetime ended (it was freed before): its pointer is compared with
-- null before the call (`s->arr1 != NULL`), which already is a use of it.
#guard stop (memFree false true) ==
  some (.ub "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2)")
-- The `opaque` pointer is only passed on, as the first argument of `bzfree`: `callExt` rejects it
-- when its object's lifetime has ended.
#guard stop (memFree true false) ==
  some (.ub "use in an argument of external function bzfree of a pointer to an object whose \
    lifetime ended (C11 6.2.4p2)")

/-- All premises of the old wrong-owner case still hold on the dead-owner input. -/
theorem old_owner :
    let m := mem (.mem 2 0) false
    PtrSlot m[0]! 48 (.mem 1 0) ∧ PtrSlot m[1]! 0 (.mem 2 0) ∧
      Ptr.mem 2 0 ≠ .mem 0 0 :=
  ⟨⟨⟨rfl, by decide, by decide⟩, by decide⟩, ⟨⟨rfl, by decide, by decide⟩, by decide⟩,
    by decide⟩

/-- The single-workspace example with the original allocator contract. The stub changes
no bytes, owns the workspace and state, and has a trivial representation invariant. -/
def layout : Layout := ⟨⟨0, 0⟩, ⟨1, 0⟩, some ⟨2, 0⟩, none, none⟩

/-- The allocator used by `env`. -/
def allocator : Allocator := ⟨fun _ m => m, fun _ => True⟩

/-- The old success premises, with the unchecked callback inlined at the two actual
targets. There are no other workspace callbacks. Preservation and clearing for this
allocator are immediate since its representation predicate is True. -/
theorem old_teardown (w o : Bool) :
    let s : AllocatorState := ⟨memFree w o, [⟨2, 0⟩, ⟨1, 0⟩], none⟩
    ClosePre layout allocator s ∧ s.owned.Nodup ∧
    (⟨2, 0⟩ : Address) ∈ s.owned ∧
    layout.state ∈ (layout.afterFtab allocator s).owned ∧
    ReadsPtr s.memory layout.stream 64 (.fn "bzfree") ∧
    ReadsPtr s.memory layout.stream 72 (.mem 3 0) ∧
    (∀ p : Address, (env.call "bzfree" [.ptr (.mem 3 0), .ptr p.ptr]).run s.memory =
      .ok (.void, s.memory)) := by
  cases w <;> cases o
  all_goals
    refine ⟨?_, by decide, by decide, by decide, ?_, ?_, fun _ => rfl⟩
    · constructor
      all_goals exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
    · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
    · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd.Example

import Bzip2.Bridge.Link
import fn.BZ2_bzCompressEnd.Proof
import fn.BZ2_bzCompressEnd.Stack

/-!
# Pointers that may not be used: the owner, the target of a free, the opaque pointer

The statement of `BZ2_bzCompressEnd` is narrower than a model without lifetimes would need, in
two places, and each has a run here that is undefined behaviour:

* `BadParameter.wrongOwner` (`Spec.lean`) asks that the owner the state holds (`s->strm`, read at
  `bzlib.c:474`) be `Usable`. The lifted code compares that pointer with the stream (block `bb8`),
  and a comparison that uses a pointer into an object whose lifetime ended is undefined behaviour
  (C11 6.2.4p2, 6.5.9p6): no `BZ_PARAM_ERROR` is returned then, so the statement does not cover it.
  The quirk `cmpDeadPtr` (`Bzip2/Bridge/Quirks.lean`) defines exactly this comparison, as one of
  addresses: the last section runs the dead owner with the quirk off (the undefined behaviour
  above) and on, at an address other than the stream's (`BZ_PARAM_ERROR`) and at the stream's (the
  check passes and the teardown frees the state).
* `FreeSpec.callback` is stated with `callExt` (the free through `strm->bzfree`, `callInd`), which
  rejects an argument that is a pointer that may not be used: the target of the free, or the
  `opaque` pointer, after its lifetime ended. No quirk defines these.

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

/-- What a comparison with a pointer to an object whose lifetime ended stops with when the quirk
`cmpDeadPtr` is off: its message names the quirk that would define it. -/
def deadMsg : String :=
  "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2; defined under quirk \
    cmpDeadPtr)"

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
#guard stop (mem (.mem 2 0) false) == some (.ub deadMsg)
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
parameter-error theorem would give `BZ_PARAM_ERROR` for the same memory. (The theorems under the
quirk `cmpDeadPtr` cover it: the last section.) -/
theorem dead_owner_not_bad : ¬ BadParameter (mem (.mem 2 0) false) (.mem 0 0) := by
  intro h
  have h1 := BZ2_bzCompressEnd_param_error env h (by decide) 0
  have h2 : (lifted env (0 + 4) (.mem 0 0)).run (mem (.mem 2 0) false) =
      .error (.ub deadMsg) := rfl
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
#guard stop (memFree false true) == some (.ub deadMsg)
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

/-! ## A dead owner, under the quirk `cmpDeadPtr`

The quirk (`Bzip2/Bridge/Quirks.lean`) makes the comparison of the owner with the stream defined
when the owner is dead: the two addresses are compared (`bzlib.c:474`). `envQ q` is `env` with the
quirk set to `q`, and with a `bzfree` that frees its target (`Libc.free`), so that a run shows which
objects the teardown frees. `memDead at` allocates and frees the original stream (object 0) at
`at`, then places the copy (object 1) using `Placement.reuse`. The state and its workspace are
objects 2 and 3, and `opaque` points into object 4. -/

/-- `env` with the quirk `cmpDeadPtr` set to `q`, and a `bzfree` that frees its second argument. -/
def envQ (q : Bool) : Env where
  glob _ := .null
  call f args :=
    match f, args with
    | "bzfree", [_, .ptr p] => do Libc.free p; pure .void
    | _, _ => ub s!"{f} called"
  arb _ := 0
  quirks := { cmpDeadPtr := q }

/-- The address `Placement.reuse` chooses when there are no live objects. -/
def streamAt : Nat := Mem.first env.addrBase

/-- Allocate the original, end its lifetime and allocate the copy. The state retains the stale
back-pointer. Initialize the state, workspace and opaque object after the two stream allocations. -/
def memDead (ownerAt : Nat) : Mem :=
  let setup : M Unit := do
    let owner ← Libc.mallocAt (fun _ _ => ownerAt) 80
    Libc.free owner
    let copy ← Libc.mallocAt (Placement.reuse env.addrBase) 80
    let state ← Libc.malloc 48
    let workspace ← Libc.malloc 8
    let opaquePtr ← Libc.malloc 8
    storePtr state (← gep copy [48]) 8
    storePtr (.fn "bzfree") (← gep copy [64]) 8
    storePtr opaquePtr (← gep copy [72]) 8
    storePtr owner state 8
    storePtr workspace (← gep state [24]) 8
    storePtr .null (← gep state [32]) 8
    storePtr .null (← gep state [40]) 8
  ((setup.run #[]).toOption.map Prod.snd).getD #[]

/-- How the run on the stream stops under the quirk `q`, if it does not return. -/
def stopQ (q : Bool) (m : Mem) : Option Stop :=
  match (lifted (envQ q) 11 (.mem 1 0)).run m with
  | .ok _ => none
  | .error e => some e

/-- What the run on the stream returns under the quirk `q`, if it does. -/
def resultQ (q : Bool) (m : Mem) : Option (BitVec 32) :=
  match (lifted (envQ q) 11 (.mem 1 0)).run m with
  | .ok (r, _) => some r.val
  | .error _ => none

/-- The memory the run on the stream leaves under the quirk `q`, if it returns. -/
def finalQ (q : Bool) (m : Mem) : Option Mem :=
  match (lifted (envQ q) 11 (.mem 1 0)).run m with
  | .ok (_, m') => some m'
  | .error _ => none

/-- Which objects are live in the memory the run leaves. -/
def liveQ (q : Bool) (m : Mem) : Option (Array Bool) := (finalQ q m).map (·.map (·.live))

-- Without the quirk the dead owner is undefined behaviour, whatever its address.
#guard stopQ false (memDead streamAt) == some (.ub deadMsg)
#guard stopQ false (memDead (streamAt + 4096)) == some (.ub deadMsg)
-- With the quirk, at an address other than the stream's the check catches the stale owner:
-- `BZ_PARAM_ERROR`, memory as it was.
#guard resultQ true (memDead (streamAt + 4096)) == some (BitVec.ofInt 32 (-2))
#guard finalQ true (memDead (streamAt + 4096)) == some (memDead (streamAt + 4096))
-- At the stream's address (the allocator gave the stream the original's memory) the check
-- passes: the run goes on, returns `BZ_OK` and frees the workspace and the state (objects 3 and 2).
#guard resultQ true (memDead streamAt) == some 0
#guard liveQ true (memDead streamAt) == some #[false, true, false, false, true]
-- The quirk defines the comparison and nothing else: a dead workspace passes its comparison with
-- null but its pointer is then an argument of the external `bzfree`, which stays undefined.
#guard stopQ true ((memDead streamAt).modify 3 fun o => { o with live := false }) ==
  some (.ub "use in an argument of external function bzfree of a pointer to an object whose \
    lifetime ended (C11 6.2.4p2)")

/-- The allocator of `envQ`: `bzfree` ends the lifetime of its target. Its representation
predicate is trivial. -/
def allocatorQ : Allocator :=
  ⟨fun p m => m.modify p.block fun o => { o with live := false }, fun _ => True⟩

/-- At another address, the premises of `BadParameterDead` hold: the theorem
`BZ2_bzCompressEnd_param_error_dead_owner` applies to this memory. -/
theorem other_address_bad : BadParameterDead (envQ true) (memDead (streamAt + 4096)) (.mem 1 0) :=
  .deadOwner (b := 1) (off := 0) (s := 2) (stateOff := 0) (owner := .mem 0 0) rfl
    ⟨⟨rfl, by decide, by decide⟩, by decide⟩ rfl ⟨⟨rfl, by decide, by decide⟩, by decide⟩
    rfl (by decide)

-- The different-address theorem instantiated on the fixture.
example :
    (lifted (envQ true) (0 + 4) (.mem 1 0)).run (memDead (streamAt + 4096)) =
      .ok (BitVec.ofInt 32 (-2), memDead (streamAt + 4096)) :=
  BZ2_bzCompressEnd_param_error_dead_owner (envQ true) rfl other_address_bad (by decide) 0

/-- The stream copy, its state and its one workspace. -/
def layoutQ : Layout := ⟨⟨1, 0⟩, ⟨2, 0⟩, some ⟨3, 0⟩, none, none⟩

/-- The teardown of the stream at `streamAt`, with the dead owner at the same address. -/
def deadState : AllocatorState := ⟨memDead streamAt, [⟨3, 0⟩, ⟨2, 0⟩], none⟩

/-- At the stream's address, the premises of `BZ2_bzCompressEnd_dead_owner_passes` hold (so the
theorem is not vacuous: the dead owner's address can equal the stream's). -/
theorem same_address_pre :
    ClosePreDead (envQ true) layoutQ allocatorQ deadState (.mem 0 0) ∧
      TeardownSpec (envQ true) layoutQ allocatorQ deadState := by
  have valid : Callback.Free "bzfree" := Or.inr (fun _ _ _ => rfl)
  refine ⟨⟨?_, ?_, rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩, trivial, by decide, ?_, ?_, ?_, ?_,
    fun _ => trivial⟩
  -- The reads of pointer fields and the final write: each is in range in the memory it is in.
  · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
  · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
  · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
  · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
  · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
  · exact ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩
  · exact ⟨_, rfl, ⟨rfl, by decide, by decide⟩, by decide⟩
  -- The calls of `bzfree`: on the workspace (object 3), then on the state (object 2).
  · intro p hp
    obtain rfl : p = ⟨3, 0⟩ := (Option.some.inj hp).symm
    exact ⟨by decide, fun _ => trivial, fun _ => ⟨"bzfree", .mem 4 0, valid,
      ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩,
      ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩, rfl⟩⟩
  · intro p hp
    cases hp
  · intro p hp
    cases hp
  · exact ⟨by decide, fun _ => trivial, fun _ => ⟨"bzfree", .mem 4 0, valid,
      ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩,
      ⟨_, rfl, ⟨⟨rfl, by decide, by decide⟩, by decide⟩⟩, rfl⟩⟩

/-- The teardown that goes on frees the workspace and then the state, as the run above shows. -/
theorem released_example : layoutQ.released = [⟨3, 0⟩, ⟨2, 0⟩] := rfl

-- The theorem for this memory: the owner is not the stream, the call returns `BZ_OK`, and the
-- allocations the teardown released are those of `Layout.released`.
example :=
  BZ2_bzCompressEnd_dead_owner_passes (envQ true) rfl same_address_pre.1 same_address_pre.2
    (by decide) 0

/-! ## The stack bound is tight

`BZ2_bzCompressEnd_stack` takes `StackRoom E m 0` (and that the calls through `bzfree` fit,
`Env.CallsFit`): the function allocates no stack object, so the bound is 0 bytes, the least a bound
can be. Here it is reached with nothing to spare: `noStack` is `env` with no stack at all
(`E.stack = 0`) and `memFree true true` has no stack object, so `StackRoom noStack (memFree true
true) 0` holds with equality, and the teardown above, which calls `bzfree` twice, still returns
`BZ_OK`. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse (memFree true true) + 0 = noStack.stack`. -/
theorem room :
    StackRoom noStack (memFree true true) 0 ∧
      Mem.stackUse (memFree true true) = noStack.stack := ⟨by decide, rfl⟩

/-- The stub `bzfree` returns `void` and changes nothing. -/
theorem call_bzfree (args : List Val) (m : Mem) :
    (noStack.call "bzfree" args).run m = .ok (.void, m) := rfl

/-- Any other call is undefined behaviour in `env`. -/
theorem call_other (f : String) (hf : f ≠ "bzfree") (args : List Val) (m : Mem) :
    ∃ w, (noStack.call f args).run m = .error (.ub w) :=
  ⟨s!"{f} called", by simp [noStack, env, hf, ub]; rfl⟩

/-- Every call fits: neither stops with `Stop.stack` and neither changes the memory it returns. -/
theorem fits : noStack.CallsFit [("*", 0)] := by
  refine Env.CallsFit.of_unchanged (fun f _ _ args m => ?_) (fun f _ _ args m r m' h => ?_)
  all_goals by_cases hf : f = "bzfree"
  · subst hf; rw [call_bzfree]; simp
  · obtain ⟨w, hw⟩ := call_other f hf args m; rw [hw]; simp
  · subst hf; rw [call_bzfree] at h; exact (congrArg Prod.snd (Except.ok.inj h)).symm
  · obtain ⟨w, hw⟩ := call_other f hf args m; rw [hw] at h; cases h

/-- What `BZ2_bzCompressEnd_stack` says of any run from `memFree true true` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run (memFree true true) ≠ .error .stack :=
  (BZ2_bzCompressEnd_stack noStack fits (memFree true true) args fuel room.1).1

/-- What the run on the stream returns in `noStack`, if it does. -/
def resultNoStack (m : Mem) : Option (BitVec 32) :=
  match (lifted noStack 11 (.mem 0 0)).run m with
  | .ok (r, _) => some r.val
  | .error _ => none

-- The teardown, with two calls of `bzfree`, returns `BZ_OK` with no room to spare, as with room.
#guard resultNoStack (memFree true true) == some 0 && result (memFree true true) == some 0
-- The parameter error returns too.
#guard resultNoStack (mem (.mem 2 0) true) == some (BitVec.ofInt 32 (-2))

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd.Example

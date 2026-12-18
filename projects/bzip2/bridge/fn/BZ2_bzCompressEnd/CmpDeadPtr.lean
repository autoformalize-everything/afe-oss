import fn.BZ2_bzCompressEnd.Spec

/-!
# The owner check on a dead owner, under the quirk `cmpDeadPtr`

`BZ2_bzCompressEnd` compares the stream it is given with the owner its state holds
(`s->strm != strm`, `bzlib.c:474`). Without the quirk, a dead owner (the original stream was
freed, and this is a copy) makes the comparison undefined behaviour (C11 6.2.4p2), so the strict
`BadParameter` (`Spec.lean`) asks for an owner that may be used (`Usable`).

With `E.quirks.cmpDeadPtr = true` (`Bzip2/Bridge/Quirks.lean`) the comparison is defined for a dead
owner: the addresses compare. This file says what the hypotheses of the two results are:

* the owner is dead and its address differs from the stream's: `BadParameterDead`, and the function
  returns `BZ_PARAM_ERROR` (`BZ2_bzCompressEnd_param_error_dead_owner`);
* the owner is dead and its address is the stream's, because the allocator gave the stream the
  address the original had: `ClosePreDead`, and the check passes, so the function goes on and frees
  the state and the workspaces that the state names, as `Layout.released` lists them
  (`BZ2_bzCompressEnd_dead_owner_passes`).

Both are extra results: the strict theorems (`Proof.lean`) are unchanged and hold for every value
of `E.quirks`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd

open Bzip2.Bridge

/-- The state's owner is a pointer into an object whose lifetime ended, and its address differs
from the stream's: the case of a wrong owner that is undefined behaviour without the quirk
(`BadParameter.wrongOwner` needs an owner that may be used). -/
inductive BadParameterDead (E : Env) (m : Mem) : Ptr → Prop where
  | deadOwner {b off s stateOff : Nat} {obj stateObj : Obj} {owner : Ptr}
      (atStream : m[b]? = some obj) (state : PtrSlot obj (off + 48) (.mem s stateOff))
      (atState : m[s]? = some stateObj) (back : PtrSlot stateObj stateOff owner)
      (dead : owner.dead m = true)
      (differs : owner.addr? E m ≠ (Ptr.mem b off).addr? E m) :
      BadParameterDead E m (.mem b off)

/-- The allocations the teardown releases, in the order it frees them: the workspaces that are not
null (`arr1`, `arr2`, `ftab`), then the state (`bzlib.c:476-481`). -/
def Layout.released (d : Layout) : List Address :=
  d.arr1.toList ++ d.arr2.toList ++ d.ftab.toList ++ [d.state]

/-- `ClosePre`, for a state whose back-pointer is not the stream. It is `owner`, a pointer into an
object whose lifetime ended, with the address of the stream: the allocator gave the stream the
address the original (the owner) had. The reads and the final write are as in `ClosePre`. -/
structure ClosePreDead (E : Env) (d : Layout) (a : Allocator) (s : AllocatorState) (owner : Ptr) :
    Prop where
  state : ReadsPtr s.memory d.stream 48 d.state.ptr
  back : ReadsPtr s.memory d.state 0 owner
  dead : owner.dead s.memory = true
  sameAddress : owner.addr? E s.memory = d.arg.addr? E s.memory
  arr1 : ReadsPtr s.memory d.state 24 (workspacePtr d.arr1)
  arr2 : ReadsPtr (d.afterArr1 a s).memory d.state 32 (workspacePtr d.arr2)
  ftab : ReadsPtr (d.afterArr2 a s).memory d.state 40 (workspacePtr d.ftab)
  finalState : ReadsPtr (d.afterFtab a s).memory d.stream 48 d.state.ptr
  clear : ∃ obj, (d.afterFrees a s).memory[d.stream.block]? = some obj ∧
    Slot obj (d.stream.offset + 48) ∧ obj.writable = true

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd

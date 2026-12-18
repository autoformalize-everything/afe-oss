module

public import ProofLib.ABI.V2

public section

namespace Bzip2ProofLib.Fn.BZ2_bzCompressEnd

open Arm64.Process AtomSep AtomSep.ABI.V2

/-- The pointer fields read by the AArch64 implementation of `bzlib.c:468-484`. -/
structure CloseFields where
  state : BitVec 64
  owner : BitVec 64
  arr1 : BitVec 64
  arr2 : BitVec 64
  ftab : BitVec 64
  freeFn : BitVec 64
  opaqueArg : BitVec 64

@[expose] def streamState (stream state : BitVec 64) : SepProp :=
  ptsToU64 (stream + 0x30#64) .full state

/-- Ownership of the three buffer pointers stored in EState. -/
@[expose] def stateBuffers (f : CloseFields) : SepProp :=
  ptsToU64 (f.state + 0x18#64) .full f.arr1 ∗
  ptsToU64 (f.state + 0x20#64) .full f.arr2 ∗
  ptsToU64 (f.state + 0x28#64) .full f.ftab

/-- The callback consumes the state fields together with the remaining allocation resource. -/
@[expose] def stateAllocation (f : CloseFields) (rest : SepProp) : SepProp :=
  ptsToU64 f.state .full f.owner ∗ stateBuffers f ∗ rest

/-- An allocator-specific free contract. The callback consumes ownership of the indicated
allocation and changes the allocator resource from `before` to `after`. -/
@[expose] def freeSpec (stack : Nat) (before after : SepProp)
    (opaqueArg address : BitVec 64) (allocation : SepProp) : CallSpec :=
  .fn2_void (stackNeed := stack)
    (pre := fun arg0 arg1 => ⌜arg0 = opaqueArg ∧ arg1 = address⌝ ∗ before ∗ allocation)
    (post := fun _ _ => after)

/-- Resources for the fields read and the four callbacks on the valid-stream path. -/
@[expose] def closePre (onExit : ProcessOutcome → Prop) (stack : Nat) (f : CloseFields)
    (initial afterArr1 afterArr2 afterFtab afterState : SepProp)
    (arr1Own arr2Own ftabOwn stateRest : SepProp) (stream : BitVec 64)
    (calleeSpec : (ProcessOutcome → Prop) → BitVec 64 → CallSpec → SepProp := FnSpecAt) :
    SepProp :=
  if stream = 0 then emp
  else streamState stream f.state ∗
    if f.state = 0 then emp
    else ptsToU64 f.state .full f.owner ∗
    if f.owner ≠ stream then emp
    else
      ⌜f.arr1 ≠ 0 ∧ f.arr2 ≠ 0 ∧ f.ftab ≠ 0⌝ ∗
      ptsToU64 (stream + 0x40#64) .full f.freeFn ∗
      ptsToU64 (stream + 0x48#64) .full f.opaqueArg ∗
      stateBuffers f ∗ stateRest ∗
      initial ∗ arr1Own ∗ arr2Own ∗ ftabOwn ∗
      calleeSpec onExit f.freeFn (freeSpec stack initial afterArr1 f.opaqueArg f.arr1 arr1Own) ∗
      calleeSpec onExit f.freeFn (freeSpec stack afterArr1 afterArr2 f.opaqueArg f.arr2 arr2Own) ∗
      calleeSpec onExit f.freeFn (freeSpec stack afterArr2 afterFtab f.opaqueArg f.ftab ftabOwn) ∗
      calleeSpec onExit f.freeFn
        (freeSpec stack afterFtab afterState f.opaqueArg f.state (stateAllocation f stateRest))

@[expose] def closePost (f : CloseFields) (afterState : SepProp) (stream ret : BitVec 64) : SepProp :=
  if stream = 0 then ⌜ret = 0xfffffffe#64⌝
  else if f.state = 0 then ⌜ret = 0xfffffffe#64⌝ ∗ streamState stream f.state
  else if f.owner ≠ stream then
    ⌜ret = 0xfffffffe#64⌝ ∗ streamState stream f.state ∗ ptsToU64 f.state .full f.owner
  else
    ⌜ret = 0#64⌝ ∗ streamState stream 0 ∗
    ptsToU64 (stream + 0x40#64) .full f.freeFn ∗ ptsToU64 (stream + 0x48#64) .full f.opaqueArg ∗
    afterState

/-- The valid-stream case starts with the four allocations made by Init (bzlib.c:168-186).
The parameter-error cases require ownership of the fields read before returning. -/
@[expose] def bzCompressEndMachineSpec (onExit : ProcessOutcome → Prop) (stack : Nat)
    (f : CloseFields) (initial afterArr1 afterArr2 afterFtab afterState : SepProp)
    (arr1Own arr2Own ftabOwn stateRest : SepProp)
    (calleeSpec : (ProcessOutcome → Prop) → BitVec 64 → CallSpec → SepProp := FnSpecAt) :
    CallSpec :=
  .fn1 (stackNeed := 32 + stack)
    (pre := fun stream => closePre onExit stack f initial afterArr1 afterArr2 afterFtab afterState
      arr1Own arr2Own ftabOwn stateRest stream calleeSpec)
    (post := closePost f afterState)

end Bzip2ProofLib.Fn.BZ2_bzCompressEnd

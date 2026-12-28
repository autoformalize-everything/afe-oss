import Bzip2.Bridge.Callback
import Bzip2.Oracle.Stream.Compress

/-!
# The contract for compressor teardown

The error paths of `BZ2_bzCompressEnd` (`bzlib.c:471-474`) require only the pointer fields read
along each path. On success, the C passes the addresses from Init to the stored callback
(`bzlib.c:168-179`, `bzlib.c:203`, `bzlib.c:476-479`, `bzlib_private.h:103`).

Ownership records allocation addresses, including their byte offsets, so an arena can own
several allocations in one object. The allocator supplies a representation predicate for
that ownership and a memory effect for each free. This accommodates both the default free
(`bzlib.c:108-112`) and a callback that updates allocator metadata.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Oracle.Stream.Compress (State close)

/-- An aligned, in-bounds eight-byte slot in a live object. -/
structure Slot (obj : Obj) (offset : Nat) : Prop where
  live : obj.live = true
  aligned : offset % 8 = 0
  fits : offset + 8 ≤ obj.bytes.size

/-- A readable pointer slot at a byte offset in a live object. -/
structure PtrSlot (obj : Obj) (offset : Nat) (p : Ptr) : Prop extends Slot obj offset where
  value : decodePtr (readBytes obj.bytes offset 8) = some p

/-- Precisely the fields needed to return `BZ_PARAM_ERROR`. Comparing the owner the state holds
with the stream is a use of that pointer, so it may be used (`Usable`: null, a function, or a
pointer into a live object; C11 6.2.4p2). -/
inductive BadParameter (m : Mem) : Ptr → Prop where
  | nullStream : BadParameter m .null
  | nullState {b off : Nat} {obj : Obj} (atStream : m[b]? = some obj)
      (state : PtrSlot obj (off + 48) .null) : BadParameter m (.mem b off)
  | wrongOwner {b off s stateOff : Nat} {obj stateObj : Obj} {owner : Ptr}
      (atStream : m[b]? = some obj) (state : PtrSlot obj (off + 48) (.mem s stateOff))
      (atState : m[s]? = some stateObj) (back : PtrSlot stateObj stateOff owner)
      (usable : Usable m owner) (different : owner ≠ .mem b off) :
      BadParameter m (.mem b off)

/-- A data address, possibly within a larger object. -/
structure Address where
  block : Nat
  offset : Nat
  deriving DecidableEq

/-- The pointer at this address. -/
def Address.ptr (a : Address) : Ptr := .mem a.block a.offset

/-- A pointer field read from this memory. -/
def ReadsPtr (m : Mem) (base : Address) (field : Nat) (p : Ptr) : Prop :=
  ∃ obj, m[base.block]? = some obj ∧ PtrSlot obj (base.offset + field) p

/-- The stream, state and workspaces used by the success path. -/
structure Layout where
  stream : Address
  state : Address
  arr1 : Option Address
  arr2 : Option Address
  ftab : Option Address

/-- The stream argument, possibly at an interior offset (`bzlib.c:1084`). -/
def Layout.arg (d : Layout) : Ptr := d.stream.ptr

/-- The allocation address or null for a workspace pointer. -/
def workspacePtr (p : Option Address) : Ptr := p.elim .null Address.ptr

/-- The memory and logical ownership of the allocator's outstanding allocations. -/
structure AllocatorState where
  memory : Mem
  owned : List Address
  failIn : Option Nat

/-- The Oracle sees the number of outstanding allocations and the pending failure. -/
def AllocatorState.view (s : AllocatorState) : Alloc :=
  { live := s.owned.length, failIn := s.failIn }

/-- The callback's memory effect and the allocator's representation of logical ownership. -/
structure Allocator where
  free : Address → Mem → Mem
  Represents : AllocatorState → Prop

/-- Release an owned address, or skip the callback for a null workspace. -/
def Allocator.release (a : Allocator) (s : AllocatorState)
    (target : Option Address) : AllocatorState :=
  target.elim s fun p => { s with memory := a.free p s.memory, owned := s.owned.erase p }

/-- Allocator state after the guarded `arr1` free. -/
def Layout.afterArr1 (d : Layout) (a : Allocator) (s : AllocatorState) : AllocatorState :=
  a.release s d.arr1

/-- Allocator state after the guarded `arr2` free. -/
def Layout.afterArr2 (d : Layout) (a : Allocator) (s : AllocatorState) : AllocatorState :=
  a.release (d.afterArr1 a s) d.arr2

/-- Allocator state after the guarded `ftab` free. -/
def Layout.afterFtab (d : Layout) (a : Allocator) (s : AllocatorState) : AllocatorState :=
  a.release (d.afterArr2 a s) d.ftab

/-- Allocator state after freeing the compressor state. -/
def Layout.afterFrees (d : Layout) (a : Allocator) (s : AllocatorState) : AllocatorState :=
  a.release (d.afterFtab a s) (some d.state)

/-- The stream memory after its state pointer is cleared. -/
def Layout.clearState (d : Layout) (m : Mem) : Mem :=
  m.modify d.stream.block fun obj =>
    { obj with bytes := writeBytes obj.bytes (d.stream.offset + 48) (encodePtr .null) }

/-- The exact success state from the callback effects followed by the null store. -/
def Layout.closedState (d : Layout) (a : Allocator) (s : AllocatorState) : AllocatorState :=
  let freed := d.afterFrees a s
  { freed with memory := d.clearState freed.memory }

/-- The reads and final write must be valid in the memory where each access occurs. -/
structure ClosePre (d : Layout) (a : Allocator) (s : AllocatorState) : Prop where
  state : ReadsPtr s.memory d.stream 48 d.state.ptr
  back : ReadsPtr s.memory d.state 0 d.arg
  arr1 : ReadsPtr s.memory d.state 24 (workspacePtr d.arr1)
  arr2 : ReadsPtr (d.afterArr1 a s).memory d.state 32 (workspacePtr d.arr2)
  ftab : ReadsPtr (d.afterArr2 a s).memory d.state 40 (workspacePtr d.ftab)
  finalState : ReadsPtr (d.afterFtab a s).memory d.stream 48 d.state.ptr
  clear : ∃ obj, (d.afterFrees a s).memory[d.stream.block]? = some obj ∧
    Slot obj (d.stream.offset + 48) ∧ obj.writable = true

/-- The callback selected at one reached memory releases this owned target. -/
structure FreeSpec (E : Env) (d : Layout) (a : Allocator) (s : AllocatorState)
    (target : Address) : Prop where
  owned : target ∈ s.owned
  preserves : a.Represents s → a.Represents (a.release s (some target))
  callback : a.Represents s → ∃ name context,
    Callback.Free name ∧
    ReadsPtr s.memory d.stream 64 (.fn name) ∧ ReadsPtr s.memory d.stream 72 context ∧
    (callExt E name [.ptr context, .ptr target.ptr]).run s.memory =
      .ok (.void, (a.release s (some target)).memory)

/-- The allocator contract for the calls and final store in this teardown. -/
structure TeardownSpec (E : Env) (d : Layout) (a : Allocator) (s : AllocatorState) : Prop where
  initial : a.Represents s
  distinct : s.owned.Nodup
  arr1 : ∀ p, d.arr1 = some p → FreeSpec E d a s p
  arr2 : ∀ p, d.arr2 = some p → FreeSpec E d a (d.afterArr1 a s) p
  ftab : ∀ p, d.ftab = some p → FreeSpec E d a (d.afterArr2 a s) p
  state : FreeSpec E d a (d.afterFtab a s) d.state
  clear : a.Represents (d.afterFrees a s) → a.Represents (d.closedState a s)

/-- All three workspace allocations are present, as after successful Init (`bzlib.c:168-187`). -/
def HasWorkspaces (d : Layout) : Prop :=
  d.arr1.isSome = true ∧ d.arr2.isSome = true ∧ d.ftab.isSome = true

/-- What a caller may assume, for both parameter errors and successful teardown, from a memory
with room for the function's stack objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ m arg, StackRoom E m 0 → BadParameter m arg →
    (call [.ptr arg]).run m = .ok (.int 32 (BitVec.ofInt 32 (-2)), m)) ∧
  (∀ d a s, StackRoom E s.memory 0 → ClosePre d a s → TeardownSpec E d a s →
    (call [.ptr d.arg]).run s.memory = .ok (.int 32 0, (d.closedState a s).memory) ∧
    a.Represents (d.closedState a s) ∧
    (HasWorkspaces d → ∀ state : State, (d.closedState a s).view = close state s.view))

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd

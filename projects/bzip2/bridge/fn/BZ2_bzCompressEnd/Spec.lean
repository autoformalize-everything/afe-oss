import Bzip2.Bridge.Semantics
import Bzip2.Oracle.Stream.Compress

/-!
# The contract for compressor teardown

The error paths of `BZ2_bzCompressEnd` (`bzlib.c:471-474`) need only the pointer fields read
along each path. The success path (`bzlib.c:476-483`) uses the stream and state fields below.
In the x86-64 lift, a stream can sit at an aligned offset within another object, as in the
call from `BZ2_bzWriteClose64` (`bzlib.c:1084`). The callback contract abstracts a deallocator
with the effect of the default one (`bzlib.c:108-112`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Oracle.Stream.Compress (State close)

/-- A readable pointer slot at a byte offset in a live object. -/
structure PtrSlot (obj : Obj) (offset : Nat) (p : Ptr) : Prop where
  live : obj.live = true
  aligned : offset % 8 = 0
  fits : offset + 8 ≤ obj.bytes.size
  value : decodePtr (readBytes obj.bytes offset 8) = some p

/-- Precisely the fields needed to return `BZ_PARAM_ERROR`. -/
inductive BadParameter (m : Mem) : Ptr → Prop where
  | nullStream : BadParameter m .null
  | nullState {b off : Nat} {obj : Obj} (atStream : m[b]? = some obj)
      (state : PtrSlot obj (off + 48) .null) : BadParameter m (.mem b off)
  | wrongOwner {b off s stateOff : Nat} {obj stateObj : Obj} {owner : Ptr}
      (atStream : m[b]? = some obj) (state : PtrSlot obj (off + 48) (.mem s stateOff))
      (atState : m[s]? = some stateObj) (back : PtrSlot stateObj stateOff owner)
      (different : owner ≠ .mem b off) : BadParameter m (.mem b off)

/-- The fields read when closing a compressor. An absent workspace is a null pointer. -/
structure Layout where
  stream : Nat
  offset : Nat
  state : Nat
  bzfree : String
  context : Ptr
  arr1 : Option Nat
  arr2 : Option Nat
  ftab : Option Nat

/-- The stream argument, possibly at an interior offset. -/
def Layout.arg (d : Layout) : Ptr := .mem d.stream d.offset

/-- The allocation base or null for a workspace pointer. -/
def workspacePtr (b : Option Nat) : Ptr := b.elim .null fun i => .mem i 0

/-- The free targets in source order, including the optional workspaces. -/
def Layout.targets (d : Layout) : List (Option Nat) := [d.arr1, d.arr2, d.ftab, some d.state]

/-- A target that the modeled deallocator can free. -/
def LiveHeap (m : Mem) (b : Nat) : Prop :=
  ∃ obj, m[b]? = some obj ∧ obj.kind = .heap ∧ obj.live = true

/-- All present targets are distinct live heap objects, separate from the stream object. -/
def CanRelease (m : Mem) (stream : Nat) (targets : List (Option Nat)) : Prop :=
  let blocks := targets.filterMap id
  blocks.Nodup ∧ stream ∉ blocks ∧ ∀ b ∈ blocks, LiveHeap m b

/-- The initialized pointer fields and allocation ownership needed on the success path. -/
structure ClosePre (m : Mem) (d : Layout) : Prop where
  streamFields : ∃ obj, m[d.stream]? = some obj ∧ obj.writable = true ∧
    PtrSlot obj (d.offset + 48) (.mem d.state 0) ∧
    PtrSlot obj (d.offset + 64) (.fn d.bzfree) ∧ PtrSlot obj (d.offset + 72) d.context
  stateFields : ∃ obj, m[d.state]? = some obj ∧ PtrSlot obj 0 d.arg ∧
    PtrSlot obj 24 (workspacePtr d.arr1) ∧ PtrSlot obj 32 (workspacePtr d.arr2) ∧
    PtrSlot obj 40 (workspacePtr d.ftab)
  owned : CanRelease m d.stream d.targets

/-- Freeing a present target marks its object dead. Null workspace pointers are skipped. -/
def release (m : Mem) (target : Option Nat) : Mem :=
  target.elim m fun b => m.modify b fun obj => { obj with live := false }

/-- The callback, at this opaque argument, returns void and frees one live heap allocation. -/
def FreeSpec (call : List Val → M Val) (context : Ptr) : Prop :=
  ∀ m b, LiveHeap m b →
    (call [.ptr context, .ptr (.mem b 0)]).run m = .ok (.void, release m (some b))

/-- The stream memory after its state pointer is cleared. -/
def Layout.clearState (d : Layout) (m : Mem) : Mem :=
  m.modify d.stream fun obj =>
    { obj with bytes := writeBytes obj.bytes (d.offset + 48) (encodePtr .null) }

/-- The exact success memory from `bzlib.c:476-481`. -/
def Layout.closedMemory (d : Layout) (m : Mem) : Mem :=
  d.clearState (d.targets.foldl release m)

/-- The Oracle allocator view counts live heap objects. The pending allocation failure is a
parameter of the allocator, which freeing leaves intact. -/
def allocView (m : Mem) (failIn : Option Nat) : Alloc :=
  { live := m.countP fun obj => decide (obj.kind = .heap) && obj.live, failIn := failIn }

/-- The stream has all three workspaces, as after successful Init (`bzlib.c:168-187`). -/
def HasWorkspaces (d : Layout) : Prop :=
  d.arr1.isSome = true ∧ d.arr2.isSome = true ∧ d.ftab.isSome = true

/-- What a caller may assume, for both parameter errors and successful teardown. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ m arg, BadParameter m arg →
    (call [.ptr arg]).run m = .ok (.int 32 (BitVec.ofInt 32 (-2)), m)) ∧
  (∀ m d, ClosePre m d → FreeSpec (E.call d.bzfree) d.context →
    ∃ m', (call [.ptr d.arg]).run m = .ok (.int 32 0, m') ∧ m' = d.closedMemory m ∧
      (HasWorkspaces d → ∀ (s : State) failIn,
        allocView m' failIn = close s (allocView m failIn)))

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd

import fn.BZ2_bzDecompressInit.Memory
import fn.default_bzalloc.Spec
import Bzip2.Bridge.Callback
import Bzip2.Oracle.Stream.Decompress

/-!
# Decompressor initializer contract

The stream's three input pointer slots hold the two callbacks and the allocator context
(`bzlib.h:71-73`). The callback outcome specifies its memory effect and its one logical
allocation. On success, the initialized bytes represent the initial Oracle state
(`bzlib.c:510-525`). The abstraction leaves the remaining bytes as supplied by the allocator.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Decompress (State init)

/-- Signed verbosity outside the API's accepted range. -/
def badVerbosity (v : BitVec 32) : Bool :=
  v.slt (0 : BitVec 32) || (4 : BitVec 32).slt v

/-- The C integer representation of either value of the small-mode flag. -/
def modeBits (w : Nat) (small : Bool) : BitVec w := if small then 1 else 0

/-- The arguments that return the parameter error before accessing any stream fields. -/
def BadParameter (m : Mem) (arg : Ptr) (v small : BitVec 32) : Prop :=
  arg = .null ∨ Usable m arg ∧ (small ≠ 0 ∧ small ≠ 1 ∨ badVerbosity v = true)

/-- The nullable callback slots and the context for the allocator call. -/
structure Callbacks where
  alloc : Option String
  free : Option String
  context : Ptr

/-- Null or the function pointer stored in a callback slot. -/
def callbackPtr (name : Option String) : Ptr := name.elim .null Ptr.fn

/-- The allocator selected by the initializer. -/
def Callbacks.allocName (c : Callbacks) : String := c.alloc.getD "default_bzalloc"

/-- The stream after filling in its allocator slot, when it was null. -/
def Callbacks.withAlloc (c : Callbacks) (m : Mem) (s : Address) : Mem :=
  if c.alloc.isNone then write m s 56 (encodePtr (.fn "default_bzalloc")) else m

/-- The stream after filling in its missing callbacks (`bzlib.c:505-506`). -/
def Callbacks.installed (c : Callbacks) (m : Mem) (s : Address) : Mem :=
  let m := c.withAlloc m s
  if c.free.isNone then write m s 64 (encodePtr (.fn "default_bzfree")) else m

/-- The memory and exact pointer contents needed on the path through the initializer. -/
structure StreamPre (m : Mem) (s : Address) (c : Callbacks) : Prop where
  region : Region m s 80
  alloc : readPtr m s 56 = some (callbackPtr c.alloc)
  free : readPtr m s 64 = some (callbackPtr c.free)
  context : readPtr m s 72 = some c.context
  contextUsable : Usable m c.context

/-- The allocator's concrete memory, nullable return, and logical allocator state afterwards. -/
structure Allocation where
  memory : Mem
  target : Option Address
  after : Alloc

/-- The allocator's return value as a Bridge pointer. -/
def Allocation.ptr (r : Allocation) : Ptr := r.target.elim .null Address.ptr

/-- A successful allocation is a new region, which may be elsewhere in the same arena object. -/
def Allocation.Room (r : Allocation) (s : Address) : Prop :=
  ∀ d, r.target = some d → Region r.memory s 80 ∧ Region r.memory d 64144 ∧
    (s.block ≠ d.block ∨ s.offset + 80 ≤ d.offset ∨ d.offset + 64144 ≤ s.offset)

/-- One allocation attempt follows the Oracle's outcome and advances its allocator state. -/
def Allocation.Matches (r : Allocation) (a : Alloc) : Prop :=
  match a.take with
  | none => r.target = none ∧ r.after = a.afterFailure
  | some a' => r.target.isSome = true ∧ r.after = a'

/-- The values passed to `BZALLOC(sizeof(DState))` (`bzlib.c:508`, `bzlib_private.h:102`). -/
def allocArgs (context : Ptr) : List Val :=
  [.ptr context, .int 32 (Bits.ofBitVec (64144 : BitVec 32)),
    .int 32 (Bits.ofBitVec (1 : BitVec 32))]

/-- The external effects of the chosen allocator. For the library allocator, the environment
specifies malloc's effect and the proof uses the library allocator's proved contract. -/
def Allocation.Call (E : Env) (c : Callbacks) (s : Address) (m : Mem) (r : Allocation) : Prop :=
  Callback.Alloc c.allocName ∧
  if c.allocName = "default_bzalloc" then
    Fn.default_bzalloc.Malloc E 64144 1 (c.installed m s) r.ptr r.memory
  else
    (E.call c.allocName (allocArgs c.context)).run (c.installed m s) =
      .ok (.ptr r.ptr, r.memory)

/-- The only parser label installed by initialization (`bzlib.c:512`, `bzlib_private.h:294`). -/
def initialLabel (st : State) : BitVec 32 :=
  match st.stage, st.parser.pc with
  | .parsing, .magic1 => 10
  | _, _ => 0

/-- Memory encoding of the fields initialized on success. The Oracle supplies the parser's
initial label, bit reader, mode, absent workspaces, and combined CRC. Verbosity and the stream's
pointer fields, counters and block number belong to the C interface. -/
def initialized (m : Mem) (s d : Address) (v : BitVec 32) (st : State) : Mem :=
  let m := write m d 0 (encodePtr s.ptr)
  let m := write m s 48 (encodePtr d.ptr)
  let m := write m d 8 (encode 32 (initialLabel st))
  let m := write m d 36 (encode 32 (BitVec.ofNat 32 st.parser.bsLive))
  let m := write m d 32 (encode 32 st.parser.bsBuff.toBitVec)
  let m := write m d 3188 (encode 32 st.combinedCrc.toBitVec)
  let m := write m s 12 (encode 32 0)
  let m := write m s 16 (encode 32 0)
  let m := write m s 36 (encode 32 0)
  let m := write m s 40 (encode 32 0)
  let m := write m d 44 (encode 8 (modeBits 8 st.parser.small))
  let m := if st.parser.hasLl4 then m else write m d 3168 (encodePtr .null)
  let m := if st.parser.hasLl16 then m else write m d 3160 (encodePtr .null)
  let m := if st.parser.hasTt then m else write m d 3152 (encodePtr .null)
  let m := write m d 48 (encode 32 0)
  write m d 52 (encode 32 v)

/-- The initialized state paired with an already successful allocation. -/
def initialState (small : Bool) : State :=
  { stage := .parsing, parser := Bzip2.Oracle.Stream.Decompress.Machine.State.init small,
    out := .empty, combinedCrc := 0 }

/-- Translate the Oracle's result into the public result and exact memory. In the success case
the separate allocation contract supplies the address for the Oracle's state. -/
def resultMemory (r : Allocation) (s : Address) (v : BitVec 32) (st : Option State) : Mem :=
  match r.target, st with
  | some d, some st => initialized r.memory s d v st
  | _, _ => r.memory

/-- The initialized and rejected calls an environment can rely on, expressed over `entry`'s
argument and result values. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ m arg v small, StackRoom E m 0 → BadParameter m arg v small →
    (call [.ptr arg, .int 32 (Bits.ofBitVec v), .int 32 (Bits.ofBitVec small)]).run m =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 Status.paramError.code)), m)) ∧
  (∀ m s v small c r a, StackRoom E m 0 → badVerbosity v = false → StreamPre m s c →
    r.Call E c s m → r.Room s → r.Matches a →
    let (status, state, after) := init small a
    (call [.ptr s.ptr, .int 32 (Bits.ofBitVec v),
      .int 32 (Bits.ofBitVec (modeBits 32 small))]).run m =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 status.code)), resultMemory r s v state) ∧
    r.after = after)

end Bzip2.Bridge.Fn.BZ2_bzDecompressInit

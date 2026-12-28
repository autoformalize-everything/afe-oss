import fn.BZ2_bzCompressInit.Memory
import fn.BZ2_bzDecompressInit.Spec
import Bzip2.Oracle.Stream.Compress

/-!
# Compressor initializer contract

The stream's callback slots and the exact outcome of one allocator call are treated as in
`BZ2_bzDecompressInit.Spec` (`Callbacks`, `StreamPre`, the default allocator through its own
contract). Here there are four calls, and the library reads the stream and the state again after
each one, so the contract also says what each call leaves in place.

* `Attempt`: one `BZALLOC` (`bzlib.c:168`, `bzlib.c:177-179`), from the memory the library has
  made at that point. Any of the four may fail, in any combination.
* `Outcome.Calls`: the four attempts in the C's order.
* `Outcome.Frees`: the frees after a failed workspace allocation (`bzlib.c:181-187`), in the C's
  order, each through `strm->bzfree` with `strm->opaque` (`bzlib_private.h:103`).
* `Ledger`: the addresses the allocator has handed out and not got back, and its pending failure.
  Its `view` is the Oracle's `Alloc`, as for `BZ2_bzCompressEnd`'s `AllocatorState`.
* `Outcome.Follows`: the attempts fail where the Oracle's allocator would. The equality with the
  Oracle's `init` needs it. The result, the memory and the frees do not.
* `Opened`: after success, `BZ2_compressBlock.Rep` for the Oracle's first state, its invariant,
  and the pointers and ownership that `BZ2_bzCompressEnd` starts from.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre)
open BZ2_compressBlock (Layout Rep Inv Apart EndFields modeCode charCode)

/-- `blockSize100k` outside 1..9 or `workFactor` outside 0..250, as `int`s (`bzlib.c:160-161`). -/
def badParams (level wf : BitVec 32) : Bool :=
  level.slt (1 : BitVec 32) || (9 : BitVec 32).slt level ||
    wf.slt (0 : BitVec 32) || (250 : BitVec 32).slt wf

/-- The arguments that return `BZ_PARAM_ERROR` before any access to the stream. -/
def BadParameter (m : Mem) (arg : Ptr) (level wf : BitVec 32) : Prop :=
  arg = .null ∨ Usable m arg ∧ badParams level wf = true

/-- The free callback after Init has filled in a missing one (`bzlib.c:166`). -/
def freeName (c : Callbacks) : String := c.free.getD "default_bzfree"

/-- The callbacks once both slots are filled (`bzlib.c:165-166`). -/
def full (c : Callbacks) : Callbacks := ⟨some c.allocName, some (freeName c), c.context⟩

/-- An address in the form the teardown contract uses. -/
def owner (a : Address) : BZ2_bzCompressEnd.Address := ⟨a.block, a.offset⟩

/-! ## The allocator's calls -/

/-- What one allocator call returns: the memory it leaves and the address, or `none` for null. -/
structure Allocation where
  memory : Mem
  target : Option Address

/-- The returned pointer. -/
def Allocation.ptr (r : Allocation) : Ptr := r.target.elim .null Address.ptr

/-- The memory after the library stores the returned pointer in field `i` of the state. -/
def Allocation.linked (r : Allocation) (d : Address) (i : Nat) : Mem :=
  write r.memory d i (encodePtr r.ptr)

/-- The outstanding allocations and the pending failure. -/
structure Ledger where
  owned : List BZ2_bzCompressEnd.Address
  failIn : Option Nat

/-- What the Oracle sees of it. -/
def Ledger.view (l : Ledger) : Alloc := { live := l.owned.length, failIn := l.failIn }

/-- The ledger after an attempt that returned `t`. -/
def Ledger.next (l : Ledger) (t : Option Address) : Ledger where
  owned := t.elim l.owned fun p => owner p :: l.owned
  failIn := match l.failIn with
    | some (n + 1) => some n
    | _ => none

/-- The ledger after the guarded free of `t`. -/
def Ledger.free (l : Ledger) (t : Option Address) : Ledger :=
  { l with owned := t.elim l.owned fun p => l.owned.erase (owner p) }

/-- The effect of `BZALLOC(items)` (`bzlib_private.h:102`) in the memory `m`. For the library's
allocator it is `malloc`'s, and the proof goes through `default_bzalloc`'s contract. -/
def Allocates (E : Env) (c : Callbacks) (items : BitVec 32) (m : Mem) (r : Allocation) : Prop :=
  Callback.Alloc c.allocName ∧
  if c.allocName = "default_bzalloc" then Fn.default_bzalloc.Malloc E items 1 m r.ptr r.memory
  else
    (E.call c.allocName [.ptr c.context, .int 32 (Bits.ofBitVec items),
      .int 32 (Bits.ofBitVec (1 : BitVec 32))]).run m = .ok (.ptr r.ptr, r.memory)

/-- One attempt: the call's effect, no stack object of the callback outliving it, and an address
that is not already handed out. It may fail or not. -/
structure Attempt (E : Env) (c : Callbacks) (items : BitVec 32) (l : Ledger) (m : Mem)
    (r : Allocation) : Prop where
  call : Allocates E c items m r
  same : Mem.Same m r.memory
  fresh : ∀ p, r.target = some p → owner p ∉ l.owned

/-- The state's back pointer and workspace slots hold what the library stored. -/
structure Slots (m : Mem) (s d : Address) (a1 a2 a3 : Ptr) : Prop where
  region : Region m d 55768
  back : readPtr m d 0 = some s.ptr
  arr1 : readPtr m d 24 = some a1
  arr2 : readPtr m d 32 = some a2
  ftab : readPtr m d 40 = some a3

/-- A live, writable workspace of `n` bytes, aligned for the words it holds. -/
def Space (m : Mem) (p : Address) (n : Nat) : Prop :=
  ∃ o, m[p.block]? = some o ∧ BZ2_compressBlock.Region (owner p) 4 n o

/-- The state after the four stores that follow its allocation (`bzlib.c:170-174`). -/
def prepared (m : Mem) (s d : Address) : Mem :=
  let m := write m d 0 (encodePtr s.ptr)
  let m := write m d 24 (encodePtr .null)
  let m := write m d 32 (encodePtr .null)
  write m d 40 (encodePtr .null)

/-- `n * sizeof(UInt32)` for `n = 100000 * blockSize100k` (`bzlib.c:176-177`). -/
def arr1Items (level : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (4 * (100000 * level.toNat))

/-- `(n + BZ_N_OVERSHOOT) * sizeof(UInt32)` (`bzlib.c:178`). -/
def arr2Items (level : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (BZ2_compressBlock.capacity level.toNat)

/-- The outcomes of the four allocations, and the memory effect of a free. -/
structure Outcome where
  state : Allocation
  arr1 : Allocation
  arr2 : Allocation
  ftab : Allocation
  free : BZ2_bzCompressEnd.Address → Mem → Mem

/-- All three workspaces were allocated (`bzlib.c:181`). -/
def Outcome.complete (o : Outcome) : Bool :=
  o.arr1.target.isSome && o.arr2.target.isSome && o.ftab.target.isSome

/-- The three workspace attempts, given the state at `d`. The stream and the state keep, across
each call, the fields the library goes on to read. -/
structure Outcome.Workspaces (o : Outcome) (E : Env) (c : Callbacks) (level : BitVec 32)
    (s d : Address) (l : Ledger) : Prop where
  stream0 : StreamPre o.state.memory s (full c)
  region : Region o.state.memory d 55768
  separate : Separate s 80 d 55768
  arr1 : Attempt E c (arr1Items level) l (prepared o.state.memory s d) o.arr1
  stream1 : StreamPre o.arr1.memory s (full c)
  slots1 : Slots o.arr1.memory s d .null .null .null
  arr2 : Attempt E c (arr2Items level) (l.next o.arr1.target) (o.arr1.linked d 24) o.arr2
  stream2 : StreamPre o.arr2.memory s (full c)
  slots2 : Slots o.arr2.memory s d o.arr1.ptr .null .null
  ftab : Attempt E c 262148 ((l.next o.arr1.target).next o.arr2.target)
    (o.arr2.linked d 32) o.ftab
  stream3 : StreamPre o.ftab.memory s (full c)
  slots3 : Slots o.ftab.memory s d o.arr1.ptr o.arr2.ptr .null
  space1 : ∀ p, o.arr1.target = some p → Space o.ftab.memory p (4 * (100000 * level.toNat))
  space2 : ∀ p, o.arr2.target = some p →
    Space o.ftab.memory p (BZ2_compressBlock.capacity level.toNat)
  space3 : ∀ p, o.ftab.target = some p → Space o.ftab.memory p (4 * 65537)

/-- The four attempts, in the C's order. If the state is not allocated there are no others. -/
structure Outcome.Calls (o : Outcome) (E : Env) (c : Callbacks) (level : BitVec 32)
    (m : Mem) (s : Address) (l : Ledger) : Prop where
  state : Attempt E c 55768 l (c.installed m s) o.state
  workspaces : ∀ d, o.state.target = some d →
    o.Workspaces E c level s d (l.next o.state.target)

/-- The attempts fail where the Oracle's allocator has a failure pending. Its `Alloc` has at most
one pending, so this excludes a call in which two workspaces fail. Only the equality with `init`
assumes it. -/
structure Outcome.Follows (o : Outcome) (l : Ledger) : Prop where
  state : o.state.target.isSome = l.view.take.isSome
  arr1 : o.state.target.isSome = true →
    o.arr1.target.isSome = (l.next o.state.target).view.take.isSome
  arr2 : o.state.target.isSome = true →
    o.arr2.target.isSome = ((l.next o.state.target).next o.arr1.target).view.take.isSome
  ftab : o.state.target.isSome = true → o.ftab.target.isSome =
    (((l.next o.state.target).next o.arr1.target).next o.arr2.target).view.take.isSome

/-! ## The frees after a failed workspace allocation -/

/-- The memory after the guarded free of `t`. -/
def Outcome.release (o : Outcome) (t : Option Address) (m : Mem) : Mem :=
  t.elim m fun p => o.free (owner p) m

def Outcome.freed1 (o : Outcome) (d : Address) : Mem :=
  o.release o.arr1.target (o.ftab.linked d 40)

def Outcome.freed2 (o : Outcome) (d : Address) : Mem := o.release o.arr2.target (o.freed1 d)

def Outcome.freed3 (o : Outcome) (d : Address) : Mem := o.release o.ftab.target (o.freed2 d)

/-- The memory after the guarded frees of the workspaces and the state's (`bzlib.c:182-185`). -/
def Outcome.freed (o : Outcome) (d : Address) : Mem := o.release (some d) (o.freed3 d)

/-- The free callback, called with the opaque pointer and `p` in `m`, has the effect `free`.
`callExt` requires both arguments to be usable there. -/
def Outcome.Releases (o : Outcome) (E : Env) (c : Callbacks) (m : Mem) (p : Address) : Prop :=
  Callback.Free (freeName c) ∧
  (callExt E (freeName c) [.ptr c.context, .ptr p.ptr]).run m = .ok (.void, o.free (owner p) m)

/-- Each free that the C reaches, and what must survive it for the next one: the stream's
callback fields and the workspace pointers not yet read. -/
structure Outcome.Frees (o : Outcome) (E : Env) (c : Callbacks) (s d : Address) : Prop where
  arr1 : ∀ p, o.arr1.target = some p → o.Releases E c (o.ftab.linked d 40) p
  stream1 : StreamPre (o.freed1 d) s (full c)
  region1 : Region (o.freed1 d) d 55768
  slot2 : readPtr (o.freed1 d) d 32 = some o.arr2.ptr
  arr2 : ∀ p, o.arr2.target = some p → o.Releases E c (o.freed1 d) p
  stream2 : StreamPre (o.freed2 d) s (full c)
  region2 : Region (o.freed2 d) d 55768
  slot3 : readPtr (o.freed2 d) d 40 = some o.ftab.ptr
  ftab : ∀ p, o.ftab.target = some p → o.Releases E c (o.freed2 d) p
  stream3 : StreamPre (o.freed3 d) s (full c)
  state : o.Releases E c (o.freed3 d) d

/-! ## The result -/

/-- The state's integer fields (`bzlib.c:189-196`), with the values of the Oracle's state `st`.
`blockNo` is 0 until `prepare_new_block` starts the first block. -/
def stateFields (m : Mem) (d : Address) (v : BitVec 32) (st : State) : Mem :=
  let m := write m d 660 (encode 32 (0 : BitVec 32))
  let m := write m d 12 (encode 32 (BitVec.ofNat 32 (if st.outputting then 1 else 2)))
  let m := write m d 8 (encode 32 (BitVec.ofNat 32 (modeCode st.mode)))
  let m := write m d 652 (encode 32 st.combinedCRC.toBitVec)
  let m := write m d 664 (encode 32 (BitVec.ofNat 32 st.level))
  let m := write m d 112
    (encode 32 (BitVec.ofNat 32 (Bzip2.Oracle.Compress.Blocks.nblockMax st.level)))
  let m := write m d 656 (encode 32 v)
  write m d 88 (encode 32 (BitVec.ofNat 32 st.workFactor))

/-- The pointers into the workspaces: `block`, `mtfv`, `zbits` and `ptr` (`bzlib.c:198-201`). -/
def aliases (m : Mem) (d : Address) (a1 a2 : Ptr) : Mem :=
  let m := write m d 64 (encodePtr a2)
  let m := write m d 72 (encodePtr a1)
  let m := write m d 80 (encodePtr .null)
  write m d 56 (encodePtr a1)

/-- The stream's state pointer and its zeroed counters (`bzlib.c:203-207`). -/
def attached (m : Mem) (s d : Address) : Mem :=
  let m := write m s 48 (encodePtr d.ptr)
  let m := write m s 12 (encode 32 (0 : BitVec 32))
  let m := write m s 16 (encode 32 (0 : BitVec 32))
  let m := write m s 36 (encode 32 (0 : BitVec 32))
  write m s 40 (encode 32 (0 : BitVec 32))

/-- `init_RL`'s two fields (`bzlib.c:208`). -/
def runFields (m : Mem) (d : Address) (st : State) : Mem :=
  let m := write m d 92 (encode 32 (BitVec.ofNat 32 (charCode st.rl.ch)))
  write m d 96 (encode 32 (BitVec.ofNat 32 st.rl.len))

/-- The stores of a successful Init after the workspaces (`bzlib.c:189-209`), in the C's order.
The Oracle's state gives the fields it has. The verbosity, the pointers and the stream's counters
belong to the C interface. The last store is `prepare_new_block`'s, as its contract gives it. -/
def initialized (m : Mem) (s d : Address) (a1 a2 : Ptr) (v : BitVec 32) (st : State) : Mem :=
  (runFields (attached (aliases (stateFields m d v st) d a1 a2) s d) d st).modify d.block
    fun o => { o with bytes := prepare_new_block.est o.bytes d.offset st }

/-- The Oracle's state after a successful Init: `workFactor` 0 becomes 30 (`bzlib.c:164`), and
the other fields have their defaults. -/
def firstState (level wf : BitVec 32) : State where
  level := level.toNat
  workFactor := if wf.toNat == 0 then 30 else wf.toNat

/-- The status and state for these outcomes: `BZ_OK` if all four allocations were made. -/
def Outcome.answer (o : Outcome) (level wf : BitVec 32) : Status × Option State :=
  if o.state.target.isSome = true ∧ o.complete = true then (.ok, some (firstState level wf))
  else (.memError, none)

/-- The memory after the run, given the state it leaves. -/
def Outcome.memory (o : Outcome) (s : Address) (v : BitVec 32) (state : Option State) : Mem :=
  match o.state.target, state with
  | none, _ => o.state.memory
  | some d, some st => initialized (o.ftab.linked d 40) s d o.arr1.ptr o.arr2.ptr v st
  | some d, none => o.freed d

/-- The ledger after the run. -/
def Outcome.ledger (o : Outcome) (l : Ledger) : Ledger :=
  let l := l.next o.state.target
  if o.state.target.isSome then
    let l := ((l.next o.arr1.target).next o.arr2.target).next o.ftab.target
    if o.complete then l
    else (((l.free o.arr1.target).free o.arr2.target).free o.ftab.target).free o.state.target
  else l

/-- The compressor's layout after success, with the CRC table at `t`. -/
def layout (c : Callbacks) (v : BitVec 32) (s d p1 p2 p3 t : Address) : Layout where
  stream := owner s
  state := owner d
  arr1 := owner p1
  arr2 := owner p2
  ftab := owner p3
  table := owner t
  free := freeName c
  opaquePtr := c.context
  verbosity := v
  totalInLo := 0
  totalInHi := 0
  totalOutLo := 0
  totalOutHi := 0

/-- What the later calls start from: the representation of the Oracle's state and its invariant,
the pointers `BZ2_bzCompressEnd` reads, and its four allocations owned once each. -/
structure Opened (glob : String → Ptr) (L : Layout) (st : State) (m : Mem)
    (before after : Ledger) : Prop where
  rep : ∃ os ob, Rep glob L st m os ob
  inv : Inv st
  close : EndFields L m
  owned : after.owned = L.ftab :: L.arr2 :: L.arr1 :: L.state :: before.owned
  distinct : before.owned.Nodup → after.owned.Nodup

/-- The arguments of a call. -/
def callArgs (arg : Ptr) (level v wf : BitVec 32) : List Val :=
  [.ptr arg, .int 32 (Bits.ofBitVec level), .int 32 (Bits.ofBitVec v), .int 32 (Bits.ofBitVec wf)]

/-- The success clause: the four allocations exist, and when they are separate objects (which
`Rep` requires) and the CRC table is in place, the stream is open. -/
def Outcome.Opens (o : Outcome) (glob : String → Ptr) (c : Callbacks) (s : Address)
    (v : BitVec 32) (l : Ledger) (st : State) : Prop :=
  ∃ d p1 p2 p3, o.state.target = some d ∧ o.arr1.target = some p1 ∧ o.arr2.target = some p2 ∧
    o.ftab.target = some p3 ∧
    ∀ t, Apart (layout c v s d p1 p2 p3 t) →
      (∃ ot, add_pair_to_block.Table glob o.ftab.memory d.block t.block t.offset ot) →
      Opened glob (layout c v s d p1 p2 p3 t) st (o.memory s v (some st)) l (o.ledger l)

/-- What a caller may assume of `E.call "BZ2_bzCompressInit"`. The Oracle's `init` takes naturals:
an `int` is passed as its value modulo `2 ^ 32`, so a negative one is out of range there too. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ (m : Mem) (arg : Ptr) (level v wf : BitVec 32), StackRoom E m 0 → BadParameter m arg level wf →
    (call (callArgs arg level v wf)).run m =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 Status.paramError.code)), m) ∧
    (arg ≠ .null → ∀ a, init level.toNat wf.toNat a = (.paramError, none, a))) ∧
  (∀ (m : Mem) (s : Address) (level v wf : BitVec 32) (c : Callbacks) (o : Outcome) (l : Ledger),
    StackRoom E m 0 → badParams level wf = false → StreamPre m s c →
    o.Calls E c level m s l →
    (∀ d, o.state.target = some d → o.complete = false → o.Frees E c s d) →
    let (status, state) := o.answer level wf
    (call (callArgs s.ptr level v wf)).run m =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 status.code)), o.memory s v state) ∧
    (state = none → (o.ledger l).owned = l.owned) ∧
    (∀ st, state = some st → o.Opens E.glob c s v l st) ∧
    (o.Follows l → init level.toNat wf.toNat l.view = (status, state, (o.ledger l).view)))

end Bzip2.Bridge.Fn.BZ2_bzCompressInit

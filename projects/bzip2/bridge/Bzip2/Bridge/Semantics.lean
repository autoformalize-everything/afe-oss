import Bzip2.Bridge.Quirks

/-!
# The C bridge: a semantics for lifted LLVM IR

`tools/lift_llvm.py` translates each function of the cleaned LLVM IR Clang emits for bzip2's
library (`clang -O0 -Xclang -disable-O0-optnone`, then
`opt -passes=mem2reg,instnamer,simplifycfg`) into Lean against the definitions here: one
inductive `Label` of the function's basic blocks (each constructor carries the block's phi
values and the values live into it), one non-recursive definition per block returning the next
`Step`, and `Step.run`, which runs blocks until one returns, spending one unit of fuel per block.

The model checks defined bits and pointer validity. A violation stops the run with
`Stop.ub` and a message naming the rule. Bounds are those of the enclosing allocation,
so the model does not catch every violation of C array bounds inside a struct.

## Values

* An integer (`iN`, `i1` included) is a `Bits N`: its value, a mask saying which of its bits are
  *defined*, and a `Tag` for the origin of a `ptrtoint` result.
  `BitVec N` coerces to the fully defined `Bits N`.
* A pointer is a `Ptr`: null, a function, an object and a byte offset, a pointer without
  provenance (`inttoptr`) or an invalid one (changed in place).
* Floating values use `Bits 32` and `Bits 64` for their representations and masks.
  Values that cross a call are `Val`s.

## Memory

A byte-addressed block model, after CompCert's:
* the memory is an array of `Obj`s (allocated objects): globals, stack slots (`alloca`) and heap
  blocks (`malloc`); each is an array of `Byte`s, with a kind, a liveness flag and a write flag;
* a byte carries its value and which of its eight bits are defined (`Byte.val`: all of them,
  `Byte.undef`: none, `Byte.part`: some). `Byte.address` carries a fully defined byte of an
  address integer. `Byte.frag` is the opaque `i`-th byte of a stored pointer;
* a new object's bytes (`alloca`, `Libc.malloc`) have no defined bit; a load gives a value with
  the mask of the bytes it read, a store keeps the mask: copying undefined bits is not UB;
* integers are stored little-endian (x86-64), pointers as their eight fragments.

Every access checks that its object is live, that the bytes lie inside it, and that the offset is
a multiple of the access's `align` (objects are aligned to 16). Integer loads reject pointer
fragments. Pointer loads of malformed bytes give a copyable invalid value.

## Undefined bits

`and` is defined where both bits are, or either is a defined 0; `or` where both are, or either is
a defined 1; `xor`, `not`, `trunc`, `zext`, `sext`, `bitcast` and a shift by a defined amount carry
the mask bit by bit (`zext` and logical shifts bring in defined zeros, `sext` and `ashr`
copy the sign bit's mask). A phi or `select` copies the chosen value with its mask. Arithmetic and comparisons
give a wholly undefined result on any undefined input bit. An overflow forced by the defined
bits still stops the run.

An undefined bit that reaches any of these is UB: a branch, `switch` or `select` condition; a
`getelementptr` index; a divisor; a shift amount; a pointer that is called (a pointer made of
undefined bytes is an invalid pointer, below); an argument of an external function (`callExt`,
`callInd`: libc, stdio, `bzalloc`/`bzfree`); the bytes or the result a function hands back to
code outside the library (`handBack`, `handBackVal`).

## Pointers

Every pointer keeps its provenance, the object it was derived from, only while it is derived
from a valid pointer by `gep` (C11 6.5.6p8), by copying, or by a load of its eight fragments;
each rule's doc string says which clause of C11 it follows, or that it is stricter.
* Arithmetic stays within `[0, size]` of the object, `inbounds` or not (`gep`); only `+ 0` on null.
* A relational comparison needs both pointers in one object, equality may compare any two
  (`ptrLt`, `ptrLe`, `ptrEq`, `ptrNe`).
* `ptrtoint` gives an integer that remembers the object; the difference of two of them needs the
  same object and is a plain integer (`sub`). `inttoptr` gives a pointer without provenance, whose
  every use but copying is UB (stricter than C, whose TS 6010 gives it an exposed object's).
* A pointer changed in place is invalid: a pointer load gets a valid pointer only from the
  eight fragments of one pointer, in order; any other bytes (an integer store over one, a
  fragment of another pointer, an undefined byte) give an invalid pointer, which may be copied
  and nothing else.
* When an object's lifetime ends (`free`, the return of the function that made it) every pointer
  to it is indeterminate: a dereference, arithmetic, a comparison, `ptrtoint`, a call or `free`
  with it is UB; copying it is not. The one exception is the quirk `cmpDeadPtr` (below): with
  it on, `==` and `!=` compare the addresses of a dead pointer.
* A pointer's bytes copied one by one (an `i8` load that is only copied, `loadByte`, then a
  `storeByte`; `memcpy`), all eight in order, are the pointer again; every other use of a fragment
  (arithmetic, a branch, an integer load wider than a byte) is UB.

## Addresses

The address of an object (`Env.addr`) is looked at by `ptrtoint`, and by the comparison of a dead
pointer under the quirk `cmpDeadPtr`. A block `malloc`ed by an allocator with a placement
(`Libc.mallocAt`) records the address the placement chose when it was allocated (`Obj.addr`), and
so does a stack object (`alloca`, with `Env.stackPlace`); any other object (a global, an object a
test builds) is laid out above every object before it, dead ones included. **A placement may give a
new object the address of a dead one**: C guarantees addresses only among the objects that are live
at the point of the allocation (`Placement.Guarantee`: nonzero, a multiple of 16, within the 64-bit
space, no overlap, and a gap that keeps a one-past pointer from equalling another object's
address, C11 6.5.9p6), and says nothing about a dead object's. Theorems quantify over every
`Env` and every memory, so over every placement; the bump layout (`Placement.fresh`, which never
reuses) is one placement, `Placement.reuse` another, and the default for the stack.

## The stack

The stack objects (`alloca`) take room that the `Env` provides, as an operating system reserves a
thread's stack: `Env.stack` bytes, of the semantics' objects as the layout reserves them
(`Mem.reserve`), not of a machine stack. An `alloca` that would take `Mem.stackUse` past it stops
with `Stop.stack`, a resource stop like `Stop.fuel` and never UB; a frame that returns gives its
bytes back. A theorem about a function that allocates states how much room it needs (`StackRoom`,
`<f>_stack`). The address of a stack object is the placement's, and legal whatever the heap holds
(`Placement.StackOk`). `bridge/README.md` has the details.

## Quirks

`Env.quirks` (`Bzip2/Bridge/Quirks.lean`) holds named, opt-in definitions of specific undefined
behaviour; every field is `false` by default, and then the semantics is the strict one described
here. A quirk turns one UB into a result and nothing else. A `Stop.ub` that a quirk would define
says so in its message. A theorem that relies on a quirk has the hypothesis
`E.quirks.<name> = true` in its statement.

## Undefined behaviour

Stops the run (`Stop.ub`), with a message saying which: besides the above,
* an access outside a live object, misaligned, through null or a function pointer, a store to a
  constant;
* an integer load of a pointer's bytes;
* `getelementptr` with the base or a partial sum outside the object (one past the end is
  allowed);
* signed or unsigned overflow of an `nsw`/`nuw` operation, a shift by the width or more,
  division by zero, `INT_MIN / -1`;
* `unreachable`, a call through a pointer that is not a function's, a call with values of the
  wrong types.

LLVM makes several of these poison rather than immediate UB; treating poison as UB where it
arises is stricter than LLVM for these operations.

## Calls

A call goes through the `Env`: `E.call f args`, for library and external functions alike, so a
caller's proof can assume its callees' proved specs (L3) instead of their code. `Library.link`
builds the `Env` in which the library's functions call each other's lifted code, with fuel.
External functions (`malloc`, `free`, `fprintf`, `fwrite`, ...) are whatever the `Env` says,
reached through `callExt`, which first checks their arguments; a theorem about a function that
calls one holds for every behaviour of it that its hypotheses allow. `Libc` gives `malloc`, `free`
and `exit` a meaning. Intrinsics (`llvm.memset`, `llvm.memcpy`) are defined here.

## Termination

By fuel: `Step.run` spends one unit per block, and stops with `Stop.fuel` when it runs out. A
refinement theorem says that with enough fuel the run returns the oracle's result, which
excludes both UB and non-termination on its inputs.
-/

namespace Bzip2.Bridge

/-- Why a run stopped without a result. -/
inductive Stop where
  /-- Undefined behaviour, or an operation outside the modelled subset; the string says which. -/
  | ub (what : String)
  /-- The fuel ran out. -/
  | fuel
  /-- The program called `exit` with this status. -/
  | exit (status : Int)
  /-- The stack ran out: an `alloca` would take `Mem.stackUse` past `Env.stack`. A resource stop,
  like `fuel`, and never `ub`: running out of stack is not a property of the program's values, and
  C does not define it. -/
  | stack
  deriving Repr, DecidableEq, Inhabited

/-- A pointer value. -/
inductive Ptr where
  /-- The null pointer. -/
  | null
  /-- Byte `off` of object `blk`. -/
  | mem (blk : Nat) (off : Int)
  /-- The address of the function named `name`. -/
  | fn (name : String)
  /-- What `inttoptr` makes of any integer: a pointer without provenance. Every use of it but
  copying is UB (stricter than C: TS 6010 lets an integer converted to a pointer pick up the
  provenance of an exposed object). -/
  | noprov
  /-- A pointer that was changed in place: loaded from bytes that are not the eight fragments of
  one pointer, in order (C11 6.2.6.1p4 gives the bytes of an object a meaning only as a whole;
  stricter than C and TS 6010, which let copies of a pointer's bytes keep its provenance after
  other bytes were written). Copying it is allowed, any other use is UB. -/
  | invalid
  deriving Repr, DecidableEq, Inhabited

/-- The origin of an integer made by `ptrtoint`. Subtraction of two addresses must refer
to one object (C11 6.5.6p9). Null has no such object. -/
inductive Tag where
  | none
  | addr (blk : Nat)
  | nullAddr
  deriving Repr, DecidableEq, Inhabited

/-- One byte of memory. -/
inductive Byte where
  /-- No bit defined: never written, or written as `undef`. -/
  | undef
  /-- A byte of an integer, all of whose bits are defined. -/
  | val (v : BitVec 8)
  /-- A byte of an integer some of whose bits are defined (not none, not all): `d` has a 1 where
  a bit is defined; `v` is 0 where it is not. `Byte.of` makes bytes in this normal form. -/
  | part (v d : BitVec 8)
  /-- A fully defined integer byte, part of a stored `ptrtoint` result (C11 6.5.6p9).
  Unlike a pointer fragment it can be read as an integer. -/
  | address (origin : Tag) (index count : Nat) (v : BitVec 8)
  /-- Byte `i` (`0 ≤ i < 8`) of the stored pointer `p`. -/
  | frag (p : Ptr) (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The byte with value `v` of which the bits set in `d` are defined. -/
def Byte.of (v d : BitVec 8) : Byte :=
  if d = 255 then .val v else if d = 0 then .undef else .part (v &&& d) d

/-- A byte's value and which of its bits are defined, unless it is a pointer's. -/
def Byte.bits : Byte → Option (BitVec 8 × BitVec 8)
  | .undef => some (0, 0)
  | .val v | .address _ _ _ v => some (v, 255)
  | .part v d => some (v, d)
  | .frag _ _ => none

/-- Where an object came from. -/
inductive Kind where
  | global
  | stack
  | heap
  deriving Repr, DecidableEq, Inhabited

/-- One allocated object. -/
structure Obj where
  /-- Its bytes. -/
  bytes : Array Byte
  /-- Global, stack slot or heap block. -/
  kind : Kind
  /-- `false` once freed, or once the function whose stack slot it is has returned. -/
  live : Bool := true
  /-- `false` for constants (string literals, `const` globals). -/
  writable : Bool := true
  /-- The address the allocator chose when it allocated the object (`Libc.mallocAt`), kept after
  the object dies: the address of a dead object is still what it was. `none` for an object no
  placement chose the address of (a global, a stack slot, an object a test builds): it is laid
  out above every object before it (`Mem.addrOf`). -/
  addr : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The memory: the objects, by number. -/
abbrev Mem := Array Obj

/-- The lifted code's monad: memory as state; a run stops with `Stop`. -/
abbrev M := StateT Mem (Except Stop)

/-- Stop with undefined behaviour. -/
def ub {α : Type} (what : String) : M α := throw (.ub what)

/-! ## Integers with defined bits -/

/-- An integer of `w` bits: its value, a mask with a 1 at each bit that is defined, and a tag.
The value of an undefined bit means nothing: no operation reads it. -/
structure Bits (w : Nat) where
  /-- The value, where the mask says it is defined. -/
  val : BitVec w
  /-- A 1 at each defined bit. -/
  mask : BitVec w
  /-- What it remembers of where it came from. -/
  tag : Tag := .none
  deriving Repr, DecidableEq, Inhabited

namespace Bits

variable {w : Nat}

/-- A fully defined integer. -/
def ofBitVec (v : BitVec w) : Bits w := ⟨v, BitVec.allOnes w, .none⟩

instance : Coe (BitVec w) (Bits w) := ⟨ofBitVec⟩

/-- A numeral is a fully defined integer. -/
instance (n : Nat) : OfNat (Bits w) n := ⟨ofBitVec (BitVec.ofNat w n)⟩

/-- A fully defined `i1`. -/
def ofBool (b : Bool) : Bits 1 := ofBitVec (BitVec.ofBool b)

/-- An integer none of whose bits is defined; `v` is the (meaningless) bits it happens to have. -/
def undef (v : BitVec w) : Bits w := ⟨v, 0, .none⟩

/-- Whether every bit is defined. -/
def full (a : Bits w) : Bool := a.mask == BitVec.allOnes _

/-- The value, if every bit is defined; UB otherwise (`what` names the use). -/
def defd (a : Bits w) (what : String) : M (BitVec w) :=
  if a.mask = BitVec.allOnes _ then pure a.val else ub s!"undefined bit in {what}"

/-- The branch condition `c`: UB if its bit is undefined. -/
def branch (c : Bits 1) : M Bool :=
  if c.mask = BitVec.allOnes _ then pure (c.val == 1) else ub "undefined bit in a branch condition"

/-- The scrutinee of a `switch`: UB if any bit is undefined. -/
def switch (a : Bits w) : M (BitVec w) := a.defd "a switch condition"

/-- A `getelementptr` index, as the signed integer it is: UB if any bit is undefined (an address
must not depend on an undefined bit). -/
def index (a : Bits w) : M Int :=
  if a.mask = BitVec.allOnes _ then pure a.val.toInt
  else ub "undefined bit in a getelementptr index (an address)"

/-- The result of an operation that mixes all its bits (arithmetic, comparisons): fully defined
when every input is, else every bit undefined. -/
def mixed (ok : Bool) (r : BitVec w) : Bits w := if ok then ofBitVec r else undef 0

/-- An integer phi copies its incoming value on the edge taken, including mask and tag. -/
def phi (a : Bits w) : Bits w := a

/-- `and`: defined where both bits are, or either is a defined 0. -/
def and (a b : Bits w) : Bits w :=
  let d := (a.mask &&& b.mask) ||| (a.mask &&& ~~~a.val) ||| (b.mask &&& ~~~b.val)
  ⟨(a.val &&& b.val) &&& d, d, .none⟩

/-- `or`: defined where both bits are, or either is a defined 1. -/
def or (a b : Bits w) : Bits w :=
  let d := (a.mask &&& b.mask) ||| (a.mask &&& a.val) ||| (b.mask &&& b.val)
  ⟨(a.val ||| b.val) &&& d, d, .none⟩

/-- `xor`: defined where both bits are. -/
def xor (a b : Bits w) : Bits w :=
  let d := a.mask &&& b.mask
  ⟨(a.val ^^^ b.val) &&& d, d, .none⟩

/-- `not` (`xor x, -1`): the mask is kept. -/
def not (a : Bits w) : Bits w := ⟨~~~a.val &&& a.mask, a.mask, .none⟩

instance : AndOp (Bits w) := ⟨and⟩
instance : OrOp (Bits w) := ⟨or⟩
instance : XorOp (Bits w) := ⟨xor⟩

/-- `zext` and `trunc` to `n` bits: the mask is carried bit by bit; the bits `zext` adds are
defined zeros. -/
def setWidth (a : Bits w) (n : Nat) : Bits n :=
  ⟨a.val.setWidth n &&& (a.mask.setWidth n ||| (BitVec.allOnes n <<< w)),
   a.mask.setWidth n ||| (BitVec.allOnes n <<< w), a.tag⟩

/-- `sext` to `n` bits: the mask is sign-extended too (a copy of the sign bit is defined only if
the sign bit is). -/
def signExtend (a : Bits w) (n : Nat) : Bits n :=
  ⟨a.val.signExtend n &&& a.mask.signExtend n, a.mask.signExtend n, a.tag⟩

/-- `icmp`: defined only if every bit of both operands is. -/
def icmp (f : BitVec w → BitVec w → Bool) (a b : Bits w) : Bits 1 :=
  if a.mask = BitVec.allOnes _ ∧ b.mask = BitVec.allOnes _ then ofBool (f a.val b.val)
  else undef 0

def eq (a b : Bits w) : Bits 1 := icmp (· == ·) a b
def ne (a b : Bits w) : Bits 1 := icmp (· != ·) a b
def ult (a b : Bits w) : Bits 1 := icmp BitVec.ult a b
def ule (a b : Bits w) : Bits 1 := icmp BitVec.ule a b
def slt (a b : Bits w) : Bits 1 := icmp BitVec.slt a b
def sle (a b : Bits w) : Bits 1 := icmp BitVec.sle a b

/-- A `select` needs a defined condition. It copies just the chosen arm, with its own mask
and tag (as for the selected operand of C11 6.5.15p4). -/
def select (c : Bits 1) (a b : Bits w) : M (Bits w) :=
  if c.mask = BitVec.allOnes _ then pure (if c.val == 1 then a else b)
  else ub "undefined bit in a select condition"

/-- A bitcast between equal widths preserves the representation, including its mask. -/
def bitcast (a : Bits w) : Bits w := a

end Bits

/-- `select` on a value that is not an integer (a pointer, a float). -/
def select {α : Type} (c : Bits 1) (a b : α) : M α :=
  if c.mask = BitVec.allOnes _ then pure (if c.val == 1 then a else b)
  else ub "undefined bit in a select condition"

/-- A value passed to or returned from a call. -/
inductive Val where
  | int (w : Nat) (b : Bits w)
  | ptr (p : Ptr)
  | f32 (x : Bits 32)
  | f64 (x : Bits 64)
  /-- What a `void` function returns. -/
  | void
  deriving Inhabited

/-! ## The stack as a resource

The stack objects (`alloca`) of a run take room, and the room is the `Env`'s to provide, as an
operating system reserves a thread's stack (`Env.stack`). What an object takes is what the layout
reserves for it (`Mem.reserve`): its size rounded up to a multiple of 16, and at least one byte
more (the gap that keeps a one-past pointer from being the next object's address, C11 6.5.9p6).
`Mem.stackUse m` adds it up for the live stack objects of `m`. A stack object that has died
(`frame`) takes nothing, and its address is free for a later object (`Placement`, below). -/

/-- What the layout reserves for an object of `n` bytes: `n` rounded up to a multiple of 16, with a
gap of at least one byte (the next multiple of 16 *strictly* above `n`). -/
def Mem.reserve (n : Nat) : Nat := 16 * (n / 16 + 1)

/-- The size of object `b` of `m` if it is a live stack object, and `none` for any other object
(a dead one, a global, a heap block) or none at all. -/
def Mem.stackSize (m : Mem) (b : Nat) : Option Nat :=
  match m[b]? with
  | some o => if o.live = true ∧ o.kind = .stack then some o.bytes.size else none
  | none => none

/-- The bytes the live stack objects of `m` take, each as the layout reserves it. A dead one takes
none. -/
def Mem.stackUse (m : Mem) : Nat :=
  ((List.range m.size).map fun b => ((Mem.stackSize m b).map Mem.reserve).getD 0).sum

/-- `m'` goes on from `m` with the same live stack objects: every object of `m` is there (and maybe
more), and the live stack objects, with their sizes, are the same ones. A call that uses no stack of
the semantics' objects leaves memory so (`Env.CallsFit`). -/
def Mem.Same (m m' : Mem) : Prop :=
  m.size ≤ m'.size ∧ ∀ b, Mem.stackSize m' b = Mem.stackSize m b

/-! ## Addresses

The address of an object is a natural number, so that the layout itself cannot wrap; `ptrtoint`
checks that it fits the 64-bit space. An object carries the address its allocator chose when it
allocated it (`Obj.addr`). One that carries none is laid out above every object before it. The
guarantees C gives about addresses are about the objects that are live (`Placement.Guarantee`),
so the address of a dead object may be a live object's. -/

/-- The first address of the layout: `base` rounded up to a multiple of 16, and at least 16
(address 0 is null's). -/
def Mem.first (base : Nat) : Nat := 16 * max 1 ((base + 15) / 16)

/-- The first multiple of 16 *strictly* above the end of an object of `n` bytes at `a`. Thus even
a one-past address cannot equal the next base (we exclude C11 6.5.9p6 adjacency). For `a` a
multiple of 16 it is `a + 16 * (n / 16 + 1)`. -/
def Mem.past (a n : Nat) : Nat := 16 * ((a + n) / 16 + 1)

/-- The first free address above the first `k` objects of `m`: above the end of each of them,
dead ones included. An object with no recorded address is at the top that its predecessors
leave. -/
def Mem.top (base : Nat) (m : Mem) : Nat → Nat
  | 0 => Mem.first base
  | k + 1 =>
    let t := Mem.top base m k
    match m[k]? with
    | some o => max t (Mem.past (o.addr.getD t) o.bytes.size)
    | none => t

/-- The address of object `b`: the one it carries, or else the first free address above the
objects before it. For a memory in which no object carries an address, each allocation reserves
`16 * (n / 16 + 1)` bytes, dead ones included: the bump layout. -/
def Mem.addrOf (base : Nat) (m : Mem) (b : Nat) : Nat :=
  match m[b]? with
  | some o => o.addr.getD (Mem.top base m b)
  | none => Mem.top base m b

/-- A placement: the address of a new object of `n` bytes, given the memory it goes into. -/
abbrev Placement := Mem → Nat → Nat

namespace Placement

/-- The bump layout: above every object so far, dead ones included, so an address is never
reused. -/
def fresh (base : Nat) : Placement := fun m _ => Mem.top base m m.size

/-- A layout that reuses freed memory: just above the highest object that is live, so a block
freed at the top gives its address to the next block. -/
def reuse (base : Nat) : Placement := fun m _ =>
  (List.range m.size).foldl (fun t b =>
    match m[b]? with
    | some o => if o.live then max t (Mem.past (Mem.addrOf base m b) o.bytes.size) else t
    | none => t) (Mem.first base)

end Placement

/-- What the lifted code needs from outside itself. -/
structure Env where
  /-- The address of each global variable, by name (`file:name` for a file's private ones). -/
  glob : String → Ptr
  /-- Call a function by name with arguments: library functions and external ones alike. -/
  call : String → List Val → M Val
  /-- Start laying out objects at or above this address. Zero is reserved for null. -/
  addrBase : Nat := 4096
  /-- The bits an `undef` operand has, of each width. None of them is defined (the operand's
  mask is 0), so nothing can depend on them: a theorem holds for every choice. -/
  arb : (w : Nat) → BitVec w
  /-- The quirks that are on (`Bzip2/Bridge/Quirks.lean`): named definitions of specific
  undefined behaviour. Every one is off by default, which is the strict semantics. A theorem
  quantifies over this like the rest of `Env`; one that relies on a quirk says so in a hypothesis
  `E.quirks.<name> = true`. -/
  quirks : Quirks := Quirks.strict
  /-- The bytes available to stack objects: what is left of the thread's stack. An `alloca` that
  would take `Mem.stackUse` past it stops with `Stop.stack`; every theorem states how much of it its
  function needs (`StackRoom`). The default is 8 MiB, a usual thread stack. These are bytes of the
  semantics' objects, as the layout reserves them (`Mem.reserve`), not of the machine stack: a
  compiled frame also holds saved registers and spills, and can drop objects that live in
  registers. -/
  stack : Nat := 8 * 2 ^ 20
  /-- Where `alloca` puts a stack object, given the memory before it: chosen by the `Env`, recorded
  in the object (`Obj.addr`) and kept after the object dies. The placement must give a legal
  address (`Placement.Guarantee`) to every stack allocation that keeps `Mem.stackUse` within
  `stack`, whatever the heap holds (`Placement.StackOk`): the stack's room is the `Env`'s to
  provide, as an operating system reserves a thread's stack. The default, `Placement.reuse`, puts
  the object above every live one, wherever they are, and so does that while the memory has room
  (`Placement.reuse_stackOk`, `Proofs/Layout.lean`). `alloca` does not check the address, so a
  theorem needs nothing of the placement but the room (`StackRoom`), and holds for every
  placement. As in `Libc.mallocAt`, the base of the default must be `addrBase`. -/
  stackPlace : Placement := Placement.reuse addrBase

/-- The address of object `b` in `m`, from `E.addrBase`. -/
def Env.addr (E : Env) (m : Mem) (b : Nat) : Nat := Mem.addrOf E.addrBase m b

/-- **Room for `X` more bytes of stack objects** in `m`: what the live ones take, and `X`, are
within `E.stack`. A function that needs at most `X` bytes of stack never stops with `Stop.stack` when
called with `StackRoom E m X` (its `<f>_stack` theorem). -/
def StackRoom (E : Env) (m : Mem) (X : Nat) : Prop := Mem.stackUse m + X ≤ E.stack

instance (E : Env) (m : Mem) (X : Nat) : Decidable (StackRoom E m X) :=
  inferInstanceAs (Decidable (Mem.stackUse m + X ≤ E.stack))

/-- **The calls of `E` to the functions `P` names use no stack of the semantics' objects.** The
bound of a function (`<f>_stack`) counts the stack objects of its own code; a call hands control to
another function, which has a bound of its own (`StackRoom E m X` with the callee's `X`, and the
caller's `X` includes it). `CallsFit E P` is what a caller's `<f>_stack` theorem assumes of a
callee whose bound is 0, the code outside the library and the library functions that allocate no
stack object alike: with room (`StackRoom E m 0`) a call to `f` with `P f` never stops with
`Stop.stack`, and when it returns, the memory has every object it had and the live stack objects
are the ones it started with (`Mem.Same`). Nothing in `E.call` makes this true, so a theorem about
a function that makes calls states it; the theorems of a function that makes none do not. -/
def Env.CallsFit (E : Env) (P : String → Prop) : Prop :=
  ∀ f, P f → ∀ (args : List Val) (m : Mem), StackRoom E m 0 →
    (E.call f args).run m ≠ .error .stack ∧
    ∀ r m', (E.call f args).run m = .ok (r, m') → Mem.Same m m'

/-! ## Blocks and fuel -/

/-- What a basic block does next: jump to a block, or return. -/
inductive Step (L R : Type) where
  | jump (l : L)
  | ret (r : R)

/-- Run blocks from `l` until one returns, one unit of fuel per block. -/
def Step.run {L R : Type} (step : L → M (Step L R)) : Nat → L → M R
  | 0, _ => throw .fuel
  | n + 1, l => do
    match ← step l with
    | .jump l' => Step.run step n l'
    | .ret r => pure r

/-! ## Memory access -/

/-- The bytes `[o, o + n)` of `a`. -/
def readBytes (a : Array Byte) (o n : Nat) : List Byte := (a.extract o (o + n)).toList

/-- `a` with the bytes from `o` on replaced by `bs`. -/
def writeBytes (a : Array Byte) (o : Nat) : List Byte → Array Byte
  | [] => a
  | b :: bs => writeBytes (a.set! o b) (o + 1) bs

/-- The little-endian bytes of the fully defined integer `v` (`w` a multiple of 8). -/
def encode (w : Nat) (v : BitVec w) : List Byte :=
  (List.range (w / 8)).map fun i => .val (v.extractLsb' (8 * i) 8)

/-- The unsigned value of little-endian integer bytes, if they all are fully defined. -/
def decodeNat : List Byte → Option Nat
  | [] => some 0
  | .val b :: rest => (decodeNat rest).map fun n => b.toNat + 256 * n
  | _ :: _ => none

/-- The integer of width `w` that fully defined little-endian bytes hold, if they hold one. -/
def decode (w : Nat) (bs : List Byte) : Option (BitVec w) := (decodeNat bs).map (BitVec.ofNat w)

/-- The eight bytes of a stored pointer (C11 6.2.6.1p4). -/
def encodePtr (p : Ptr) : List Byte := (List.range 8).map (Byte.frag p)

/-- Decode only intact, ordered fragments (stricter than C, as in `loadPtr`). -/
def decodePtr : List Byte → Option Ptr
  | [.frag p 0, .frag p1 1, .frag p2 2, .frag p3 3, .frag p4 4, .frag p5 5, .frag p6 6,
     .frag p7 7] =>
    if p1 = p ∧ p2 = p ∧ p3 = p ∧ p4 = p ∧ p5 = p ∧ p6 = p ∧ p7 = p then some p
    else none
  | _ => none

/-- The value and the defined mask of little-endian integer bytes, as numbers, if none is a
pointer's. -/
def decodeNat2 : List Byte → Option (Nat × Nat)
  | [] => some (0, 0)
  | b :: rest =>
    match b.bits, decodeNat2 rest with
    | some (v, d), some (n, m) => some (v.toNat + 256 * n, d.toNat + 256 * m)
    | _, _ => none

/-- An intact stored address integer keeps the object for the subtraction check
(C11 6.5.6p9). A partial read or a mix of bytes is an ordinary integer. -/
def addressTag (bs : List Byte) : Tag :=
  match bs with
  | .address t 0 n _ :: _ =>
    if bs.length == n && bs.zipIdx.all (fun (b, i) => match b with
        | .address t' j n' _ => t == t' && i == j && n == n'
        | _ => false) then t else .none
  | _ => .none

/-- The integer of width `w` that little-endian bytes hold (with the mask of their defined bits),
if none of them is a pointer's. -/
def Bits.decode (w : Nat) (bs : List Byte) : Option (Bits w) :=
  (decodeNat2 bs).map fun (n, m) => ⟨BitVec.ofNat w n, BitVec.ofNat w m, addressTag bs⟩

/-- The little-endian bytes of `a` (`w` a multiple of 8), with the defined mask of
each byte. Store a `ptrtoint` origin with the bytes of the address integer (C11 6.5.6p9). -/
def Bits.bytes {w : Nat} (a : Bits w) : List Byte :=
  (List.range (w / 8)).map fun i =>
    let v := a.val.extractLsb' (8 * i) 8
    match a.tag with
    | .none => Byte.of v (a.mask.extractLsb' (8 * i) 8)
    | t => if a.full then .address t i (w / 8) v else Byte.of v (a.mask.extractLsb' (8 * i) 8)

/-- The object `p` points into and the offset, for an access of `n` bytes aligned to `align`:
UB unless `p` points into an object that is live (C11 6.2.4p2) and holds all `n` bytes (C11
6.5.6p8: not one past the end), and the offset is aligned. -/
def access (p : Ptr) (n align : Nat) : M (Nat × Nat × Obj) := do
  match p with
  | .mem b o =>
    match (← get)[b]? with
    | none => ub "access through a pointer to no object"
    | some obj =>
      if obj.live then
        if 0 ≤ o ∧ o + n ≤ obj.bytes.size then
          if o % align = 0 then pure (b, o.toNat, obj) else ub "misaligned access"
        else ub "access out of bounds"
      else ub "access to a freed or dead object"
  | .null => ub "access through the null pointer"
  | .fn _ => ub "access through a function pointer"
  | .noprov => ub "access through a pointer without provenance (inttoptr)"
  | .invalid => ub "access through an invalid pointer (changed in place)"

/-- Interpreting raw bytes as an integer is UB on any pointer fragment (stricter than
C11 6.5p7 for character access). Even a bitwise operation needs this conversion. -/
def asInteger (w : Nat) (bs : List Byte) : M (Bits w) :=
  match Bits.decode w bs with
  | some v => pure v
  | none => ub "integer load of a pointer's bytes (a fragment may only be copied)"

/-- `load iN` as an integer (`N` a multiple of 8). The mask comes from memory.
A fragment may only be copied (stricter than C11 6.5p7). -/
def load (w : Nat) (p : Ptr) (align : Nat) : M (Bits w) := do
  let (_, o, obj) ← access p (w / 8) align
  asInteger w (readBytes obj.bytes o (w / 8))

/-- `load i8` for byte copying (C11 6.2.6.1p4). A raw `Byte` can go straight to
`storeByte`. It cannot be an operand of even a pure integer operation without
`asInteger`, which rejects pointer fragments (stricter than C). -/
def loadByte (p : Ptr) (align : Nat) : M Byte := do
  let (_, o, obj) ← access p 1 align
  pure obj.bytes[o]!

/-- `load T*, T** p, align a`. A valid pointer comes only from the eight fragments of one pointer,
in order; any other bytes (an integer written over part of one, a fragment of another pointer, an
undefined byte) give an invalid pointer (stricter than C and TS 6010: a pointer changed in place
loses its provenance), which may be copied and nothing else. -/
def loadPtr (p : Ptr) (align : Nat) : M Ptr := do
  let (_, o, obj) ← access p 8 align
  pure ((decodePtr (readBytes obj.bytes o 8)).getD .invalid)

/-- Write `bs` at `p`, checked as an access of `bs.length` bytes aligned to `align`. (Through
`Array.modify`, so that a run by `#eval` updates the object in place.) -/
def storeBytes (bs : List Byte) (p : Ptr) (align : Nat) : M Unit := do
  let (b, o, obj) ← access p bs.length align
  if obj.writable then
    modify fun m => m.modify b fun obj => { obj with bytes := writeBytes obj.bytes o bs }
  else ub "store to a constant"

/-- `store iN v, iN* p, align a` (`N` a multiple of 8): the bytes keep the mask of `v`. -/
def store {w : Nat} (v : Bits w) (p : Ptr) (align : Nat) : M Unit :=
  storeBytes v.bytes p align

/-- `store i8` of a copied byte, including a pointer fragment (C11 6.2.6.1p4). -/
def storeByte (v : Byte) (p : Ptr) (align : Nat) : M Unit := storeBytes [v] p align

/-- `store T* q, T** p, align a` copies all eight fragments (C11 6.2.6.1p4). -/
def storePtr (q p : Ptr) (align : Nat) : M Unit := storeBytes (encodePtr q) p align

/-- Whether every partial sum from `o` lies in `[0, n]` (C11 6.5.6p8). -/
def inbounds (n : Nat) (o : Int) : List Int → Bool
  | [] => 0 ≤ o ∧ o ≤ n
  | d :: ds => 0 ≤ o ∧ o ≤ n ∧ inbounds n (o + d) ds

/-- `getelementptr`, with or without `inbounds`: `ds` are the byte offsets its indices add, in
order (the lifter computes them from the types). UB unless the base and every partial sum lie
within a live object (C11 6.2.4p2) or one past its end (C11 6.5.6p8); on null only `+ 0` is
allowed (C11 6.5.6p8 gives null arithmetic no meaning, so this is more lenient than C11, as C++
is); arithmetic on a function pointer, a pointer without provenance or an invalid one is UB. -/
def gep (p : Ptr) (ds : List Int) : M Ptr := do
  match p with
  | .mem b o =>
    match (← get)[b]? with
    | none => ub "getelementptr on a pointer to no object"
    | some obj =>
      if obj.live then
        if inbounds obj.bytes.size o ds then pure (.mem b (o + ds.sum))
        else ub "pointer arithmetic leaves its object (C11 6.5.6p8)"
      else ub "pointer arithmetic on a pointer to a dead object (C11 6.2.4p2)"
  | .null =>
    if ds.all (· == 0) then pure .null
    else ub "pointer arithmetic on null other than + 0 (C11 6.5.6p8)"
  | .fn _ => ub "pointer arithmetic on a function pointer (C11 6.5.6p2)"
  | .noprov => ub "pointer arithmetic on a pointer without provenance (inttoptr)"
  | .invalid => ub "pointer arithmetic on an invalid pointer (changed in place)"

/-- `alloca`: a fresh stack object of `n` bytes, no bit of which is defined, at the address the
`Env`'s placement gives it (recorded in the object, as the address of a dead object stays what it
was). If the live stack objects and this one would take more than `E.stack`, the run stops with
`Stop.stack`: a resource stop, never `Stop.ub`. Within the room it always succeeds: the address is
`E.stackPlace`'s, which must be a legal one (`Placement.StackOk`, `Env.stackPlace`). -/
def alloca (E : Env) (n : Nat) : M Ptr := do
  let m ← get
  if Mem.stackUse m + Mem.reserve n ≤ E.stack then
    set (m.push
      { bytes := Array.replicate n .undef, kind := .stack, addr := some (E.stackPlace m n) })
    pure (.mem m.size 0)
  else throw .stack

/-- End the lifetime of stack objects numbered `n` or more (C11 6.2.4p2). -/
def killStack (n : Nat) (m : Mem) : Mem :=
  m.mapIdx fun i o => if n ≤ i ∧ o.kind = .stack then { o with live := false } else o

/-- Run a function body that has `alloca`s: its stack objects die when it returns, and every
pointer to them is indeterminate (C11 6.2.4p2). -/
def frame {α : Type} (x : M α) : M α := do
  let n := (← get).size
  let r ← x
  modify (killStack n)
  pure r

/-- `llvm.memset`: `n` copies of the byte `v` (with its mask) from `p`; UB if `n` has an
undefined bit. -/
def memset (p : Ptr) (v : Bits 8) (n : Bits 64) : M Unit := do
  let n ← n.defd "the length of a memset"
  storeBytes (List.replicate n.toNat (Byte.of v.val v.mask)) p 1

/-- `llvm.memcpy`: `n` bytes from `src` to `dst`, as they are: their values, masks and the
fragments of stored pointers, so that copying a pointer's eight bytes in order keeps it valid. UB
if `n` has an undefined bit, or the ranges overlap (C11 7.24.2.1p2). -/
def memcpy (dst src : Ptr) (n : Bits 64) : M Unit := do
  let n ← n.defd "the length of a memcpy"
  let (b1, o1, _) ← access dst n.toNat 1
  let (b2, o2, obj2) ← access src n.toNat 1
  if b1 = b2 ∧ o1 < o2 + n.toNat ∧ o2 < o1 + n.toNat then ub "memcpy of overlapping ranges"
  else storeBytes (readBytes obj2.bytes o2 n.toNat) dst 1

/-! ## Pointers

The uses of a pointer other than copying it. -/

/-- A use of `p` other than copying it (`what` names it): UB for a pointer into an object whose
lifetime ended (C11 6.2.4p2: its value became indeterminate), a pointer without provenance
(`inttoptr`: stricter than C, TS 6010 lets it pick up one), an invalid one (changed in place:
stricter than C and TS 6010). The one use that a quirk defines is `==` and `!=` of a dead pointer
(`cmpOperand`, quirk `cmpDeadPtr`); every other use is UB whatever the quirks. -/
def usable (p : Ptr) (what : String) : M Unit := do
  match p with
  | .null | .fn _ => pure ()
  | .mem b _ =>
    match (← get)[b]? with
    | some obj =>
      if obj.live then pure ()
      else ub s!"{what} of a pointer to an object whose lifetime ended (C11 6.2.4p2)"
    | none => ub s!"{what} of a pointer to no object"
  | .noprov => ub s!"{what} of a pointer without provenance (inttoptr: stricter than C)"
  | .invalid => ub s!"{what} of an invalid pointer (changed in place: stricter than C)"

/-- `p` may be used other than by copying it, in `m`: null, a function, or a pointer into a live
object (C11 6.2.4p2). This is what `usable p` checks. -/
def Usable (m : Mem) : Ptr → Prop
  | .null => True
  | .fn _ => True
  | .mem b _ => ∃ obj, m[b]? = some obj ∧ obj.live = true
  | .noprov => False
  | .invalid => False

/-- Whether `p` points into an object whose lifetime ended in `m` (C11 6.2.4p2). A pointer to no
object, null, a function pointer, a pointer without provenance and an invalid one do not. -/
def Ptr.dead (p : Ptr) (m : Mem) : Bool :=
  match p with
  | .mem b _ =>
    match m[b]? with
    | some obj => !obj.live
    | none => false
  | _ => false

/-- The address of a pointer into an object of `m`, dead or alive: the object's address
(`Env.addr`) plus the offset, as `ptrtoint` computes it, without `ptrtoint`'s other checks. A
pointer that is no pointer into an object has none. -/
def Ptr.addr? (p : Ptr) (E : Env) (m : Mem) : Option Int :=
  match p with
  | .mem b o =>
    match m[b]? with
    | some _ => some ((E.addr m b : Nat) + o)
    | none => none
  | _ => none

/-- An operand of `==` or `!=` (C11 6.5.9): a null pointer, a function pointer, or a pointer into
a live object; a pointer into an object whose lifetime ended is UB (C11 6.2.4p2) unless the quirk
`cmpDeadPtr` is on, and a pointer without provenance or an invalid one is UB whatever the
quirks. -/
def cmpOperand (E : Env) (p : Ptr) : M Unit :=
  match p with
  | .mem b _ => do
    match (← get)[b]? with
    | some obj =>
      if obj.live || E.quirks.cmpDeadPtr then pure ()
      else ub "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2; \
        defined under quirk cmpDeadPtr)"
    | none => ub "comparison of a pointer to no object"
  | _ => usable p "comparison"

/-- Whether two pointers have the same address in `m`: both point into objects of `m` (dead or
alive) at the same address. Null and a function pointer have none, so a pointer into an object
is unequal to them. -/
def Ptr.sameAddr (E : Env) (m : Mem) (p q : Ptr) : Bool :=
  match p.addr? E m, q.addr? E m with
  | some x, some y => x == y
  | _, _ => false

/-- Whether two accepted operands of `==` are equal in `m`. Two pointers into live objects, null
or function pointers are equal if both are null, or point to the same byte of one object, or are
one function (C11 6.5.9p6). With a dead pointer among them (only under the quirk `cmpDeadPtr`)
the addresses compare (`Ptr.sameAddr`): a dead pointer is unequal to null and to a function
pointer, and equal to a pointer into an object (dead or alive) at the same address. -/
def ptrSame (E : Env) (m : Mem) (p q : Ptr) : Bool :=
  if p.dead m || q.dead m then p.sameAddr E m q else p == q

/-- `icmp eq` of pointers (C11 6.5.9p6): any two pointers that may be used may be compared; two
pointers are equal if both are null, or point to the same byte of one object, or are one function.
A pointer into an object whose lifetime ended is UB (C11 6.2.4p2), unless
`E.quirks.cmpDeadPtr` is on: then the addresses are compared (`ptrSame`). -/
def ptrEq (E : Env) (a b : Ptr) : M (Bits 1) := do
  cmpOperand E a
  cmpOperand E b
  let m ← get
  pure (Bits.ofBool (ptrSame E m a b))

/-- `icmp ne` of pointers (C11 6.5.9p6), as `ptrEq`. -/
def ptrNe (E : Env) (a b : Ptr) : M (Bits 1) := do
  cmpOperand E a
  cmpOperand E b
  let m ← get
  pure (Bits.ofBool (!ptrSame E m a b))

/-- A relational `icmp` of pointers, signed or not (C11 6.5.8p5): both must point into the same
object, else UB; null and functions are in no object. -/
def ptrRel (f : Int → Int → Bool) (a b : Ptr) : M (Bits 1) := do
  usable a "relational comparison"
  usable b "relational comparison"
  match a, b with
  | .mem b1 o1, .mem b2 o2 =>
    if b1 = b2 then pure (Bits.ofBool (f o1 o2))
    else ub "relational comparison of pointers into different objects (C11 6.5.8p5)"
  | _, _ => ub "relational comparison of pointers that do not point into one object (C11 6.5.8p5)"

/-- `icmp ult`/`slt` of pointers (C11 6.5.8p5): `a < b`. -/
def ptrLt (a b : Ptr) : M (Bits 1) := ptrRel (· < ·) a b

/-- `icmp ule`/`sle` of pointers (C11 6.5.8p5): `a ≤ b`. -/
def ptrLe (a b : Ptr) : M (Bits 1) := ptrRel (· ≤ ·) a b

/-- `ptrtoint`: the address of `p` (`E.addr` of its object, plus the offset), as `w` bits, and the
object it came from (C11 6.3.2.3p6, 6.5.6p9). UB for a pointer into a dead object, without
provenance, or invalid. -/
def ptrtoint (E : Env) (w : Nat) (p : Ptr) : M (Bits w) := do
  usable p "ptrtoint"
  match p with
  | .null => pure ⟨0, BitVec.allOnes w, .nullAddr⟩
  | .mem b o =>
    let m ← get
    let base := E.addr m b
    if o < 0 ∨ o > m[b]!.bytes.size then ub "ptrtoint outside its object (C11 6.5.6p8)"
    if base + m[b]!.bytes.size ≥ 2 ^ 64 then ub "address space exhausted (C11 6.3.2.3p6)"
    pure ⟨BitVec.ofNat w (base + o.toNat), BitVec.allOnes w, .addr b⟩
  | _ => ub "ptrtoint of a function pointer"

/-- `inttoptr`: a pointer without provenance, whatever the integer, even a `ptrtoint` of a valid
pointer: any use of it but copying is UB (stricter than C, whose TS 6010 gives it the provenance
of an exposed object; C11 6.3.2.3p5 leaves the result implementation-defined). -/
def inttoptr {w : Nat} (_ : Bits w) : M Ptr := pure .noprov

/-! ## Placements

A placement is where an allocator puts a new object: the address of an object of `n` bytes
allocated into the memory `m`. `Libc.mallocAt` records the address in the new block (`Obj.addr`),
so it stays the block's address after `free`, and a later allocation may be given it.
`Placement.Guarantee` gives the requirements for a new address among the live objects.
`Placement.valid` checks these requirements at allocation time. `Placement.Ok E P` says `P`
meets them under the sufficient space condition `Placement.Room`. A theorem takes the memory
as it is, with whatever addresses its objects carry, so it holds
however the allocator reuses memory; a theorem that needs a fact about addresses states it. -/

namespace Placement

/-- What C guarantees about the address `a` of a new object of `n` bytes, among the objects of `m`
that are live (and nothing about the dead ones, whose addresses it may take):
* `nonzero`: not 0, which is null's;
* `aligned`: a multiple of 16, the alignment the bridge gives every object;
* `fits`: the object, and the address one past its end, lie within the 64-bit space;
* `separate`: from each live object it is disjoint, one past the end included: no overlap, and a
  one-past pointer never equals the address of another object (the gap that excludes adjacency
  under C11 6.5.9p6). -/
structure Guarantee (E : Env) (m : Mem) (n a : Nat) : Prop where
  nonzero : 0 < a
  aligned : a % 16 = 0
  fits : a + n < 2 ^ 64
  separate : ∀ b obj, m[b]? = some obj → obj.live = true →
    a + n < E.addr m b ∨ E.addr m b + obj.bytes.size < a

/-- Check the guarantees for a candidate address at the point of allocation. -/
def valid (base : Nat) (m : Mem) (n a : Nat) : Bool :=
  (0 < a && a % 16 == 0 && a + n < 2 ^ 64) &&
    (List.range m.size).all fun b =>
      match m[b]? with
      | some o => !o.live || a + n < Mem.addrOf base m b || Mem.addrOf base m b + o.bytes.size < a
      | none => true

/-- A memory with room for another object of `n` bytes: everything so far lies in the lower
quarter of the 64-bit space, so a placement that finds an address above it still fits. -/
def Room (E : Env) (m : Mem) (n : Nat) : Prop :=
  E.addrBase < 2 ^ 62 ∧ n < 2 ^ 62 ∧
    ∀ b obj, m[b]? = some obj → E.addr m b + obj.bytes.size < 2 ^ 62

/-- `P` meets everything C guarantees: whatever the memory and the size, while there is room, the
address it gives is one C allows (`Guarantee`), among the objects that are live. It says nothing
of the dead ones, so it does not rule out reuse. -/
def Ok (E : Env) (P : Placement) : Prop :=
  ∀ m n, Room E m n → Guarantee E m n (P m n)

/-- `P` meets what C guarantees for a stack object, whatever the heap holds: every stack allocation
that keeps `Mem.stackUse` within `E.stack` gets an address C allows (`Guarantee`), in every memory
with room, whatever its objects are (a heap's included) and wherever they lie. As for `Ok`, it
says nothing of the dead objects, so a frame may take the address of one that returned. -/
def StackOk (E : Env) (P : Placement) : Prop :=
  ∀ m n, Mem.stackUse m + Mem.reserve n ≤ E.stack → Room E m n → Guarantee E m n (P m n)

end Placement

/-! ## Integer arithmetic -/

/-- Least and greatest completions of each possible sign. Only the sign and the bits in
the mask constrain a completion, so the remaining bits can all be zero or all be one. -/
def Bits.endpoints {w : Nat} (a : Bits w) : List (BitVec w) :=
  let lo := a.val &&& a.mask
  let hi := a.val ||| ~~~a.mask
  let sign := BitVec.intMin w
  if a.mask.msb then [lo, hi]
  else [lo, hi &&& ~~~sign, lo ||| sign, hi]

/-- For fixed signs, sums and differences can overflow on at most one signed boundary.
Products have fixed sign and monotone magnitude. Hence each check has a safe completion
iff it has a safe pair of endpoints. This also works with both flags together. For addition
two negatives always wrap unsigned, for subtraction like signs always fit signed, and a
negative factor times an unsigned factor ≥ 2 always wraps unsigned. The remaining cases
are monotone in the same direction or have at most one active constraint. -/
def forcedOverflow {w : Nat} (op : String) (nsw nuw : Bool)
    (signed unsigned : BitVec w → BitVec w → Bool) (a b : Bits w) : M (Bits w) := do
  let forced := fun f => a.endpoints.all fun x => b.endpoints.all (f x)
  if nsw && forced signed then ub s!"{op} nsw overflow"
  else if nuw && forced unsigned then ub s!"{op} nuw overflow"
  else if nsw && nuw && forced (fun x y => signed x y || unsigned x y) then
    ub s!"{op} nsw/nuw overflow"
  else pure (Bits.undef 0)

/-- `add` with its `nsw`/`nuw` flags. Undefined inputs give an undefined result unless
the defined bits already force overflow. -/
def add {w : Nat} (nsw nuw : Bool) (a b : Bits w) : M (Bits w) := do
  if a.mask = BitVec.allOnes _ ∧ b.mask = BitVec.allOnes _ then
    if nsw ∧ BitVec.saddOverflow a.val b.val then ub "add nsw overflow"
    else if nuw ∧ BitVec.uaddOverflow a.val b.val then ub "add nuw overflow"
    else pure (Bits.ofBitVec (a.val + b.val))
  else forcedOverflow "add" nsw nuw BitVec.saddOverflow BitVec.uaddOverflow a b

/-- `sub` with its `nsw`/`nuw` flags. The difference of two `ptrtoint`s needs both pointers in
one object (C11 6.5.6p9) and is a plain integer. -/
def sub {w : Nat} (nsw nuw : Bool) (a b : Bits w) : M (Bits w) := do
  match a.tag, b.tag with
  | .none, _ | _, .none => pure ()
  | .addr x, .addr y =>
    if x ≠ y then ub "difference of pointers into different objects (C11 6.5.6p9)"
    else pure ()
  | _, _ => ub "difference involving a null pointer (C11 6.5.6p9)"
  if a.mask = BitVec.allOnes _ ∧ b.mask = BitVec.allOnes _ then
    if nsw ∧ BitVec.ssubOverflow a.val b.val then ub "sub nsw overflow"
    else if nuw ∧ BitVec.usubOverflow a.val b.val then ub "sub nuw overflow"
    else pure (Bits.ofBitVec (a.val - b.val))
  else forcedOverflow "sub" nsw nuw BitVec.ssubOverflow BitVec.usubOverflow a b

/-- `mul` with its `nsw`/`nuw` flags. -/
def mul {w : Nat} (nsw nuw : Bool) (a b : Bits w) : M (Bits w) := do
  if a.mask = BitVec.allOnes _ ∧ b.mask = BitVec.allOnes _ then
    if nsw ∧ BitVec.smulOverflow a.val b.val then ub "mul nsw overflow"
    else if nuw ∧ BitVec.umulOverflow a.val b.val then ub "mul nuw overflow"
    else pure (Bits.ofBitVec (a.val * b.val))
  else forcedOverflow "mul" nsw nuw BitVec.smulOverflow BitVec.umulOverflow a b

/-- `shl` with its `nsw`/`nuw` flags: the amount must be fully defined, and a shift by `w` or more
is UB, and so is shifting out a bit that differs from the result's sign (`nsw`) or any set bit
(`nuw`). The mask is shifted with the value; the bits shifted in are defined zeros. -/
def shl {w : Nat} (nsw nuw : Bool) (a b : Bits w) : M (Bits w) := do
  let n ← b.defd "a shift amount"
  if w ≤ n.toNat then ub "shl by the width or more"
  else if a.mask = BitVec.allOnes _ then
    let r := a.val <<< n.toNat
    if nsw ∧ r.sshiftRight n.toNat ≠ a.val then ub "shl nsw overflow"
    else if nuw ∧ r >>> n.toNat ≠ a.val then ub "shl nuw overflow"
    else pure (Bits.ofBitVec r)
  else
    -- For nsw, the n discarded bits and the new sign bit must agree. For nuw, the
    -- discarded bits must be zero. With both flags and n > 0 the new sign must be zero too.
    let top := BitVec.allOnes w <<< (w - n.toNat)
    let signs := top ||| (BitVec.intMin w >>> n.toNat)
    let ones := a.val &&& a.mask
    let zeros := ~~~a.val &&& a.mask
    if nsw ∧ ones &&& signs ≠ 0 ∧ zeros &&& signs ≠ 0 then ub "shl nsw overflow"
    if nuw ∧ ones &&& top ≠ 0 then ub "shl nuw overflow"
    if nsw ∧ nuw ∧ n ≠ 0 ∧ ones &&& signs ≠ 0 then ub "shl nsw/nuw overflow"
    let d := (a.mask <<< n.toNat) ||| ~~~(BitVec.allOnes w <<< n.toNat)
    pure ⟨(a.val <<< n.toNat) &&& d, d, .none⟩

/-- `lshr`; the amount must be fully defined, and a shift by `w` or more is UB. The mask is
shifted with the value; the bits shifted in are defined zeros. -/
def lshr {w : Nat} (a b : Bits w) : M (Bits w) := do
  let n ← b.defd "a shift amount"
  if w ≤ n.toNat then ub "lshr by the width or more"
  else if a.mask = BitVec.allOnes _ then pure (Bits.ofBitVec (a.val >>> n.toNat))
  else
    let d := (a.mask >>> n.toNat) ||| ~~~(BitVec.allOnes w >>> n.toNat)
    pure ⟨(a.val >>> n.toNat) &&& d, d, .none⟩

/-- `ashr`; the amount must be fully defined, and a shift by `w` or more is UB. The mask is
shifted with the value, so the bits shifted in are defined iff the sign bit is. -/
def ashr {w : Nat} (a b : Bits w) : M (Bits w) := do
  let n ← b.defd "a shift amount"
  if w ≤ n.toNat then ub "ashr by the width or more"
  else if a.mask = BitVec.allOnes _ then pure (Bits.ofBitVec (a.val.sshiftRight n.toNat))
  else
    let d := a.mask.sshiftRight n.toNat
    pure ⟨a.val.sshiftRight n.toNat &&& d, d, .none⟩

/-- `udiv`; the divisor must be fully defined, and division by zero is UB. -/
def udiv {w : Nat} (a b : Bits w) : M (Bits w) := do
  let d ← b.defd "a divisor"
  if d = 0 then ub "udiv by zero"
  else pure (Bits.mixed (a.mask = BitVec.allOnes _) (a.val / d))

/-- `urem`; the divisor must be fully defined, and division by zero is UB. -/
def urem {w : Nat} (a b : Bits w) : M (Bits w) := do
  let d ← b.defd "a divisor"
  if d = 0 then ub "urem by zero"
  else pure (Bits.mixed (a.mask = BitVec.allOnes _) (a.val % d))

/-- `sdiv`, rounding toward zero; the divisor must be fully defined; division by zero and
`INT_MIN / -1` are UB. -/
def sdiv {w : Nat} (a b : Bits w) : M (Bits w) := do
  let d ← b.defd "a divisor"
  if d = 0 then ub "sdiv by zero"
  else if a.mask = BitVec.allOnes _ ∧ a.val = BitVec.intMin w ∧ d = -1 then ub "sdiv overflow"
  else pure (Bits.mixed (a.mask = BitVec.allOnes _) (a.val.sdiv d))

/-- `srem`, with the dividend's sign; the divisor must be fully defined; division by zero and
`INT_MIN % -1` are UB. -/
def srem {w : Nat} (a b : Bits w) : M (Bits w) := do
  let d ← b.defd "a divisor"
  if d = 0 then ub "srem by zero"
  else if a.mask = BitVec.allOnes _ ∧ a.val = BitVec.intMin w ∧ d = -1 then ub "srem overflow"
  else pure (Bits.mixed (a.mask = BitVec.allOnes _) (a.val.srem d))

/-! ## Floating point in the verbose-printing paths

Keep the representation in `Bits` for bitcasts. Arithmetic and numeric conversions mix
all the bits. Only a fully defined result uses Lean's floating-point computation. -/

/-- A `float` constant. -/
def Bits.ofFloat32 (x : Float32) : Bits 32 := ofBitVec x.toBits.toBitVec

/-- A `double` constant. -/
def Bits.ofFloat (x : Float) : Bits 64 := ofBitVec x.toBits.toBitVec

/-- `sitofp` to `float`. -/
def sitofp32 {w : Nat} (a : Bits w) : Bits 32 :=
  if a.full then Bits.ofFloat32 (Float32.ofInt a.val.toInt) else Bits.undef 0

/-- `uitofp` to `float`. -/
def uitofp32 {w : Nat} (a : Bits w) : Bits 32 :=
  if a.full then Bits.ofFloat32 (Float32.ofNat a.val.toNat) else Bits.undef 0

/-- `sitofp` to `double`. -/
def sitofp64 {w : Nat} (a : Bits w) : Bits 64 :=
  if a.full then Bits.ofFloat (Float.ofInt a.val.toInt) else Bits.undef 0

/-- `uitofp` to `double`. -/
def uitofp64 {w : Nat} (a : Bits w) : Bits 64 :=
  if a.full then Bits.ofFloat (Float.ofNat a.val.toNat) else Bits.undef 0

/-- `fpext` from `float` to `double`. -/
def fpext (a : Bits 32) : Bits 64 :=
  if a.full then Bits.ofFloat (Float32.ofBits ⟨a.val⟩).toFloat else Bits.undef 0

/-- `fptrunc` from `double` to `float`. -/
def fptrunc (a : Bits 64) : Bits 32 :=
  if a.full then Bits.ofFloat32 (Float.ofBits ⟨a.val⟩).toFloat32 else Bits.undef 0

/-- Binary `float` arithmetic. The divisor must be defined even if the dividend is not. -/
def fp32 (div : Bool) (op : Float32 → Float32 → Float32) (a b : Bits 32) : M (Bits 32) := do
  if div && !b.full then ub "undefined bit in a divisor"
  if a.full && b.full then
    pure (Bits.ofFloat32 (op (Float32.ofBits ⟨a.val⟩) (Float32.ofBits ⟨b.val⟩)))
  else pure (Bits.undef 0)

/-- Binary `double` arithmetic with the same mask rule as `fp32`. -/
def fp64 (div : Bool) (op : Float → Float → Float) (a b : Bits 64) : M (Bits 64) := do
  if div && !b.full then ub "undefined bit in a divisor"
  if a.full && b.full then
    pure (Bits.ofFloat (op (Float.ofBits ⟨a.val⟩) (Float.ofBits ⟨b.val⟩)))
  else pure (Bits.undef 0)

/-! ## Calls -/

/-- An integer argument or result of width `w`. -/
def Val.asInt (w : Nat) : Val → M (Bits w)
  | .int w' v => if h : w' = w then pure (h ▸ v) else ub "call: integer of the wrong width"
  | _ => ub "call: expected an integer"

/-- A pointer argument or result. -/
def Val.asPtr : Val → M Ptr
  | .ptr p => pure p
  | _ => ub "call: expected a pointer"

/-- A `float` argument or result. -/
def Val.asF32 : Val → M (Bits 32)
  | .f32 x => pure x
  | _ => ub "call: expected a float"

/-- A `double` argument or result. -/
def Val.asF64 : Val → M (Bits 64)
  | .f64 x => pure x
  | _ => ub "call: expected a double"

/-- An `i1` as a `Val`. -/
def Val.ofBool (b : Bool) : Val := .int 1 (Bits.ofBool b)

/-- A value that leaves the library (`what` says where it goes): UB if a number has an undefined
bit, or a pointer is one that may only be copied (into a dead object, without provenance,
invalid). -/
def Val.check (what : String) : Val → M Unit
  | .int _ b | .f32 b | .f64 b =>
    if b.mask = BitVec.allOnes _ then pure () else ub s!"undefined bit in {what}"
  | .ptr p => usable p s!"use in {what}"
  | _ => pure ()

/-- An argument of an external function (`f`). -/
def Val.checkArg (f : String) (v : Val) : M Unit := v.check s!"an argument of external function {f}"

/-- External calls require defined arguments and usable pointers (C11 6.2.4p2,
stricter than C for undefined bits even if the callee ignores them). -/
def callExt (E : Env) (f : String) (args : List Val) : M Val := do
  args.forM (Val.checkArg f)
  E.call f args

/-- A call through a function pointer (`bzalloc`, `bzfree`: code outside the library): `p` must be
a function pointer (C11 6.5.2.2p1). Check arguments as for an external call. -/
def callInd (E : Env) (p : Ptr) (args : List Val) : M Val :=
  match p with
  | .fn f => callExt E f args
  | .null => ub "call through the null pointer"
  | .noprov => ub "call through a pointer without provenance (inttoptr)"
  | .invalid => ub "call through an invalid pointer (changed in place)"
  | _ => ub "call through a pointer that is no function's"

/-- Bytes handed back to code outside the library (the output of a public function): UB unless every
bit of the `n` bytes at `p` is defined. -/
def handBack (p : Ptr) (n : Nat) : M Unit := do
  let (_, o, obj) ← access p n 1
  if (readBytes obj.bytes o n).all (fun b => match b with
      | .val _ | .address .. => true
      | _ => false) then
    pure ()
  else ub "an undefined bit in bytes handed back to code outside the library"

/-- Values leaving the library must be defined, including pointer lifetime (C11 6.2.4p2). -/
def handBackVal (v : Val) : M Unit := v.check "the value returned to code outside the library"

end Bzip2.Bridge

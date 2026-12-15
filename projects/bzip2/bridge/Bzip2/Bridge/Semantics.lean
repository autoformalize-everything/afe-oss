/-!
# The C bridge: a semantics for lifted LLVM IR

`tools/lift_llvm.py` translates each function of the cleaned LLVM IR Clang emits for bzip2's
library (`clang -O0 -Xclang -disable-O0-optnone`, then
`opt -passes=mem2reg,instnamer,simplifycfg`) into Lean against the definitions here: one
inductive `Label` of the function's basic blocks (each constructor carries the block's phi
values and the values live into it), one non-recursive definition per block returning the next
`Step`, and `Step.run`, which runs blocks until one returns, spending one unit of fuel per block.

## Values

`iN` is `BitVec N` (`i1` is `Bool`), every pointer type is `Ptr`, `float` is `Float32` and
`double` is `Float`. Values that cross a call are `Val`s.

## Memory

A byte-addressed block model, after CompCert's:
* the memory is an array of `Obj`s (allocated objects): globals, stack slots (`alloca`) and heap
  blocks (`malloc`); each is an array of `Byte`s, with a kind, a liveness flag and a write flag;
* a pointer (`Ptr.mem b o`) is an object and a byte offset; `Ptr.null` is null and `Ptr.fn f` the
  address of function `f`;
* a byte is a value byte, the `i`-th byte of a stored pointer (`Byte.frag`), or `undef`;
* a new object's bytes (`alloca`, `Libc.malloc`) are indeterminate in C: here they are
  `E.junk`'s, arbitrary values a theorem must hold for. (`fallbackSort` reads such a byte,
  harmlessly; see `bridge/README.md`.)
* integers are stored little-endian (x86-64), pointers as their eight fragments.

Every access checks that its object is live, that the bytes lie inside it, and that the offset is
a multiple of the access's `align` (objects are assumed aligned to 16). A load must find the
bytes of one integer (`load`) or the eight fragments of one pointer (`loadPtr`).

## Undefined behaviour

Stops the run (`Stop.ub`), with a message saying which:
* an access outside a live object, misaligned, through null or a function pointer, a store to a
  constant;
* a load of `undef` bytes or of bytes of the other kind (an integer load of a pointer's bytes);
  LLVM gives such loads a value (`undef`, or an integer for a pointer's bytes), C mostly does
  not; treating them as UB is stricter;
* `getelementptr inbounds` with the base or a partial sum outside the object (one past the end
  is allowed);
* signed or unsigned overflow of an `nsw`/`nuw` operation, a shift by the width or more,
  division by zero, `INT_MIN / -1`;
* `unreachable`, a call through a pointer that is not a function's, a call with values of the
  wrong types.

LLVM makes several of these poison rather than immediate UB; treating poison as UB where it
arises is stricter, so a run that has no UB here has none in LLVM.

## Calls

A call goes through the `Env`: `E.call f args`, for library and external functions alike, so a
caller's proof can assume its callees' proved specs (L3) instead of their code. `Library.link`
builds the `Env` in which the library's functions call each other's lifted code, with fuel.
External functions (`malloc`, `free`, `fprintf`, `fwrite`, ...) are whatever the `Env` says: a
theorem about a function that calls one holds for every behaviour of it that its hypotheses
allow. `Libc` gives `malloc`, `free` and `exit` a meaning. Intrinsics (`llvm.memset`) are
defined here.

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
  deriving Repr, DecidableEq, Inhabited

/-- A pointer value. -/
inductive Ptr where
  /-- The null pointer. -/
  | null
  /-- Byte `off` of object `blk`. -/
  | mem (blk : Nat) (off : Int)
  /-- The address of the function named `name`. -/
  | fn (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- One byte of memory. -/
inductive Byte where
  /-- Never written (or written as `undef`). -/
  | undef
  /-- A byte of an integer. -/
  | val (v : BitVec 8)
  /-- Byte `i` (`0 ≤ i < 8`) of the stored pointer `p`. -/
  | frag (p : Ptr) (i : Nat)
  deriving Repr, DecidableEq, Inhabited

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
  deriving Repr, DecidableEq, Inhabited

/-- The memory: the objects, by number. -/
abbrev Mem := Array Obj

/-- The lifted code's monad: memory as state; a run stops with `Stop`. -/
abbrev M := StateT Mem (Except Stop)

/-- Stop with undefined behaviour. -/
def ub {α : Type} (what : String) : M α := throw (.ub what)

/-- A value passed to or returned from a call. -/
inductive Val where
  | int (w : Nat) (v : BitVec w)
  | ptr (p : Ptr)
  | f32 (x : Float32)
  | f64 (x : Float)
  /-- What a `void` function returns. -/
  | void
  deriving Inhabited

/-- What the lifted code needs from outside itself. -/
structure Env where
  /-- The address of each global variable, by name (`file:name` for a file's private ones). -/
  glob : String → Ptr
  /-- Call a function by name with arguments: library functions and external ones alike. -/
  call : String → List Val → M Val
  /-- The address of each object, for `ptrtoint`. -/
  addr : Nat → BitVec 64
  /-- The value an `undef` operand takes, of each width. -/
  arb : (w : Nat) → BitVec w
  /-- The bytes a new stack object starts with: byte `i` of object `b` (C leaves them
  indeterminate; a theorem holds for every choice). -/
  junk : Nat → Nat → BitVec 8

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

/-- The little-endian bytes of `v` (`w` a multiple of 8). -/
def encode (w : Nat) (v : BitVec w) : List Byte :=
  (List.range (w / 8)).map fun i => .val (v.extractLsb' (8 * i) 8)

/-- The unsigned value of little-endian integer bytes, if they all are. -/
def decodeNat : List Byte → Option Nat
  | [] => some 0
  | .val b :: rest => (decodeNat rest).map fun n => b.toNat + 256 * n
  | _ :: _ => none

/-- The integer of width `w` that little-endian bytes hold, if they hold one. -/
def decode (w : Nat) (bs : List Byte) : Option (BitVec w) := (decodeNat bs).map (BitVec.ofNat w)

/-- The eight bytes of a stored pointer. -/
def encodePtr (p : Ptr) : List Byte := (List.range 8).map (Byte.frag p)

/-- The pointer eight bytes hold, if they are its fragments in order. -/
def decodePtr : List Byte → Option Ptr
  | [.frag p 0, .frag p1 1, .frag p2 2, .frag p3 3, .frag p4 4, .frag p5 5, .frag p6 6,
     .frag p7 7] =>
    if p1 = p ∧ p2 = p ∧ p3 = p ∧ p4 = p ∧ p5 = p ∧ p6 = p ∧ p7 = p then some p else none
  | _ => none

/-- The object `p` points into and the offset, for an access of `n` bytes aligned to `align`:
UB unless the object is live and holds all `n` bytes, and the offset is aligned. -/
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

/-- `load iN, iN* p, align a` (`N` a multiple of 8). -/
def load (w : Nat) (p : Ptr) (align : Nat) : M (BitVec w) := do
  let (_, o, obj) ← access p (w / 8) align
  match decode w (readBytes obj.bytes o (w / 8)) with
  | some v => pure v
  | none => ub "load of bytes that are not an integer's (uninitialized, or a pointer's)"

/-- `load T*, T** p, align a`. -/
def loadPtr (p : Ptr) (align : Nat) : M Ptr := do
  let (_, o, obj) ← access p 8 align
  match decodePtr (readBytes obj.bytes o 8) with
  | some q => pure q
  | none => ub "pointer load of bytes that are not a pointer's"

/-- Write `bs` at `p`, checked as an access of `bs.length` bytes aligned to `align`. (Through
`Array.modify`, so that a run by `#eval` updates the object in place.) -/
def storeBytes (bs : List Byte) (p : Ptr) (align : Nat) : M Unit := do
  let (b, o, obj) ← access p bs.length align
  if obj.writable then
    modify fun m => m.modify b fun obj => { obj with bytes := writeBytes obj.bytes o bs }
  else ub "store to a constant"

/-- `store iN v, iN* p, align a` (`N` a multiple of 8). -/
def store {w : Nat} (v : BitVec w) (p : Ptr) (align : Nat) : M Unit :=
  storeBytes (encode w v) p align

/-- `store T* q, T** p, align a`. -/
def storePtr (q p : Ptr) (align : Nat) : M Unit := storeBytes (encodePtr q) p align

/-- Whether `o` and each partial sum of `ds` added to it lie in `[0, n]`. -/
def inbounds (n : Nat) (o : Int) : List Int → Bool
  | [] => 0 ≤ o ∧ o ≤ n
  | d :: ds => 0 ≤ o ∧ o ≤ n ∧ inbounds n (o + d) ds

/-- `getelementptr inbounds`: `ds` are the byte offsets its indices add, in order (the lifter
computes them from the types). UB unless the base and every partial sum lie within a live
object or one past its end. -/
def gep (p : Ptr) (ds : List Int) : M Ptr := do
  match p with
  | .mem b o =>
    match (← get)[b]? with
    | none => ub "getelementptr on a pointer to no object"
    | some obj =>
      if obj.live ∧ inbounds obj.bytes.size o ds then pure (.mem b (o + ds.sum))
      else ub "getelementptr inbounds out of bounds"
  | _ => ub "getelementptr inbounds on null or a function pointer"

/-- `alloca`: a fresh stack object of `n` bytes, whose values are `E.junk`'s. -/
def alloca (E : Env) (n : Nat) : M Ptr := do
  let m ← get
  set (m.push { bytes := Array.ofFn (n := n) fun i => .val (E.junk m.size i), kind := .stack })
  pure (.mem m.size 0)

/-- Kill the stack objects numbered `n` or more. -/
def killStack (n : Nat) (m : Mem) : Mem :=
  m.mapIdx fun i o => if n ≤ i ∧ o.kind = .stack then { o with live := false } else o

/-- Run a function body that has `alloca`s: its stack objects die when it returns. -/
def frame {α : Type} (x : M α) : M α := do
  let n := (← get).size
  let r ← x
  modify (killStack n)
  pure r

/-- `llvm.memset`: `n` copies of the byte `v` from `p`. -/
def memset (p : Ptr) (v : BitVec 8) (n : BitVec 64) : M Unit :=
  storeBytes (List.replicate n.toNat (.val v)) p 1

/-- `ptrtoint`: the address of `p` (`E.addr` of its object, plus the offset), as `w` bits. -/
def ptrtoint (E : Env) (w : Nat) (p : Ptr) : M (BitVec w) :=
  match p with
  | .null => pure 0
  | .mem b o => pure ((E.addr b + BitVec.ofInt 64 o).setWidth w)
  | .fn _ => ub "ptrtoint of a function pointer"

/-! ## Integer arithmetic -/

/-- `add` with its `nsw`/`nuw` flags. -/
def add {w : Nat} (nsw nuw : Bool) (a b : BitVec w) : M (BitVec w) :=
  if nsw ∧ BitVec.saddOverflow a b then ub "add nsw overflow"
  else if nuw ∧ BitVec.uaddOverflow a b then ub "add nuw overflow"
  else pure (a + b)

/-- `sub` with its `nsw`/`nuw` flags. -/
def sub {w : Nat} (nsw nuw : Bool) (a b : BitVec w) : M (BitVec w) :=
  if nsw ∧ BitVec.ssubOverflow a b then ub "sub nsw overflow"
  else if nuw ∧ BitVec.usubOverflow a b then ub "sub nuw overflow"
  else pure (a - b)

/-- `mul` with its `nsw`/`nuw` flags. -/
def mul {w : Nat} (nsw nuw : Bool) (a b : BitVec w) : M (BitVec w) :=
  if nsw ∧ BitVec.smulOverflow a b then ub "mul nsw overflow"
  else if nuw ∧ BitVec.umulOverflow a b then ub "mul nuw overflow"
  else pure (a * b)

/-- `shl` with its `nsw`/`nuw` flags: a shift by `w` or more is UB, and so is shifting out a
bit that differs from the result's sign (`nsw`) or any set bit (`nuw`). -/
def shl {w : Nat} (nsw nuw : Bool) (a b : BitVec w) : M (BitVec w) :=
  if w ≤ b.toNat then ub "shl by the width or more"
  else
    let r := a <<< b.toNat
    if nsw ∧ r.sshiftRight b.toNat ≠ a then ub "shl nsw overflow"
    else if nuw ∧ r >>> b.toNat ≠ a then ub "shl nuw overflow"
    else pure r

/-- `lshr`; a shift by `w` or more is UB. -/
def lshr {w : Nat} (a b : BitVec w) : M (BitVec w) :=
  if w ≤ b.toNat then ub "lshr by the width or more" else pure (a >>> b.toNat)

/-- `ashr`; a shift by `w` or more is UB. -/
def ashr {w : Nat} (a b : BitVec w) : M (BitVec w) :=
  if w ≤ b.toNat then ub "ashr by the width or more" else pure (a.sshiftRight b.toNat)

/-- `udiv`; division by zero is UB. -/
def udiv {w : Nat} (a b : BitVec w) : M (BitVec w) :=
  if b = 0 then ub "udiv by zero" else pure (a / b)

/-- `urem`; division by zero is UB. -/
def urem {w : Nat} (a b : BitVec w) : M (BitVec w) :=
  if b = 0 then ub "urem by zero" else pure (a % b)

/-- `sdiv`, rounding toward zero; division by zero and `INT_MIN / -1` are UB. -/
def sdiv {w : Nat} (a b : BitVec w) : M (BitVec w) :=
  if b = 0 then ub "sdiv by zero"
  else if a = BitVec.intMin w ∧ b = -1 then ub "sdiv overflow"
  else pure (a.sdiv b)

/-- `srem`, with the dividend's sign; division by zero and `INT_MIN % -1` are UB. -/
def srem {w : Nat} (a b : BitVec w) : M (BitVec w) :=
  if b = 0 then ub "srem by zero"
  else if a = BitVec.intMin w ∧ b = -1 then ub "srem overflow"
  else pure (a.srem b)

/-! ## Calls -/

/-- An integer argument or result of width `w`. -/
def Val.asInt (w : Nat) : Val → M (BitVec w)
  | .int w' v => if h : w' = w then pure (h ▸ v) else ub "call: integer of the wrong width"
  | _ => ub "call: expected an integer"

/-- A pointer argument or result. -/
def Val.asPtr : Val → M Ptr
  | .ptr p => pure p
  | _ => ub "call: expected a pointer"

/-- An `i1` argument or result. -/
def Val.asBool : Val → M Bool
  | .int 1 v => pure (v == 1)
  | _ => ub "call: expected an i1"

/-- A `float` argument or result. -/
def Val.asF32 : Val → M Float32
  | .f32 x => pure x
  | _ => ub "call: expected a float"

/-- A `double` argument or result. -/
def Val.asF64 : Val → M Float
  | .f64 x => pure x
  | _ => ub "call: expected a double"

/-- An `i1` as a `Val`. -/
def Val.ofBool (b : Bool) : Val := .int 1 (BitVec.ofBool b)

/-- A call through a function pointer: the function `p` is the address of, through `E`. -/
def callInd (E : Env) (p : Ptr) (args : List Val) : M Val :=
  match p with
  | .fn f => E.call f args
  | _ => ub "call through a pointer that is no function's"

end Bzip2.Bridge

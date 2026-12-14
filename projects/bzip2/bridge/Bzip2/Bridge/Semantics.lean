/-!
# The C bridge: a small semantics for lifted LLVM IR

`tools/lift_llvm.py` translates a function of the cleaned LLVM IR Clang emits for a C file
(`clang -O0 -Xclang -disable-O0-optnone`, then `opt -passes=mem2reg,instnamer,simplifycfg`)
into Lean, one function per basic block, written against the definitions here.

* **Values** are `BitVec w` for `iw`, and `Ptr` for pointers.
* **Memory** is a list of disjoint typed regions (`Region`): one per object the caller passes
  in, each an array of `bits`-wide elements, kept as `Nat`s below `2 ^ bits`. A pointer is a
  region and an element index. This is the C object model for arrays of one element type, which
  is what the lifted functions use; a load or store whose width differs from its region's is
  reported as unsupported, not given a meaning.
* **Undefined behaviour** stops the run (`Stop.ub`): a load, store or `getelementptr inbounds`
  outside its region (one past the end is allowed for the pointer, not for an access), signed
  or unsigned overflow of an `nsw`/`nuw` operation, a shift by the width or more. LLVM makes
  some of these poison rather than immediate UB; treating poison as UB where it arises is
  stricter, so a proof that a run has no UB here holds for LLVM too.
* **Termination** is by fuel: every block call spends one unit, and a run that exhausts it
  stops with `Stop.fuel`. A refinement theorem says that with enough fuel the run returns the
  oracle's result; that excludes both UB and non-termination on its inputs.
-/

namespace Bzip2.Bridge

/-- Why a run stopped without a result. -/
inductive Stop where
  /-- Undefined behaviour, or an operation outside the modelled subset; the string says which. -/
  | ub (what : String)
  /-- The fuel ran out. -/
  | fuel
  deriving Repr, DecidableEq

/-- One object of memory: an array of `bits`-wide elements, as their unsigned values. -/
structure Region where
  /-- The element width, in bits. -/
  bits : Nat
  /-- The elements, each below `2 ^ bits`. -/
  data : Array Nat
  deriving Repr, DecidableEq

/-- A pointer: a region, and an element index into it. -/
structure Ptr where
  /-- The region, an index into `Mem`. -/
  blk : Nat
  /-- The element index (C's pointer arithmetic is in elements of the pointee type). -/
  idx : Int
  deriving Repr, DecidableEq

/-- The memory: the regions, by index. -/
abbrev Mem := Array Region

/-- The lifted code's monad: memory as state; a run stops with `Stop`. -/
abbrev M := StateT Mem (Except Stop)

/-- Stop with undefined behaviour. -/
def ub {α : Type} (what : String) : M α := throw (.ub what)

/-- The region `p` points into, if its width is `bits`. -/
def region (bits : Nat) (p : Ptr) : M Region := do
  let m ← get
  match m[p.blk]? with
  | none => ub "pointer to no region"
  | some r => if r.bits = bits then pure r else ub "access width differs from the region's"

/-- `getelementptr inbounds <iN>, <iN>* p, i64 k`: `k` elements further; the result must lie
within the region or one past its end. -/
def gep (bits : Nat) (p : Ptr) (k : BitVec 64) : M Ptr := do
  let r ← region bits p
  let i := p.idx + k.toInt
  if 0 ≤ i ∧ i ≤ r.data.size then pure { p with idx := i } else ub "getelementptr out of bounds"

/-- `load iN, iN* p`. -/
def load (bits : Nat) (p : Ptr) : M (BitVec bits) := do
  let r ← region bits p
  if 0 ≤ p.idx ∧ p.idx < r.data.size then pure (BitVec.ofNat bits r.data[p.idx.toNat]!)
  else ub "load out of bounds"

/-- `store iN v, iN* p`. -/
def store {bits : Nat} (v : BitVec bits) (p : Ptr) : M Unit := do
  let r ← region bits p
  if 0 ≤ p.idx ∧ p.idx < r.data.size then
    modify fun m => m.set! p.blk { r with data := r.data.set! p.idx.toNat v.toNat }
  else ub "store out of bounds"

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

end Bzip2.Bridge

import Bzip2.Bridge.Semantics

/-!
# What a caller may assume of `BZ2_indexIntoF` (`bzlib.c:687-698`)

`BZ2_decompress` reaches `BZ2_indexIntoF(s->tPos, s->cftab)` through `BZ_GET_SMALL`
(`bzlib_private.h:475-479`, used at `decompress.c:557` and `decompress.c:560`). The search reads
`cftab[1]` to `cftab[255]` and returns an index below 256, and it changes no memory.

The result `r` keeps the invariant of the search: `cftab[r] <= indx` unless `r = 0`, and
`indx < cftab[r + 1]` unless `r = 255` (signed). A caller that knows
`cftab[0] <= indx < cftab[256]` therefore has `cftab[r] <= indx < cftab[r + 1]`
(`indexIntoF_of_spec`, `Implies.lean`).
-/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF

open Bzip2.Bridge

/-! ## The preconditions -/

/-- A readable `cftab` at byte offset `off` of object `b`. All 257 slots fit in the object.
Only the interior slots are read, so those slots must hold fully defined 32-bit integers. -/
structure CftabAt (m : Mem) (b off : Nat) (obj : Obj) : Prop where
  object_at : m[b]? = some obj
  live : obj.live = true
  aligned : (off : Int) % 4 = 0
  fits : off + 4 * 257 ≤ obj.bytes.size
  defined_words : ∀ i : Nat, 0 < i → i < 256 →
    ∃ v : BitVec 32, decode 32 (readBytes obj.bytes (off + 4 * i) 4) = some v

/-! ## What the search guarantees -/

/-- `cftab[j] <= indx`, signed, for the table at byte `off` of `obj`: every defined word that
slot `j` holds is at most `indx`. -/
def SlotLe (obj : Obj) (off j : Nat) (indx : BitVec 32) : Prop :=
  ∀ v : BitVec 32, decode 32 (readBytes obj.bytes (off + 4 * j) 4) = some v → v.sle indx = true

/-- `indx < cftab[j]`, signed, in the same sense. -/
def LtSlot (obj : Obj) (off j : Nat) (indx : BitVec 32) : Prop :=
  ∀ v : BitVec 32, decode 32 (readBytes obj.bytes (off + 4 * j) 4) = some v → indx.slt v = true

/-- What a caller may assume of `E.call "BZ2_indexIntoF"`, from a memory with room for the
function's stack objects (`StackRoom E m 0`: it has none): it returns a fully defined `r < 256`,
leaves the memory as it was, and `r` is between the slots the search compared `indx` with. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (indx : BitVec 32) (b off : Nat) (obj : Obj), StackRoom E m 0 → CftabAt m b off obj →
    ∃ r : Nat, r < 256 ∧
      (call [.int 32 (Bits.ofBitVec indx), .ptr (.mem b (off : Int))]).run m =
        .ok (.int 32 (Bits.ofBitVec (BitVec.ofNat 32 r)), m) ∧
      (0 < r → SlotLe obj off r indx) ∧ (r < 255 → LtSlot obj off (r + 1) indx)

end Bzip2.Bridge.Fn.BZ2_indexIntoF

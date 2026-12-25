import Bzip2.Bridge.Semantics

/-!
# What a caller of `default_bzalloc` may assume (`bzlib.c:101-106`)

```c
static
void* default_bzalloc ( void* opaque, Int32 items, Int32 size )
{
   void* v = malloc ( items * size );
   return v;
}
```

`items * size` is a product of two `int`s: it must not overflow (C11 6.5p5; the IR's
`mul nsw`). The product is then converted to `size_t` for `malloc` (the IR's `sext ... to
i64`), so a negative product asks for its value modulo `2 ^ 64`. `opaque` is never used, not
even compared, so nothing is assumed of it. The result is whatever `malloc` returns, with the
memory `malloc` leaves.

`BZ2_bzCompressInit` and `BZ2_bzDecompressInit` install `default_bzalloc` when the caller gave no
allocator (`bzlib.c:165`, `bzlib.c:505`) and call it through `BZALLOC(nnn)` (`bzlib.c:168`,
`bzlib.c:177-179`, `bzlib.c:508`), as `BZ2_decompress` does too, through the same
`strm->bzalloc` (`decompress.c:111`; `decompress.c:212`, `decompress.c:213-215`,
`decompress.c:218`). `BZALLOC(nnn)` is `(strm->bzalloc)(strm->opaque,(nnn),1)`
(`bzlib_private.h:102`): `callInd`, which checks the arguments (`callExt`) before
`E.call "default_bzalloc"` runs.
-/

namespace Bzip2.Bridge.Fn.default_bzalloc

open Bzip2.Bridge

/-- `items * size` as mathematical integers is an `int` (`-2 ^ 31 ≤ items * size < 2 ^ 31`): the
`int` multiplication of `bzlib.c:104` does not overflow (C11 6.5p5). -/
def NoOverflow (items size : BitVec 32) : Prop :=
  -2 ^ 31 ≤ items.toInt * size.toInt ∧ items.toInt * size.toInt < 2 ^ 31

/-- The size `malloc` is asked for: the product, converted to `size_t` (C11 6.3.1.3p2: modulo
`2 ^ 64`). -/
def bytes (items size : BitVec 32) : BitVec 64 := BitVec.ofInt 64 (items.toInt * size.toInt)

/-- `malloc(bytes items size)` returns the pointer `p` and leaves the memory `m'`, from `m`. -/
def Malloc (E : Env) (items size : BitVec 32) (m : Mem) (p : Ptr) (m' : Mem) : Prop :=
  (E.call "malloc" [.int 64 (Bits.ofBitVec (bytes items size))]).run m = .ok (.ptr p, m')

/-- What a caller may assume of `E.call "default_bzalloc"`: for any `opaque` (`op`), and for `items` and
`size` that are fully defined `int`s (any tag) whose product is an `int`, from a memory with room
for the function's stack objects (`StackRoom E m 0`: it has none) in which `malloc` of the product
returns a pointer, the call returns `malloc`'s pointer and memory. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (op : Ptr) (items size : Bits 32) (m : Mem), StackRoom E m 0 →
    items.mask = BitVec.allOnes 32 → size.mask = BitVec.allOnes 32 →
    NoOverflow items.val size.val →
    (∃ p m', Malloc E items.val size.val m p m') →
    ∃ p m', (call [.ptr op, .int 32 items, .int 32 size]).run m = .ok (.ptr p, m') ∧
      Malloc E items.val size.val m p m'

end Bzip2.Bridge.Fn.default_bzalloc

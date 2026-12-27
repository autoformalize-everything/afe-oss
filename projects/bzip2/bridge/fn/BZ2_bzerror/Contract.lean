import fn.BZ2_bzReadOpen.Handle
import fn.BZ2_bzWriteOpen.Handle
import fn.BZ2_bzWriteOpen.Changes

/-!
# `BZ2_bzerror`: what it takes and what it leaves (`bzlib.c:1562-1569`)

* **`Open`** is an open handle in memory, in one of the three states a caller can have it in:
  `ReadAt` (what `ReadRep` says, with its parts named), `CloseAt` (a read handle whose decompressor
  ended with an error, `CloseRep`: the state in which a caller most wants the error's name) and
  `WriteRep`.
* **`NameAt`** is a C string in memory, as the Oracle's `String`. The bytes determine the string.
* **`NameTable`**: the array `bzerrorstrings` (`bzlib.c:1542-1559`) and its strings are in memory.
  `NameTable.of_globals` (`Memory.lean`) gets it from the initializers that Clang emitted.
* `Pre` is what a call assumes, and `Post` what it leaves, for the Oracle's reply.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib BytesAt)
open Bzip2.Oracle.Stdio (Handle Writer Reply errorStrings)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Ghost)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (ReadAt CloseAt Mine codeBits)
open Bzip2.Bridge.Fn.BZ2_bzWriteOpen (WriteRep IntAt objects)

/-! ## The handle -/

/-- An open handle, with the names its representation in memory needs. -/
inductive Open where
  /-- A read handle that can be read from (`ReadRep`). -/
  | read (hb : Nat) (f : Ptr) (v : BitVec 32) (Y : BZ2_decompress.Layout) (g : Ghost) (s : OState)
  /-- A read handle after an error of the decompressor, which can only be closed (`CloseRep`). -/
  | failed (hb : Nat) (f : Ptr) (Y : BZ2_decompress.Layout) (s : OState)
  /-- A write handle (`WriteRep`). -/
  | write (L : BZ2_compressBlock.Layout) (f : Ptr) (w : Writer)

namespace Open

/-- The object of the `bzFile`. -/
def block : Open → Nat
  | .read hb .. => hb
  | .failed hb .. => hb
  | .write L .. => L.stream.block

/-- The pointer the caller holds: the base of the `bzFile`. -/
def ptr (o : Open) : Ptr := .mem o.block 0

/-- The memory `m` holds the Oracle's handle `h`. -/
def Rep (E : Env) (Lb : Lib) (h : Handle) (m : Mem) : Open → Prop
  | .read hb f v Y g s => ReadAt Lb hb f v Y g s h m
  | .failed hb f Y s => h.strm = .decompress s ∧ CloseAt Lb hb f Y s.parser h.file h.lastErr m
  | .write L f w => WriteRep E Lb L f h w m

/-- The bytes that belong to the handle. (For a write handle, the CRC table that its state points to
is among them.) -/
def Bytes : Open → Nat → Nat → Prop
  | .read hb _ _ Y _ s => Mine hb Y s.parser
  | .failed hb _ Y s => Mine hb Y s.parser
  | .write L .. => fun b _ => b ∈ objects L

end Open

/-- No byte of `*err` is the handle's or the C library's. -/
def Apart (Lb : Lib) (o : Open) (err : Address) (m : Mem) : Prop :=
  ∀ k, err.offset ≤ k → k < err.offset + 4 →
    ¬ o.Bytes err.block k ∧ ¬ Lb.Own m err.block k

/-! ## The names -/

/-- The `String` of the C string `bs`: a character for each byte. -/
def text (bs : List (BitVec 8)) : String := String.ofList (bs.map fun c => Char.ofNat c.toNat)

/-- `p` points to a C string that reads `s`, in a live, read-only object. -/
def NameAt (m : Mem) (p : Ptr) (s : String) : Prop :=
  ∃ (b o : Nat) (x : Obj) (bs : List (BitVec 8)), p = .mem b (o : Int) ∧ m[b]? = some x ∧
    x.live = true ∧ x.writable = false ∧ BytesAt x o (bs ++ [0]) ∧ (∀ c ∈ bs, c ≠ 0) ∧ s = text bs

/-- `bzerrorstrings` is in place: sixteen pointers, to the names in order. -/
def NameTable (glob : String → Ptr) (m : Mem) : Prop :=
  ∃ (tb tof : Nat) (t : Obj), glob "bzlib.c:bzerrorstrings" = .mem tb (tof : Int) ∧
    m[tb]? = some t ∧ t.live = true ∧ tof % 8 = 0 ∧ tof + 128 ≤ t.bytes.size ∧
    ∀ i < 16, ∃ p, readBytes t.bytes (tof + i * 8) 8 = encodePtr p ∧ NameAt m p errorStrings[i]!

/-! ## Before and after a call -/

/-- **What a call assumes** of the pointers `b` and `err.ptr` (`errnum`), for the handle `h`. -/
structure Pre (E : Env) (Lb : Lib) (b : Ptr) (err : Address) (h : Handle) (m : Mem) : Prop where
  /-- `b` is an open handle, and memory holds `h` there. -/
  handle : ∃ o : Open, b = o.ptr ∧ o.Rep E Lb h m
  /-- `errnum` points to a writable, aligned `int`. What it holds does not matter. -/
  int : IntAt m err
  /-- The table of names is in place. -/
  names : NameTable E.glob m
  /-- The `int` is not in the table, an array that is private to `bzlib.c`. -/
  apart : ∀ tb tof, E.glob "bzlib.c:bzerrorstrings" = .mem tb tof → err.block ≠ tb

/-- **What a call leaves**, for the Oracle's reply `r` to a call with the allocations `alloc`: the
pointer `p` and the memory `m'`. -/
structure Post (E : Env) (Lb : Lib) (b : Ptr) (err : Address) (h : Handle) (alloc : Alloc) (m : Mem)
    (r : Reply String) (p : Ptr) (m' : Mem) : Prop where
  /-- `*errnum` is the reply's code, and those four bytes are all that changes in memory. -/
  code : ∃ c, r.code = some c ∧ At m' err.block err.offset (encode 32 (codeBits c)) ∧
    m' = putBytes m err.block err.offset (encode 32 (codeBits c))
  /-- The pointer is to the reply's string. -/
  name : NameAt m' p r.value
  /-- The table is in place for the next call. -/
  names : NameTable E.glob m'
  /-- `b` is the reply's handle, on the reply's file, in the state it was in, if `*errnum` is not
  part of it or of the C library's memory. -/
  handle : ∃ h', r.handle = some h' ∧ r.file = some h'.file ∧
    ∀ o : Open, b = o.ptr → o.Rep E Lb h m → Apart Lb o err m → o.Rep E Lb h' m'
  /-- Nothing is allocated or freed. -/
  alloc : r.alloc = alloc ∧ m'.size = m.size

end Bzip2.Bridge.Fn.BZ2_bzerror

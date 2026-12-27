import fn.BZ2_bzDecompress.Carry
import fn.BZ2_bzDecompress.HeapArrays
import fn.BZ2_bzBuffToBuffDecompress.Heap
import Bzip2.Bridge.Stdio
import Bzip2.Proofs.StreamInvariance.Resume

/-!
# A read handle in memory

What the read functions of the stdio layer share: how the memory holds a `Handle` of
`Bzip2.Oracle.Stdio` that was opened for reading. The handle is the `bzFile` (`bzlib.c:892-902`,
5104 bytes, the base of a heap object, number `hb`):

| Field | Bytes |
|---|---|
| `handle` | 0 to 7 |
| `buf` | 8 to 5007 |
| `bufN` | 5008 to 5011 |
| `writing` | 5012 |
| `strm` | 5016 to 5095 |
| `lastErr` | 5096 to 5099 |
| `initialisedOk` | 5100 |

In `strm`, `next_in` is at 5016, `avail_in` at 5024, `bzalloc` at 5072, `bzfree` at 5080 and
`opaque` at 5088.

* **`ReadRep`**: a handle on which `BZ2_bzRead` may be called. The memory holds the decompressor's
  state between two calls (`BZ2_bzDecompress.Handle`, the relation of `BZ2_bzDecompress`'s `Spec`),
  the unread input is in `buf` with `next_in` and `avail_in` at it, and the stream pointer in
  `handle` holds the oracle's file.
* **`CloseRep`**: what is still known when the decompressor has ended with an error. It is what
  `BZ2_bzReadClose` needs: `writing`, `initialisedOk`, what `BZ2_bzDecompressEnd` reads
  (`Closeable`), and that each block can be given to `free`. `ReadRep.close` gives it.

`ReadAt` and `CloseAt` are the two with the layout and the decompressor's state named.
`ReadAt.frame` carries a handle over what the caller does elsewhere, and `ReadAt.carry` over what
the C library does to its own objects too (`Carried`, `fn/BZ2_bzDecompress/Carry.lean`).

`ReadIn` is `ReadRep` with a bound on where the handle's bytes are (`Mine`), so that a caller can
tell that its own buffers are apart from the `DState` and the block arrays, which it has no pointer
to. `CloseIn` is the same for `CloseRep`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code maxUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Layout Ghost PState Frame GrowingFrame
  Preserves enc32_length encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Closeable HeapObject HeapBase Distinct Arrays credit
  Object Carried object_s object_d)
open Bzip2.Proofs.StreamInvariance.Resume (ParserOk)

/-- The code as the C stores it in `*bzerror` and `lastErr`. -/
def codeBits (c : Code) : BitVec 32 := BitVec.ofInt 32 c.value

/-- The bytes that belong to a read handle: the `bzFile`, the `DState` and the block arrays. -/
def Mine (hb : Nat) (Y : Layout) (p : PState) : Nat → Nat → Prop := fun b k =>
  b = hb ∨ b = Y.db ∨ Arrays Y p b k

/-- Where the parts of a read handle are, and its allocator: the stream is `bzf->strm`, the
`DState` is the base of an object, and `bzalloc`, `bzfree` and `opaque` were null when
`BZ2_bzDecompressInit` was called (`bzlib.c:1123-1125`), so the blocks are `malloc`'s
(`bzlib.c:505-506`). -/
structure Place (hb : Nat) (Y : Layout) : Prop where
  sb : Y.sb = hb
  s : Y.s = 5016
  d : Y.d = 0
  name : Y.allocName = "default_bzalloc"
  context : Y.context = .null
  heap : ∀ b k, ¬ Y.heap b k
  /-- The allocator returns bases of heap objects. -/
  base : HeapBase Y.owns
  /-- And it may return any. -/
  owns : ∀ b n a, Y.owns b 0 .heap n (some a)

/-- **What `BZ2_bzReadClose` needs** of the read handle `.mem hb 0` on the stream `f`
(`bzlib.c:1146-1160`), for the file `F` and the last code `c`: `p` says which block arrays there
are. It holds of every open read handle, also after an error of the decompressor. -/
structure CloseAt (L : Lib) (hb : Nat) (f : Ptr) (Y : Layout) (p : PState) (F : File) (c : Code)
    (m : Mem) : Prop where
  place : Place hb Y
  /-- The `bzFile` is the base of a live heap object of its size: `free` is defined on it. -/
  object : ∃ o, m[hb]? = some o ∧ o.live = true ∧ o.writable = true ∧ o.kind = .heap ∧
    o.bytes.size = 5104
  /-- `handle`, and the file it holds, which is not closed. -/
  handle : At m hb 0 (encodePtr f)
  file : L.Holds .read f F m
  opened : F.closed = false
  /-- `writing` is `False`. -/
  writing : At m hb 5012 [.val 0]
  lastErr : At m hb 5096 (encode 32 (codeBits c))
  /-- `initialisedOk` is `True`. -/
  initialised : At m hb 5100 [.val 1]
  /-- What `BZ2_bzDecompressEnd` reads, and that the block arrays can be freed. -/
  stream : Closeable Y p m
  /-- `strm.bzfree` and `strm.opaque`. -/
  bzfree : At m hb 5080 (encodePtr (.fn "default_bzfree"))
  opaque_ : At m hb 5088 (encodePtr .null)
  /-- The `DState` is the base of a heap object. -/
  state : HeapObject m Y.db 0 64144
  /-- The `bzFile`, the `DState` and the arrays are different objects. -/
  distinct : Distinct Y p
  /-- None of their bytes is the C library's. -/
  apart : ∀ b k, Mine hb Y p b k → ¬ L.Own m b k

/-- The unread input `u` in `buf`: the `avail_in` bytes at `next_in`, which are among the `bufN`
that were put there. With `avail_in` 0, `next_in` still points into `buf` or just past it. -/
def Unread (hb : Nat) (u : ByteArray) (m : Mem) : Prop :=
  ∃ off n : Nat, off + u.size ≤ n ∧ n ≤ maxUnused ∧
    At m hb 5008 (encode 32 (BitVec.ofNat 32 n)) ∧
    At m hb 5016 (encodePtr (.mem hb ((8 + off : Nat) : Int))) ∧
    At m hb 5024 (encode 32 (BitVec.ofNat 32 u.size)) ∧
    ∀ k < u.size, At m hb (8 + off + k) [.val (u.get! k).toBitVec]

/-- **The memory holds the read handle `h`**, at `.mem hb 0`, on the stream `f`: with the layout
`Y`, the ghost `g` and the decompressor's state `s` named. -/
structure ReadAt (L : Lib) (hb : Nat) (f : Ptr) (v : BitVec 32) (Y : Layout) (g : Ghost)
    (s : OState) (h : Oracle.Stdio.Handle) (m : Mem) : Prop where
  strm : h.strm = .decompress s
  /-- No call of the decompressor has ended with an error. -/
  live : ∀ status, s.stage ≠ .halted status
  close : CloseAt L hb f Y s.parser h.file h.lastErr m
  /-- The memory between two calls of `BZ2_bzDecompress` holds `s`. -/
  stream : BZ2_bzDecompress.Handle Y g s m
  /-- The parser goes on in a state from which it uses all the input it is given, on any data
  (`proofs/Bzip2/Proofs/StreamInvariance/Resume.lean`): it is what makes `BZ2_bzRead` end. -/
  parser : ParserOk s.parser s.parser.pc
  /-- `s->verbosity` is what `BZ2_bzReadOpen` was given. -/
  verbosity : g.verbosity = v
  unread : Unread hb h.unused m
  /-- What bounds `s->currBlockNo` (`CallPre.blocks` of `BZ2_bzDecompress`): `credit` starts at 32
  and goes up by at most 8 for each byte consumed, and all of these were given to
  `BZ2_bzReadOpen` or read from the file. -/
  credit : credit g.currBlockNo s + 8 * h.unused.size ≤ 32 + 8 * (maxUnused + h.file.pos)

/-- **The relation between a reading `Handle` and memory**: the memory `m` holds the handle `h`,
opened with verbosity `v`, at `.mem hb 0`, on the stream pointer `f`. -/
def ReadRep (L : Lib) (hb : Nat) (f : Ptr) (v : BitVec 32) (h : Oracle.Stdio.Handle) (m : Mem) :
    Prop :=
  ∃ Y g s, ReadAt L hb f v Y g s h m

/-- **The relation after a decoding error** (`BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or
`BZ_MEM_ERROR` from the decompressor): only `BZ2_bzReadClose` may be called on the handle. Nothing
is said of the unread input or of the decompressor's other fields. -/
def CloseRep (L : Lib) (hb : Nat) (f : Ptr) (h : Oracle.Stdio.Handle) (m : Mem) : Prop :=
  ∃ Y s, h.strm = .decompress s ∧ CloseAt L hb f Y s.parser h.file h.lastErr m

/-- **`ReadRep`, with the handle's bytes among those of `P`.** -/
def ReadIn (L : Lib) (hb : Nat) (f : Ptr) (v : BitVec 32) (P : Nat → Nat → Prop)
    (h : Oracle.Stdio.Handle) (m : Mem) : Prop :=
  ∃ Y g s, ReadAt L hb f v Y g s h m ∧ ∀ b k, Mine hb Y s.parser b k → P b k

/-- **`CloseRep`, with the handle's bytes among those of `P`.** -/
def CloseIn (L : Lib) (hb : Nat) (f : Ptr) (P : Nat → Nat → Prop) (h : Oracle.Stdio.Handle)
    (m : Mem) : Prop :=
  ∃ Y s, h.strm = .decompress s ∧ CloseAt L hb f Y s.parser h.file h.lastErr m ∧
    ∀ b k, Mine hb Y s.parser b k → P b k

theorem ReadIn.rep {L : Lib} {hb : Nat} {f : Ptr} {v : BitVec 32} {P : Nat → Nat → Prop}
    {h : Oracle.Stdio.Handle} {m : Mem} (r : ReadIn L hb f v P h m) : ReadRep L hb f v h m :=
  let ⟨Y, g, s, a, _⟩ := r
  ⟨Y, g, s, a⟩

theorem CloseIn.rep {L : Lib} {hb : Nat} {f : Ptr} {P : Nat → Nat → Prop}
    {h : Oracle.Stdio.Handle} {m : Mem} (r : CloseIn L hb f P h m) : CloseRep L hb f h m :=
  let ⟨Y, s, e, a, _⟩ := r
  ⟨Y, s, e, a⟩

theorem ReadIn.close {L : Lib} {hb : Nat} {f : Ptr} {v : BitVec 32} {P : Nat → Nat → Prop}
    {h : Oracle.Stdio.Handle} {m : Mem} (r : ReadIn L hb f v P h m) : CloseIn L hb f P h m :=
  let ⟨Y, _, s, a, i⟩ := r
  ⟨Y, s, a.strm, a.close, i⟩

/-- Every read handle can be closed. -/
theorem ReadRep.close {L : Lib} {hb : Nat} {f : Ptr} {v : BitVec 32} {h : Oracle.Stdio.Handle}
    {m : Mem} (r : ReadRep L hb f v h m) : CloseRep L hb f h m :=
  let ⟨Y, _, s, a⟩ := r
  ⟨Y, s, a.strm, a.close⟩

/-- A `CloseAt` handle's block arrays can be given to `free` (`BZ2_bzDecompressEnd`,
`bzlib.c:870-872`). -/
theorem CloseAt.arrays {L : Lib} {hb : Nat} {f : Ptr} {Y : Layout} {p : PState} {F : File}
    {c : Code} {m : Mem} (h : CloseAt L hb f Y p F c m) : BZ2_bzDecompress.HeapArrays Y p m :=
  h.stream.heapArrays h.distinct h.place.base

/-- What `BZ2_bzDecompress` keeps between calls belongs to the handle. -/
theorem mine_of_kept {hb : Nat} {Y : Layout} {p : PState} (pl : Place hb Y) {b k : Nat}
    (h : BZ2_bzDecompress.Kept Y p b k) : Mine hb Y p b k := by
  unfold BZ2_bzDecompress.Kept BZ2_bzDecompress.Held Bytes at h
  unfold Mine Arrays Bytes
  rw [pl.sb] at h
  tauto

/-- An object of the handle: the `bzFile` holds the stream. -/
theorem object_hb {hb : Nat} {Y : Layout} {p : PState} (pl : Place hb Y) : Object Y p hb :=
  pl.sb ▸ object_s

theorem HeapObject.carry {O : Nat → Prop} {W : Nat → Nat → Prop} {m m' : Mem} {b o n : Nat}
    (h : HeapObject m b o n) (C : Carried O W m m') (hb : O b) : HeapObject m' b o n := by
  obtain ⟨z, obj, hx, hl, hw, hk, hs⟩ := h
  obtain ⟨o', h2, l2, w2, k2, s2, _⟩ := C b obj hb hx
  exact ⟨z, o', h2, l2.trans hl, w2.trans hw, k2.trans hk, by omega⟩

theorem HeapObject.frame {W : Nat → Nat → Prop} {m m' : Mem} {b o n : Nat}
    (h : HeapObject m b o n) (F : GrowingFrame W m m') : HeapObject m' b o n := by
  obtain ⟨z, obj, hb, hl, hw, hk, hs⟩ := h
  obtain ⟨o', h2, l2, w2, k2, s2, _⟩ := F.obj b obj hb
  exact ⟨z, o', h2, l2.trans hl, w2.trans hw, k2.trans hk, by omega⟩

section frame

variable {L : Lib} {hb : Nat} {f : Ptr} {W : Nat → Nat → Prop} {m m' : Mem}

/-- **A handle that can be closed, over what is done elsewhere**: stores and allocations apart
from its bytes, and calls of the C library that leave the file `F'` in the stream. -/
theorem CloseAt.carry {Y : Layout} {p : PState} {F F' : File} {c : Code}
    (h : CloseAt L hb f Y p F c m) (G : Carried (Object Y p) W m m')
    (hW : ∀ b k, W b k → ¬ Mine hb Y p b k)
    (own : ∀ b k, L.Own m' b k → L.Own m b k ∨ m.size ≤ b)
    (file : L.Holds .read f F' m') (opened : F'.closed = false) :
    CloseAt L hb f Y p F' c m' := by
  have keep : ∀ {o bs}, At m hb o bs → At m' hb o bs := fun ha =>
    G.at_ (object_hb h.place) ha fun k _ _ w => hW _ _ w (Or.inl rfl)
  have hbl : hb < m.size := BZ2_bzDecompress.lt_of_at h.handle
  have dbl : Y.db < m.size := BZ2_bzDecompress.lt_of_reg h.stream.dreg
  obtain ⟨o, ho, hl, hw, hk, hs⟩ := h.object
  obtain ⟨o', h2, l2, w2, k2, s2, _⟩ := G hb o (object_hb h.place) ho
  exact
    { place := h.place
      object := ⟨o', h2, l2.trans hl, w2.trans hw, k2.trans hk, s2.trans hs⟩
      handle := keep h.handle
      file := file
      opened := opened
      writing := keep h.writing
      lastErr := keep h.lastErr
      initialised := keep h.initialised
      stream := h.stream.carry G fun b k w c => hW b k w (mine_of_kept h.place c)
      bzfree := keep h.bzfree
      opaque_ := keep h.opaque_
      state := HeapObject.carry h.state G object_d
      distinct := h.distinct
      apart := fun b k c ho => (own b k ho).elim (h.apart b k c) fun ge => by
        rcases c with rfl | rfl | c
        · omega
        · omega
        · have lt : b < m.size := by
            rcases c with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩
            · obtain ⟨-, x, hx, -⟩ := (h.arrays.tt e).1
              exact (Array.getElem?_eq_some_iff.mp hx).1
            · obtain ⟨-, x, hx, -⟩ := (h.arrays.ll16 e).1
              exact (Array.getElem?_eq_some_iff.mp hx).1
            · obtain ⟨-, x, hx, -⟩ := (h.arrays.ll4 e).1
              exact (Array.getElem?_eq_some_iff.mp hx).1
          omega }

/-- `CloseAt.carry` for a frame of the whole memory. -/
theorem CloseAt.frame {Y : Layout} {p : PState} {F F' : File} {c : Code}
    (h : CloseAt L hb f Y p F c m) (G : GrowingFrame W m m')
    (hW : ∀ b k, W b k → ¬ Mine hb Y p b k)
    (own : ∀ b k, L.Own m' b k → L.Own m b k ∨ m.size ≤ b)
    (file : L.Holds .read f F' m') (opened : F'.closed = false) :
    CloseAt L hb f Y p F' c m' :=
  h.carry (.of_frame G) hW own file opened

/-- **A read handle, over what is done elsewhere.** The file may have moved forward. Only the
handle's own objects are known to keep their size and kind. -/
theorem ReadAt.carry {v : BitVec 32} {Y : Layout} {g : Ghost} {s : OState}
    {h : Oracle.Stdio.Handle} {F' : File} (r : ReadAt L hb f v Y g s h m)
    (G : Carried (Object Y s.parser) W m m') (hW : ∀ b k, W b k → ¬ Mine hb Y s.parser b k)
    (own : ∀ b k, L.Own m' b k → L.Own m b k ∨ m.size ≤ b)
    (file : L.Holds .read f F' m') (opened : F'.closed = false) (pos : h.file.pos ≤ F'.pos) :
    ReadAt L hb f v Y g s { h with file := F' } m' := by
  have keep : ∀ {o bs}, At m hb o bs → At m' hb o bs := fun ha =>
    G.at_ (object_hb r.close.place) ha fun k _ _ w => hW _ _ w (Or.inl rfl)
  obtain ⟨off, n, h1, h2, h3, h4, h5, h6⟩ := r.unread
  have := r.credit
  exact
    { strm := r.strm
      live := r.live
      close := r.close.carry G hW own file opened
      stream := r.stream.carry G (fun b k w c => hW b k w (mine_of_kept r.close.place c))
        (r.close.place.context ▸ usable_null m')
      parser := r.parser
      verbosity := r.verbosity
      unread := ⟨off, n, h1, h2, keep h3, keep h4, keep h5, fun k hk => keep (h6 k hk)⟩
      credit := by dsimp only; omega }

/-- `ReadAt.carry` for a frame of the whole memory. -/
theorem ReadAt.frame {v : BitVec 32} {Y : Layout} {g : Ghost} {s : OState}
    {h : Oracle.Stdio.Handle} {F' : File} (r : ReadAt L hb f v Y g s h m)
    (G : GrowingFrame W m m') (hW : ∀ b k, W b k → ¬ Mine hb Y s.parser b k)
    (own : ∀ b k, L.Own m' b k → L.Own m b k ∨ m.size ≤ b)
    (file : L.Holds .read f F' m') (opened : F'.closed = false) (pos : h.file.pos ≤ F'.pos) :
    ReadAt L hb f v Y g s { h with file := F' } m' :=
  r.carry (.of_frame G) hW own file opened pos

end frame

end Bzip2.Bridge.Fn.BZ2_bzReadOpen

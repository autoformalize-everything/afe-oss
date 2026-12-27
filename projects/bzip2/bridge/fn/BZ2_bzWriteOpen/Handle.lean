import fn.BZ2_bzCompressInit.Memory
import fn.BZ2_compressBlock.StateInv
import Bzip2.Bridge.Stdio

/-!
# A writing handle in memory

`WriteRep` relates an open writing `Handle` of the Oracle (`Oracle/Stdio.lean`) to memory. It is
what `BZ2_bzWriteOpen` gives on success and what the other write functions start from.

A `bzFile` (`bzlib.c:892-902`) is 5104 bytes: `handle` at 0, `buf` at 8, `bufN` at 5008,
`writing` at 5012, `strm` (a `bz_stream` of 80 bytes) at 5016, `lastErr` at 5096 and
`initialisedOk` at 5100. The pointer the caller holds is the base of its block, `handlePtr L`.

* **Which memory it speaks of.** `region`: the six objects of `objects L` (the `bzFile`, the
  `EState`, its three workspaces and the CRC table) and the C library's footprint.
  `WriteRep.frame`: it survives every change outside them, so any store to the caller's own
  objects, any new object and the end of any other object.
* **What it leaves open.** `buf` holds anything, and so do `next_in`, `next_out` and `avail_out`:
  each function sets them before it calls the compressor (`bzlib.c:984-989`, `bzlib.c:1050-1051`).
  `avail_in` is the size of `Handle.unused`, but nothing is said of the bytes at `next_in`: after
  a failed `BZ2_bzWrite` they are in the caller's buffer, which the caller may change.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn)
open Bzip2.Oracle.Stdio (Handle Writer Code)
open BZ2_bzCompressInit (field)
open BZ2_compressBlock (Layout Rep Inv StreamFields EndFields)

/-- The offset of `strm` in a `bzFile`. -/
def strmOffset : Nat := 5016

/-- The pointer to the `bzFile` whose `strm` is `L.stream`. -/
def handlePtr (L : Layout) : Ptr := .mem L.stream.block 0

/-- The blocks an open writing handle owns: the `bzFile`, the `EState` and its workspaces. -/
def blocks (L : Layout) : List Nat :=
  [L.stream.block, L.state.block, L.arr1.block, L.arr2.block, L.ftab.block]

/-- Every object `WriteRep` reads, apart from the C library's: the blocks and the CRC table. -/
def objects (L : Layout) : List Nat := L.table.block :: blocks L

/-- A live block of the heap. -/
def HeapBlock (m : Mem) (b : Nat) : Prop :=
  ∃ o, m[b]? = some o ∧ o.kind = .heap ∧ o.live = true

/-- The fields of the `bzFile` at the base of object `b` that are not the compressor's: the
file `f`, `avail_in`, and the last code. -/
structure Fields (m : Mem) (b : Nat) (f : Ptr) (avail : Nat) (code : Code) : Prop where
  region : BZ2_bzDecompressInit.Region m ⟨b, 0⟩ 5104
  handle : field m ⟨b, 0⟩ 0 8 = some (encodePtr f)
  bufN : field m ⟨b, 0⟩ 5008 4 = some (encode 32 (0 : BitVec 32))
  writing : field m ⟨b, 0⟩ 5012 1 = some (encode 8 (1 : BitVec 8))
  availIn : field m ⟨b, 0⟩ 5024 4 = some (encode 32 (BitVec.ofNat 32 avail))
  lastErr : field m ⟨b, 0⟩ 5096 4 = some (encode 32 (BitVec.ofInt 32 code.value))
  initialisedOk : field m ⟨b, 0⟩ 5100 1 = some (encode 8 (1 : BitVec 8))

/-- **The handle `h`, open for writing on the stream `f`, is in memory at `handlePtr L`.** `w` is
its compressor. -/
structure WriteRep (E : Env) (Lb : Lib) (L : Layout) (f : Ptr) (h : Handle) (w : Writer)
    (m : Mem) : Prop where
  /-- It is a writing handle. -/
  strm : h.strm = .compress w
  /-- The `bzFile`'s own fields. -/
  fields : Fields m L.stream.block f h.unused.size h.lastErr
  /-- `bzf->strm` is the compressor's stream, and memory holds its state. -/
  offset : L.stream.offset = strmOffset
  rep : ∃ os ob, Rep E.glob L w.state m os ob
  inv : Inv w.state
  /-- `total_in` and `total_out`, in two halves each. -/
  inLo : L.totalInLo = BitVec.ofNat 32 w.totalIn
  inHi : L.totalInHi = BitVec.ofNat 32 (w.totalIn / 2 ^ 32)
  outLo : L.totalOutLo = BitVec.ofNat 32 w.totalOut
  outHi : L.totalOutHi = BitVec.ofNat 32 (w.totalOut / 2 ^ 32)
  /-- The callbacks are the library's (`bzlib.c:946-948`, `bzlib.c:166`). -/
  free : L.free = "default_bzfree"
  opaquePtr : L.opaquePtr = .null
  /-- The stream `f` holds the file, which is open. -/
  file : Lb.Holds .write f h.file m
  isOpen : h.file.closed = false
  /-- The `bzFile` and the compressor's allocations are each the base of a live heap block, which
  `free` accepts. -/
  heap : ∀ b ∈ blocks L, HeapBlock m b
  bases : ∀ a ∈ [L.state, L.arr1, L.arr2, L.ftab], a.offset = 0
  /-- They are six objects, and none has a byte of the C library's. -/
  distinct : (objects L).Nodup
  apart : ∀ b ∈ objects L, ∀ i, ¬ Lb.Own m b i

/-- What `WriteRep` depends on: its objects, whole, and the C library's footprint. -/
def region (Lb : Lib) (L : Layout) (m : Mem) : Stdio.Region :=
  fun b i => b ∈ objects L ∨ Lb.Own m b i

/-! ## It survives what it does not speak of -/

/-- What a change outside the footprint needs of the C library: two clauses of `Contract`, about
no call. A function whose `Spec` assumes only some clauses can give it from its own. -/
structure Framed (Lb : Lib) : Prop where
  holds_ready : ∀ {d f F m}, Lb.Holds d f F m → Lb.Ready m
  frame : ∀ {m m'}, Lb.Ready m → AgreeOn (Lb.Own m) m m' →
    Lb.Ready m' ∧ Lb.Own m' = Lb.Own m ∧ (∀ d f F, Lb.Holds d f F m → Lb.Holds d f F m') ∧
      ∀ d f, Lb.Std d f m → Lb.Std d f m'

/-- The contract gives it. -/
theorem Framed.of_contract {E : Env} {Lb : Lib} (h : Contract E Lb) : Framed Lb :=
  ⟨h.holds_ready, h.frame⟩

/-- An object that lies in the region as a whole is as it was. -/
theorem agree_object {R : Stdio.Region} {m m' : Mem} (h : AgreeOn R m m') {b : Nat} {o : Obj}
    (ho : m[b]? = some o) (hr : ∀ i, R b i) : m'[b]? = some o := by
  obtain ⟨o', h', hs, -⟩ := h.bytes b 0 o ho (hr 0)
  rw [h', hs.eq fun i => ?_]
  obtain ⟨o₂, h₂, -, he⟩ := h.bytes b i o ho (hr i)
  rw [h'] at h₂
  cases h₂
  exact he

/-- The compressor's representation survives a change to the stream's object that keeps the
stream's fields. -/
theorem rep_transfer {glob : String → Ptr} {L : Layout} {s : Oracle.Stream.Compress.State}
    {m m' : Mem} {os ob : Obj} (r : Rep glob L s m os ob)
    (hs : ∃ o, m'[L.stream.block]? = some o ∧ StreamFields L o)
    (he : ∀ b ∈ [L.state.block, L.arr1.block, L.arr2.block, L.ftab.block, L.table.block],
      m'[b]? = m[b]?) : Rep glob L s m' os ob := by
  obtain ⟨t, ht⟩ := r.others.table
  exact { r with
    state := (he _ (by simp)).trans r.state
    block := (he _ (by simp)).trans r.block
    others := ⟨hs, by rw [he _ (by simp)]; exact r.others.arr1,
      by rw [he _ (by simp)]; exact r.others.ftab,
      ⟨t, { ht with obj := (he _ (by simp)).trans ht.obj }⟩⟩ }

variable {E : Env} {Lb : Lib} {L : Layout} {f : Ptr} {h : Handle} {w : Writer} {m m' : Mem}

/-- Each object of the handle is there. -/
theorem WriteRep.present (r : WriteRep E Lb L f h w m) : ∀ b ∈ objects L, ∃ o, m[b]? = some o := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · obtain ⟨os, ob, rep⟩ := r.rep
    obtain ⟨t, ht⟩ := rep.others.table
    exact ⟨t, ht.obj⟩
  · obtain ⟨o, ho, -⟩ := r.heap b hb
    exact ⟨o, ho⟩

/-- **A writing handle survives every change outside `region`**: a call that changes only the
caller's memory, or makes new objects, leaves it. -/
theorem WriteRep.frame (hc : Framed Lb) (r : WriteRep E Lb L f h w m)
    (ha : AgreeOn (region Lb L m) m m') : WriteRep E Lb L f h w m' := by
  have same : ∀ b ∈ objects L, m'[b]? = m[b]? := fun b hb => by
    obtain ⟨o, ho⟩ := r.present b hb
    rw [ho]
    exact agree_object ha ho fun _ => .inl hb
  have ho : AgreeOn (Lb.Own m) m m' := ⟨ha.size_le, fun b i o h1 h2 => ha.bytes b i o h1 (.inr h2)⟩
  obtain ⟨-, own, holds, -⟩ := hc.frame (hc.holds_ready r.file) ho
  have hb : m'[L.stream.block]? = m[L.stream.block]? := same _ (by simp [objects, blocks])
  have hf (i n : Nat) : field m' ⟨L.stream.block, 0⟩ i n = field m ⟨L.stream.block, 0⟩ i n := by
    unfold field; rw [hb]
  obtain ⟨os, ob, rep⟩ := r.rep
  exact { r with
    fields := {
      region := ⟨r.fields.region.1, by rw [hb]; exact r.fields.region.2⟩
      handle := (hf _ _).trans r.fields.handle
      bufN := (hf _ _).trans r.fields.bufN
      writing := (hf _ _).trans r.fields.writing
      availIn := (hf _ _).trans r.fields.availIn
      lastErr := (hf _ _).trans r.fields.lastErr
      initialisedOk := (hf _ _).trans r.fields.initialisedOk }
    rep := ⟨os, ob, rep_transfer rep (by rw [hb]; exact rep.others.stream) fun b hb => same b (by
      simp only [objects, blocks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      tauto)⟩
    file := holds _ _ _ r.file
    heap := fun b hb => by
      unfold HeapBlock
      rw [same b (List.mem_cons_of_mem _ hb)]
      exact r.heap b hb
    apart := fun b hb i => by rw [own]; exact r.apart b hb i }

/-- A store to an object that is not the handle's, of bytes that are not the C library's. -/
theorem WriteRep.store (hc : Framed Lb) (r : WriteRep E Lb L f h w m) {b o : Nat} {x : Obj}
    {bs : List Byte} (hx : m[b]? = some x) (hfit : o + bs.length ≤ x.bytes.size)
    (hb : b ∉ objects L) (ha : ∀ i, o ≤ i → i < o + bs.length → ¬ Lb.Own m b i) :
    WriteRep E Lb L f h w (m.set! b { x with bytes := writeBytes x.bytes o bs }) :=
  r.frame hc (.write hx hfit fun i h1 h2 hr => hr.elim hb (ha i h1 h2))

/-- The pointer the caller holds is not null and may be used. -/
theorem WriteRep.usable (r : WriteRep E Lb L f h w m) :
    Usable m (handlePtr L) ∧ handlePtr L ≠ .null :=
  ⟨r.fields.region.usable, by simp [handlePtr]⟩

/-- What `BZ2_bzCompressEnd` reads. -/
theorem WriteRep.endFields (r : WriteRep E Lb L f h w m) : EndFields L m := by
  obtain ⟨os, ob, rep⟩ := r.rep
  exact rep.endFields

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen

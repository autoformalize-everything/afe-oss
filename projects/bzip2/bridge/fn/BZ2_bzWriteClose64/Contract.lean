import fn.BZ2_bzWriteClose64.Flush

/-! # Calling and returning from BZ2_bzWriteClose64 -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib AgreeOn)
open Bzip2.Oracle.Stdio (Handle Writer Code Counts Reply writeClose64)
open Bzip2.Oracle.Stream (Alloc)
open BZ2_bzDecompressInit (Address)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep Framed blocks objects errPtr setErr)
open BZ2_bzWrite (Able ErrOk ReadFile setBoth rep_ready both_step both_rep stream_mem block_object)

structure Args where
  err : Option Address
  handle : Option Handle
  L : Layout
  f : Ptr
  abandon : BitVec 32
  d : Counters
  alloc : Alloc

def Args.ptr (x : Args) : Ptr :=
  match x.handle with
  | none => .null
  | some _ => .mem x.L.stream.block 0

def Args.vals (x : Args) : List Val :=
  [.ptr (errPtr x.err), .ptr x.ptr, .int 32 x.abandon, .ptr (errPtr x.d.il),
    .ptr (errPtr x.d.ih), .ptr (errPtr x.d.ol), .ptr (errPtr x.d.oh)]

/-- Only a call that will finish the stream needs the compressor invariant.
A successful positive-length write consumes its input (bzlib.c:1002-1003). WriteOpen sets
avail_in to zero (bzlib.c:956). -/
structure LoopPre (E : Env) (L : Layout) (d : Counters) (f : Ptr) (a : Alloc)
    (h : Handle) (w : Writer) (m : Mem) : Prop where
  empty : h.unused = .empty
  able : Able E L w m
  table : ∀ p ∈ d.slots, ∀ x, p = some x → ∀ o, E.glob "blocksort.c:incs" ≠ .mem x.block o
  number : Numbers w a
  fits : Fits E f L.stream.block d m

structure Pre (E : Env) (Lb : Lib) (m : Mem) (x : Args) : Prop where
  ready : Lb.Ready m
  err : ErrOk Lb x.err m
  read : ∀ h s, x.handle = some h → h.strm = .decompress s →
    ReadFile Lb x.L.stream.block m ∧ ∀ p, x.err = some p → p.block ≠ x.L.stream.block
  write : ∀ h w, x.handle = some h → h.strm = .compress w →
    WriteRep E Lb x.L x.f h w m ∧ Slots Lb x.L x.d x.err m
  loop : ∀ h w, x.handle = some h → h.strm = .compress w → x.abandon = 0 →
    h.file.ferror = false → h.lastErr = .ok → LoopPre E x.L x.d x.f x.alloc h w m

abbrev Answer := Reply (Option Counts)

/-- Before the last error assignment, the two possible changes besides
the counter stores are stdio calls and work internal to the writer.
The stores are ordered, so overlapping outputs also have a specified result. -/
structure Path (Lb : Lib) (L : Layout) (f : Ptr) (d : Counters) (m : Mem)
    (value : Option Counts) (u : Mem) : Prop where
  before : ∃ v, Lb.Step .none m v ∧
    Lb.Step (fun b _ => b ∈ blocks L) (if value.isSome then d.put {} v else v) u
  others : Lb.Others f m u

/-- The error path leaves a writer on the same five blocks for a second close.
The successful path reports the totals and frees the entire writer. -/
structure WriterPost (E : Env) (Lb : Lib) (L : Layout) (f : Ptr) (d : Counters)
    (e : Option Address) (a : Alloc) (m : Mem) (r : Answer) (m' : Mem) : Prop where
  others : Lb.Others f m m'
  result : ∃ c u i j h w, r.code = some c ∧ r.file = some h.file ∧
    Lb.Holds .write f h.file m' ∧ Path Lb L f d m r.value u ∧
    WriteRep E Lb (L.moved i j) f h w u ∧
    if c = .ok then
      r.handle = none ∧ r.value = some w.counts ∧
      r.alloc = (Bzip2.Oracle.Stream.Compress.close w.state a).give ∧
      m' = successMem L d e w u
    else
      r.handle = some { h with lastErr := c } ∧ (r.value = none ∨ r.value = some {}) ∧
      r.alloc = a ∧ m' = setBoth e L.stream.block (BitVec.ofInt 32 c.value) u ∧
      WriteRep E Lb (L.moved i j) f { h with lastErr := c } w m' ∧ Slots Lb L d e m'

structure Post (E : Env) (Lb : Lib) (m : Mem) (x : Args) (r : Answer) (m' : Mem) : Prop where
  null : x.handle = none → r.code = some .ok ∧ r.handle = none ∧ r.file = none ∧
    r.alloc = x.alloc ∧ r.value = none ∧ m' = setErr x.err 0 m
  read : ∀ h s, x.handle = some h → h.strm = .decompress s →
    r.code = some .sequenceError ∧ r.value = none ∧ r.alloc = x.alloc ∧
    r.handle = some { h with lastErr := .sequenceError } ∧ r.file = some h.file ∧
    m' = setBoth x.err x.L.stream.block (BitVec.ofInt 32 (-1)) m
  write : ∀ h w, x.handle = some h → h.strm = .compress w →
    WriterPost E Lb x.L x.f x.d x.err x.alloc m r m'

variable {E : Env} {Lb : Lib} {L : Layout} {f : Ptr} {h : Handle} {w : Writer} {m u : Mem}
  {d : Counters} {e : Option Address} {a : Alloc} {r : Answer} {i j : Nat} {c : Code}

theorem unchanged (hr : Lb.Ready m) (W : Stdio.Region) : Lb.Step W m m :=
  ⟨hr, le_rfl, fun _ _ o ho _ => ⟨o, ho, .refl o, fun _ => rfl⟩, fun _ _ h => .inl h,
    .refl m, fun _ _ h => h⟩

theorem kept (hc : Framed Lb) (path : Path Lb L f d m r.value u)
    (rep : WriteRep E Lb (L.moved i j) f h w u) (s : Slots Lb L d e u)
    (bad : c ≠ .ok) (code : r.code = some c) (file : r.file = some h.file)
    (handle : r.handle = some { h with lastErr := c }) (val : r.value = none ∨ r.value = some {})
    (al : r.alloc = a) :
    WriterPost E Lb L f d e a m r (setBoth e L.stream.block (BitVec.ofInt 32 c.value) u) := by
  have ok := s.ok e (by simp)
  have rep' := both_rep hc rep ok (s.apart e (by simp)) c
  have st := both_step hc (rep_ready hc rep) ok rep.fields.region
    (rep.apart _ (block_object (stream_mem _))) (BitVec.ofInt 32 c.value)
  refine ⟨fun dir g G ne hg => st.2.2 dir g G (path.others dir g G ne hg),
    c, u, i, j, h, w, code, file, rep'.file, path, rep, ?_⟩
  rw [ite_eq_right bad]
  exact ⟨handle, val, al, rfl, rep', s.step st.1⟩

/-- The five frees and stream null store leave all C library streams intact. -/
theorem closed_holds (hc : Framed Lb) (rep : WriteRep E Lb L f h w u) :
    ∀ dir g G, Lb.Holds dir g G u → Lb.Holds dir g G (closed L u) := by
  apply (hc.frame (rep_ready hc rep) (m' := closed L u) ?_).2.2.1
  refine ⟨by simp [closed, freed, BZ2_bzCompressEnd.Layout.clearState, BZ2_bzCompressInit.kill],
    fun b k o ho hi => ⟨o, ?_, .refl o, rfl⟩⟩
  have ne : b ∉ blocks L := fun hb => rep.apart b (block_object hb) k hi
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  simp only [closed, freed, BZ2_bzCompressEnd.Layout.clearState, Layout.teardown,
    BZ2_bzCompressInit.kill, Array.getElem?_modify, Ne.symm ne.1, Ne.symm ne.2.1,
    Ne.symm ne.2.2.1, Ne.symm ne.2.2.2.1, Ne.symm ne.2.2.2.2, ↓reduceIte, ho]

theorem released (hc : Framed Lb) (path : Path Lb L f d m r.value u)
    (rep : WriteRep E Lb (L.moved i j) f h w u) (s : Slots Lb L d e u)
    (code : r.code = some .ok) (file : r.file = some h.file)
    (handle : r.handle = none) (val : r.value = some w.counts)
    (al : r.alloc = (Bzip2.Oracle.Stream.Compress.close w.state a).give) :
    WriterPost E Lb L f d e a m r (successMem L d e w u) := by
  have s' : Slots Lb (L.moved i j) d e u := ⟨s.ok, s.apart⟩
  have stores := put hc rep s' w.counts
  have ok := stores.slots.ok e (by simp)
  have endRep := both_rep hc stores.rep ok (s.apart e (by simp)) .ok
  have both := both_step hc (rep_ready hc stores.rep) ok stores.rep.fields.region
    (stores.rep.apart _ (block_object (stream_mem _))) 0
  have close := closed_holds hc endRep
  refine ⟨fun dir g G ne hg => close dir g G
    (both.2.2 dir g G (stores.holds dir g G (path.others dir g G ne hg))),
    .ok, u, i, j, h, w, code, file, close _ _ _ endRep.file, path, rep, ?_⟩
  rw [ite_eq_left rfl]
  exact ⟨handle, val, al, rfl⟩

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

import fn.BZ2_bzRead.Blocks
import fn.BZ2_bzBuffToBuffDecompress.Closing

/-!
# `BZ2_bzReadClose`: what it takes and what it leaves (`bzlib.c:1146-1160`)

`Pre` is what a call assumes: for a null handle, a handle opened for writing, which it refuses, and
a read handle, `bzerror` null or not. Of a read handle it asks for `CloseIn`
(`fn/BZ2_bzReadOpen/Handle.lean`), which holds after every call of `BZ2_bzRead`, a failed one
included (`pre_after_read`, `After.lean`).

`Post` is what a call leaves, for the Oracle's `Stdio.readClose` answer. For a read handle that is
`Closed`: its `bzFile`, `DState` and block arrays have ended, and nothing else has changed but
`*bzerror`. Every stream holds the file it held, the handle's own included (`Post.streams`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract AgreeOn)
open Bzip2.Oracle.Stdio (Reply Handle)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Object Carried allocated)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes codeBits CloseAt CloseIn)
open Bzip2.Bridge.Fn.BZ2_bzRead (Placed)
open Bzip2.Bridge.Fn.BZ2_bzRead (setBoth)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (endLayout)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (freeAll targets freed)

/-- What `BZ2_bzDecompressEnd` leaves of `m`. -/
def ended (Y : BZ2_decompress.Layout) (p : BZ2_decompress.PState) (m : Mem) : Mem :=
  (endLayout Y p).clearState (freeAll (targets (endLayout Y p)) m)

/-- The exact memory after ending the decompressor and freeing the handle. -/
def gone (hb : Nat) (Y : BZ2_decompress.Layout) (p : BZ2_decompress.PState) (m : Mem) : Mem :=
  freed hb (ended Y p m)

/-- What the function needs of the C library's state, whose functions it does not call: that it
does not notice changes outside its footprint. -/
structure Callees (L : Lib) : Prop where
  frame : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m'

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {L : Lib} (h : Contract E L) : Callees L := ⟨h.frame⟩

/-- **`free`** of the base of a live heap object ends its lifetime and changes nothing else: the
clause of `Heap` (`fn/BZ2_bzBuffToBuffDecompress/Heap.lean`) for it. -/
def Frees (E : Env) : Prop :=
  ∀ (m : Mem) b obj, m[b]? = some obj → obj.kind = .heap → obj.live = true →
    (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { obj with live := false })

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `bzerror`: null (`none`), or byte `o` of object `b`. -/
  err : Option (Nat × Nat)
  /-- The Oracle's handle: `none` for a null `b`. -/
  handle : Option Handle
  /-- The `bzFile` is object `hb`, on the stream pointer `f`. -/
  hb : Nat
  f : Ptr
  /-- The Oracle's allocator. -/
  alloc : Alloc
  /-- A bound on where the handle's bytes are (`CloseIn`), as in `BZ2_bzRead`. -/
  mine : Nat → Nat → Prop

/-- `b`. -/
def Args.ptr (a : Args) : Ptr :=
  match a.handle with
  | none => .null
  | some _ => .mem a.hb 0

/-- The arguments, as the C function takes them. -/
def Args.vals (a : Args) : List Val := [.ptr (errPtr a.err), .ptr a.ptr]

/-- What `BZ_SETERR` writes (`bzlib.c:886-890`): `*bzerror`, and `lastErr` if `b` is not null. -/
def Args.slots (a : Args) : Region := fun b k =>
  errBytes a.err b k ∨ a.handle ≠ none ∧ Bytes a.hb 5096 4 b k

/-- What a call needs of a handle that was opened for writing, which it refuses
(`bzlib.c:1154-1155`): the `bzFile`, with `writing` set, on an open stream. -/
structure WriteAt (L : Lib) (a : Args) (h : Handle) (m : Mem) : Prop where
  reg : Reg m a.hb 0 5104
  writing : At m a.hb 5012 [.val 1]
  mine : ∀ k, a.mine a.hb k
  apart : ∀ k, ¬ L.Own m a.hb k
  file : L.Holds .write a.f h.file m

/-- **What a call assumes** of its arguments and of the caller's memory. -/
structure Pre (L : Lib) (m : Mem) (a : Args) : Prop where
  /-- The C library is between two calls. -/
  ready : L.Ready m
  /-- `bzerror`, if not null, points to an `int` of the caller's. -/
  err : ∀ b o, a.err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
    ∀ k, o ≤ k → k < o + 4 → ¬ L.Own m b k ∧ ¬ a.mine b k
  /-- `b` is null, or where `malloc` put the `bzFile`: the compiled `bzf == NULL` compares the
  address (`bzlib.c:1151`). -/
  placed : a.handle ≠ none → Placed a.hb m
  /-- `b` is null, or a handle opened for reading, whatever the calls on it returned. -/
  read : ∀ h s, a.handle = some h → h.strm = .decompress s → CloseIn L a.hb a.f a.mine h m
  /-- Or one opened for writing. -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w → WriteAt L a h m
  /-- None of a read handle's objects (its `bzFile`, its `DState`, its block arrays) is shared with
  the C library, which may own `(b, k)` for a `k` past the object's end too (`Stdio.Contract`): the
  call ends them, and the library must not notice. They are `malloc`'s, and only new objects join
  the footprint. `Pre.of_whole` gets it from what `BZ2_bzReadOpen` and `BZ2_bzRead` leave. -/
  apart : ∀ h s Y, a.handle = some h → h.strm = .decompress s →
    CloseAt L a.hb a.f Y s.parser h.file h.lastErr m →
    ∀ b, Object Y s.parser b → ∀ k, ¬ L.Own m b k

/-- The C library is ready, with the bytes it had, and every stream holds what it held. -/
structure Untouched (L : Lib) (m m' : Mem) : Prop where
  ready : L.Ready m'
  own : L.Own m' = L.Own m
  holds : ∀ d f F, L.Holds d f F m → L.Holds d f F m'
  std : ∀ d f, L.Std d f m → L.Std d f m'

/-- **The read handle `h`, with the decompressor `s`, is gone**, and nothing else has changed.
`blocks` are the objects that it was made of, and `live` the live allocations that the Oracle
counts after the call. -/
structure Closed (L : Lib) (m : Mem) (a : Args) (h : Handle) (s : OState) (live : Nat)
    (blocks : List Nat) (m' : Mem) : Prop where
  /-- The exact final memory: clear `strm->state`, end every decompressor allocation, then end
  the `bzFile`. This also fixes every field of each freed object. -/
  memory : ∃ Y, CloseAt L a.hb a.f Y s.parser h.file h.lastErr m ∧
    m' = gone a.hb Y s.parser (setBoth m a.err a.hb 0)
  /-- They are the `bzFile`, the `DState` and the block arrays of `s`, each once. -/
  nodup : blocks.Nodup
  count : blocks.length = 2 + allocated s.parser
  file : a.hb ∈ blocks
  /-- So they are for every layout that the handle can be read with. -/
  all : ∀ Y, CloseAt L a.hb a.f Y s.parser h.file h.lastErr m →
    ∀ b, b ∈ blocks ↔ Object Y s.parser b
  mine : ∀ b ∈ blocks, a.mine b 0
  /-- Each was a live heap object, -/
  was : ∀ b ∈ blocks, ∃ x, m[b]? = some x ∧ x.kind = .heap ∧ x.live = true
  /-- and each has ended: nothing of the handle is lost. -/
  dead : ∀ b ∈ blocks, ∃ x, m'[b]? = some x ∧ x.live = false
  /-- The Oracle counts them all. -/
  live : live = a.alloc.live - blocks.length
  /-- Every other object is there as it was, but for `*bzerror`. -/
  rest : Carried (· ∉ blocks) (errBytes a.err) m m'

/-- **What a call leaves**, for the Oracle's answer `R`, in the memory `m'`. -/
structure Post (L : Lib) (m : Mem) (a : Args) (R : Reply Unit) (m' : Mem) : Prop where
  /-- `*bzerror`, if `bzerror` is not null, is the Oracle's code. -/
  code : ∃ c, R.code = some c ∧
    ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c))
  /-- No object is new, and the live stack objects are the same. -/
  size : m'.size = m.size
  stack : Mem.Same m m'
  /-- **The file stays open**: on every return, every stream holds the file it held, and the C
  library has the bytes it had. -/
  streams : Untouched L m m'
  /-- **A read handle is gone**, and the file is the one it had. -/
  read : ∀ h s, a.handle = some h → h.strm = .decompress s →
    R.handle = none ∧ R.file = some h.file ∧ ∃ blocks, Closed L m a h s R.alloc.live blocks m'
  /-- A handle opened for writing gets the code in `lastErr` and is otherwise the one it was;
  `frame` says that no other byte of it has changed. -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w →
    ∃ c, R.code = some c ∧ R.handle = some { h with lastErr := c } ∧ WriteAt L a h m' ∧
      At m' a.hb 5096 (encode 32 (codeBits c)) ∧ R.alloc = a.alloc
  /-- **A return for a null handle or one opened for writing changes `*bzerror` and `lastErr` and
  nothing else**: nothing is freed. -/
  frame : (∀ h s, a.handle = some h → h.strm ≠ .decompress s) →
    Frame a.slots m m' ∧ R.alloc = a.alloc

end Bzip2.Bridge.Fn.BZ2_bzReadClose

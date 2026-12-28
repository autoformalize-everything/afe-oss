import fn.BZ2_bzWriteClose.Spec
import fn.BZ2_bzReadClose.Spec
import fn.BZ2_bzwrite.Frame

/-!
# `BZ2_bzclose`: what it takes and what it leaves (`bzlib.c:1517-1535`)

`Pre` is what a call assumes, `Post` what it leaves for the Oracle's `Stdio.bzclose` answer.

* **The handle** is null, or one of the relations that the other functions leave whatever they
  answered: `WriteRep` (`fn/BZ2_bzWriteOpen/Handle.lean`) or `CloseAt`
  (`fn/BZ2_bzReadOpen/Handle.lean`). `After.lean` gives `Pre` from their contracts.
* **The compressor's preconditions** (`Finish`) are asked only of a writer whose file has no error
  and whose last code is `BZ_OK`: no other close compresses (`bzlib.c:1040`, `bzlib.c:1048`).
* **The local `bzerr`** (`bzlib.c:1519`) is object `m.size` during the call. `inside` and `slot`
  (`fn/BZ2_bzwrite/Frame.lean`) describe it. The placement premise `Finish.fits` is about the
  memories with that object.

`Post` names `t`, the memory after the inner closes (`bzlib.c:1525-1530`). In `t` each block of the
handle is dead, so a later access through the handle would be undefined behaviour, and the run has
none. From `t` the function reads `stdin` and `stdout`, and calls `fclose` once or not at all
(`FileClosed`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape Contract Dir)
open Bzip2.Oracle.Stdio (File Reply Handle Writer Code writeClose)
open Bzip2.Oracle.Stream (Alloc)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep HeapBlock blocks)
open BZ2_bzWriteClose64 (Counters Numbers Reached)
open BZ2_bzWrite (Able)
open BZ2_bzReadOpen (CloseAt)
open BZ2_bzDecompress (Object allocated)
open BZ2_bzwrite (slot inside)

/-! ## The C library -/

/-- What the function needs of the C library: the clauses that `BZ2_bzWriteClose` uses, the one for
`fclose`, and those about the stream pointers that it compares (`bzlib.c:1532`). -/
structure Callees (E : Env) (Lb : Lib) : Prop
    extends toClose : BZ2_bzWriteClose64.Callees E Lb where
  fclose : Lb.Fclose fun args => callExt E "fclose" args
  holds_usable : ∀ {d f F m}, Lb.Holds d f F m → F.closed = false → Usable m f ∧ f ≠ .null
  std_iff : ∀ {d f F m}, Lb.Holds d f F m → F.closed = false →
    (F.std = true ↔ ∃ e, Lb.Std e f m)
  std_load : ∀ {d f m}, Lb.Std d f m →
    (loadPtr (E.glob d.stdName) 8).run m = .ok (f, m) ∧ Usable m f
  own_lt : ∀ {m b i}, Lb.Ready m → Lb.Own m b i → b < m.size

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {Lb : Lib} (h : Contract E Lb) : Callees E Lb where
  toClose := .of_contract h
  fclose := h.fclose
  holds_usable := h.holds_usable
  std_iff := h.std_iff
  std_load := h.std_load
  own_lt := h.own_lt

/-- And it gives what `BZ2_bzReadClose` needs. -/
theorem Callees.read {E : Env} {Lb : Lib} (h : Callees E Lb) : BZ2_bzReadClose.Callees Lb :=
  ⟨h.frame⟩

/-! ## The arguments -/

/-- The argument, and what the Oracle's call takes for it. -/
structure Args where
  /-- The Oracle's handle: `none` for a null `b`. -/
  handle : Option Handle
  /-- The `bzFile` is object `L.stream.block`. The rest of the layout is a writer's. -/
  L : Layout
  /-- The stream pointer in the `bzFile`. -/
  f : Ptr
  /-- The Oracle's allocator. -/
  alloc : Alloc

namespace Args

/-- The number of the `bzFile`'s object. -/
def hb (a : Args) : Nat := a.L.stream.block

/-- `b`. -/
def ptr (a : Args) : Ptr :=
  match a.handle with
  | none => .null
  | some _ => .mem a.hb 0

/-- The arguments, as the C function takes them. -/
def vals (a : Args) : List Val := [.ptr a.ptr]

end Args

/-- The four counter pointers of both calls of `BZ2_bzWriteClose` are null
(`bzlib.c:1525-1527`). -/
def noCounters : Counters := ⟨none, none, none, none⟩

/-- The first call of `BZ2_bzWriteClose` (`bzlib.c:1525`), made in `inside E m`. -/
def Args.first (a : Args) (m : Mem) : BZ2_bzWriteClose.Args :=
  ⟨some ⟨m.size, 0⟩, a.handle, a.L, a.f, 0, noCounters, a.alloc⟩

/-- The call of `BZ2_bzReadClose` (`bzlib.c:1530`), made in `inside E m`. -/
def Args.reading (a : Args) (m : Mem) : BZ2_bzReadClose.Args where
  err := some (m.size, 0)
  handle := a.handle
  hb := a.hb
  f := a.f
  alloc := a.alloc
  mine := fun b _ => b < m.size

/-! ## The precondition -/

/-- **A handle opened for reading**, whatever the calls on it returned. -/
structure Reading (Lb : Lib) (hb : Nat) (f : Ptr) (h : Handle) (s : BZ2_bzDecompress.OState)
    (m : Mem) : Prop where
  /-- `malloc` gave the `bzFile`'s address: `BZ2_bzReadClose` compares it with 0
  (`bzlib.c:1151`). -/
  placed : BZ2_bzRead.Placed hb m
  /-- The handle is in memory, and the C library owns nothing of its objects. -/
  handle : ∃ Y, CloseAt Lb hb f Y s.parser h.file h.lastErr m ∧
    ∀ b, Object Y s.parser b → ∀ k, ¬ Lb.Own m b k

/-- **What finishing the stream needs** (`bzlib.c:1048-1066`), in the caller's memory. -/
structure Finish (E : Env) (m : Mem) (a : Args) (h : Handle) (w : Writer) : Prop where
  /-- No input is left over: every write that answers `BZ_OK` has used its input. -/
  empty : h.unused = .empty
  /-- What the compressor needs besides `WriteRep`. -/
  able : Able E a.L w m
  /-- The number of the block after each finishing pass is below `2 ^ 31` (`bzlib.c:125`). -/
  number : Numbers w a.alloc
  /-- **The placement, for `yy`** (`compress.c:122`, `compress.c:205`): in each memory in which the
  first `BZ2_bzWriteClose` calls the compressor, with `bzerr` live and with what the C library has
  allocated, and in each memory grown from it, an object of 256 bytes ends below `2 ^ 64`. -/
  fits : BZ2_bzWriteClose64.Fits E a.f a.hb noCounters (inside E m)

/-- **What a call assumes.** -/
structure Pre (E : Env) (Lb : Lib) (m : Mem) (a : Args) : Prop where
  /-- The C library is between two calls. -/
  ready : Lb.Ready m
  /-- If there is a handle, `stdin` and `stdout` hold usable pointers (`bzlib.c:1532`). -/
  std : a.handle ≠ none → ∃ i o, Lb.Std .read i m ∧ Lb.Std .write o m
  /-- `b` is null, or a handle opened for reading, ... -/
  read : ∀ h s, a.handle = some h → h.strm = .decompress s → Reading Lb a.hb a.f h s m
  /-- ... or one opened for writing. -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w → WriteRep E Lb a.L a.f h w m
  /-- The rest is asked only if the close finishes the stream. -/
  finish : ∀ h w, a.handle = some h → h.strm = .compress w → h.file.ferror = false →
    h.lastErr = .ok → Finish E m a h w

/-! ## The postcondition -/

/-- From `m` to `m'` the objects of `B` have ended, and of the rest only bytes in `W` and the C
library's have changed. No object goes away, the live stack objects are the same, and only new
objects join the footprint. -/
structure Ended (Lb : Lib) (B : List Nat) (W : Region) (m m' : Mem) : Prop where
  ready : Lb.Ready m'
  size_le : m.size ≤ m'.size
  dead : ∀ b ∈ B, ∃ x, m'[b]? = some x ∧ x.live = false
  keeps : ∀ b i o, m[b]? = some o → b ∉ B → ¬ Lb.Own m b i →
    ∃ o', m'[b]? = some o' ∧ Shape o o' ∧ (¬ W b i → o'.bytes[i]? = o.bytes[i]?)
  own : ∀ b i, Lb.Own m' b i → Lb.Own m b i ∨ m.size ≤ b
  stack : Mem.Same m m'
  std : ∀ d f, Lb.Std d f m → Lb.Std d f m'

/-- Which way the handle's stream is open. -/
def dir (h : Handle) : Dir := if h.writing then .write else .read

/-- **The objects that the handle is made of**: a writer's `bzFile`, `EState` and three workspaces,
a reader's `bzFile`, `DState` and the block arrays that there are. -/
def Made (Lb : Lib) (m : Mem) (a : Args) (h : Handle) (B : List Nat) : Prop :=
  match h.strm with
  | .compress _ => B = blocks a.L
  | .decompress s => B.length = 2 + allocated s.parser ∧
      ∀ Y, CloseAt Lb a.hb a.f Y s.parser h.file h.lastErr m → ∀ b, b ∈ B ↔ Object Y s.parser b

/-- **From `t` to the return** (`bzlib.c:1532-1535`): nothing but the end of `bzerr` for `stdin`
and `stdout`, and for another stream one call of `fclose` before it. -/
def FileClosed (E : Env) (f : Ptr) (F : File) (n : Nat) (t m' : Mem) : Prop :=
  if F.std then m' = killStack n t
  else ∃ (v : Bits 32) (t' : Mem),
    (callExt E "fclose" [.ptr f]).run t = .ok (.int 32 v, t') ∧ m' = killStack n t'

/-- **A writer's closes** (`bzlib.c:1525-1528`), from `inside E m` to `t`. The first ends every
block of the handle if it answers `BZ_OK`. If not, all five are still alive, and the second, with
`abandon` 1 and a null `bzerror`, ends them. -/
def WriterClosed (E : Env) (m : Mem) (a : Args) (t : Mem) : Prop :=
  ∃ (t1 : Mem) (c : Code),
    (E.call "BZ2_bzWriteClose" [.ptr (.mem m.size 0), .ptr (.mem a.hb 0), .int 32 (0 : BitVec 32),
      .ptr .null, .ptr .null]).run (inside E m) = .ok (.void, t1) ∧
    (writeClose a.handle false a.alloc).code = some c ∧
    if c = .ok then t = t1
    else (∀ b ∈ blocks a.L, HeapBlock t1 b) ∧
      (E.call "BZ2_bzWriteClose" [.ptr .null, .ptr (.mem a.hb 0), .int 32 (1 : BitVec 32),
        .ptr .null, .ptr .null]).run t1 = .ok (.void, t)

/-- **The handle `h` is gone and its file is closed.** `B` are the objects it was made of, `F` is
the file as the inner closes leave it, and `t` the memory then. -/
structure Closed (E : Env) (Lb : Lib) (m : Mem) (a : Args) (h : Handle) (r : Reply Unit)
    (B : List Nat) (F : File) (t m' : Mem) : Prop where
  /-- **Everything is freed**: `B` are the handle's objects, each once, all of them live heap
  objects before. They have ended in `t`, before `stdin` is read, and in the final memory, and the
  Oracle counts them all. -/
  made : Made Lb m a h B
  nodup : B.Nodup
  was : ∀ b ∈ B, HeapBlock m b
  dead : ∀ b ∈ B, ∃ x, t[b]? = some x ∧ x.live = false
  live : r.alloc.live = a.alloc.live - B.length
  /-- And nothing else has changed but what is the C library's. -/
  ended : Ended Lb B .none m m'
  /-- **The file is closed once unless it is `stdin` or `stdout`**, and it is the Oracle's. It was
  open before (`Fclose` asks for it), and which stream it is has not changed. -/
  open_ : F.closed = false
  std : F.std = h.file.std
  file : r.file = some (if F.std then F else F.fclose)
  holds : Lb.Holds (dir h) a.f (if F.std then F else F.fclose) m'
  fclose : FileClosed E a.f F m.size t m'
  /-- Every other stream holds what it held. -/
  others : Lb.Others a.f m m'
  /-- A writer is closed by one or two calls of `BZ2_bzWriteClose`. -/
  writer : ∀ w, h.strm = .compress w → WriterClosed E m a t

/-- **What a call leaves**, for the Oracle's reply `r`, in the memory `m'`. -/
structure Post (E : Env) (Lb : Lib) (m : Mem) (a : Args) (r : Reply Unit) (m' : Mem) : Prop where
  /-- The function stores no code, and the handle is gone. -/
  code : r.code = none
  handle : r.handle = none
  /-- A null handle: the memory is as it was, with the ended `bzerr` after it. -/
  null : a.handle = none → r.file = none ∧ r.alloc = a.alloc ∧
    m' = m.push { slot E m with live := false }
  /-- Any other. -/
  closed : ∀ h, a.handle = some h → ∃ B F t, Closed E Lb m a h r B F t m'

/-- **`Finish.fits` holds for the default placement** when the live objects lie below `2 ^ 62` in
the memories in which the close calls the compressor. -/
theorem fits_reuse {E : Env} {m : Mem} {a : Args}
    (hp : E.stackPlace = Placement.reuse E.addrBase) (hb : E.addrBase < 2 ^ 62)
    (room : ∀ u, Reached E a.f a.hb noCounters (inside E m) u →
      ∀ (k : Nat) (o : Obj), u[k]? = some o → o.live = true →
        E.addr u k + o.bytes.size < 2 ^ 62) :
    BZ2_bzWriteClose64.Fits E a.f a.hb noCounters (inside E m) :=
  BZ2_bzWriteClose64.fits_reuse hp hb room

end Bzip2.Bridge.Fn.BZ2_bzclose

import fn.BZ2_bzwrite.Frame
import fn.BZ2_bzWrite.Spec

/-! # What callers of `BZ2_bzwrite` can use

The caller supplies the handle and input in its own memory. Only the placement
condition looks inside the frame, since the compressor runs with `bzerr` live.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (Handle Writer Reply bzwrite)
open BZ2_bzWrite (Able Placed ReadFile Src Reached)
open BZ2_bzWriteOpen (WriteRep blocks)
open BZ2_compressBlock (Layout Grown)

/-- In addition to the clauses used by the callee, the footprint excludes new objects. -/
structure Callees (E : Env) (Lb : Lib) : Prop extends BZ2_bzWrite.Callees E Lb where
  own_lt : ∀ {m b i}, Lb.Ready m → Lb.Own m b i → b < m.size

theorem Callees.of_contract {E : Env} {Lb : Lib} (h : Contract E Lb) : Callees E Lb :=
  ⟨.of_contract h, h.own_lt⟩

/-- The C arguments with their Oracle values and locations. -/
structure Args where
  handle : Option Handle
  L : Layout
  f : Ptr
  ptr : Ptr
  buf : Option ByteArray
  src : BZ2_bzDecompressInit.Address
  len : BitVec 32
  alloc : Oracle.Stream.Alloc

def Args.handlePtr (a : Args) : Ptr :=
  match a.handle with
  | none => .null
  | some _ => .mem a.L.stream.block 0

def Args.vals (a : Args) : List Val :=
  [.ptr a.handlePtr, .ptr a.ptr, .int 32 a.len]

/-- The callee sees the address of the new stack slot as its first argument (bzlib.c:1499). -/
def Args.inner (a : Args) (m : Mem) : BZ2_bzWrite.Args :=
  ⟨some ⟨m.size, 0⟩, a.handle, a.L, a.f, a.ptr, a.buf, a.src, a.len, a.alloc⟩

/-- Address space for `yy` (compress.c:122, compress.c:205) at the compressor calls. -/
def Fits (E : Env) (m : Mem) (a : Args) : Prop :=
  ∀ t, Reached E (a.inner m) (inside E m) t → ∀ u, Grown t u →
    E.stackPlace u 256 + 256 < 2 ^ 64

theorem fits_reuse {E : Env} {m : Mem} {a : Args}
    (hp : E.stackPlace = Placement.reuse E.addrBase) (hb : E.addrBase < 2 ^ 62)
    (room : ∀ t, Reached E (a.inner m) (inside E m) t →
      ∀ (b : Nat) (o : Obj), t[b]? = some o → o.live = true →
        E.addr t b + o.bytes.size < 2 ^ 62) :
    Fits E m a :=
  BZ2_bzWrite.fits_reuse hp hb room

/-- Additional requirements only for a positive write that reaches the compression loop. -/
structure Input (E : Env) (Lb : Lib) (m : Mem) (a : Args) (w : Writer) (c : ByteArray) : Prop where
  able : Able E a.L w m
  ptr : a.ptr = a.src.ptr
  size : a.len.toNat ≤ c.size
  src : Src Lb m a.src (c.extract 0 a.len.toNat)
  apart : a.src.block ∉ blocks a.L
  number : ∀ h' w', (bzwrite a.handle a.buf a.len.toInt a.alloc).handle = some h' →
    h'.strm = .compress w' → w'.state.blockNo < 2 ^ 31
  fits : Fits E m a

structure Pre (E : Env) (Lb : Lib) (m : Mem) (a : Args) : Prop where
  ready : Lb.Ready m
  usable : Usable m a.ptr
  null : a.ptr = .null ↔ a.buf = none
  placed : a.handle ≠ none → Placed a.L.stream.block m
  write : ∀ h w, a.handle = some h → h.strm = .compress w → WriteRep E Lb a.L a.f h w m
  read : ∀ h s, a.handle = some h → h.strm = .decompress s → ReadFile Lb a.L.stream.block m
  loop : ∀ h w c, (a.inner m).Loops h w c → Input E Lb m a w c

/-- Only the handle's blocks can change in caller memory outside stdio. -/
def Args.writes (a : Args) : Stdio.Region := fun b _ => a.handle ≠ none ∧ b ∈ blocks a.L

/-- The value comes from the Oracle. The exact effect includes the callee's
memory description for null and read handles and the dead stack slot. The
write handle and the frame guarantees apply directly to the returned memory. -/
structure Post (E : Env) (Lb : Lib) (a : Args) (m : Mem) (r : Reply Int) (m' : Mem) : Prop where
  code : r.code = none
  alloc : r.alloc = a.alloc
  result : ∃ c, (a.inner m).reply.code = some c ∧
    r.value = (if c = .ok then a.len.toInt else -1)
  effect : ∃ t, BZ2_bzWrite.Post E Lb (a.inner m) (inside E m) (a.inner m).reply t ∧
    m' = killStack m.size t
  write : ∀ h w, a.handle = some h → h.strm = .compress w →
    ∃ h' w' n k, r.handle = some h' ∧ r.file = some h'.file ∧
      WriteRep E Lb (a.L.moved n k) a.f h' w' m' ∧ Placed a.L.stream.block m' ∧
      (Able E a.L w m → Able E (a.L.moved n k) w' m')
  others : Lb.Others a.f m m'
  step : Lb.Step a.writes m m'

/-- What a caller may assume of `E.call "BZ2_bzwrite"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ Lb : Lib, Callees E Lb → ∀ (m : Mem) (a : Args), StackRoom E m 5328 → Pre E Lb m a →
    ∃ m', (call a.vals).run m =
        .ok (.int 32 (BitVec.ofInt 32 (bzwrite a.handle a.buf a.len.toInt a.alloc).value), m') ∧
      Post E Lb a m (bzwrite a.handle a.buf a.len.toInt a.alloc) m'

end Bzip2.Bridge.Fn.BZ2_bzwrite

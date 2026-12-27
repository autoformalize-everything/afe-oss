import fn.BZ2_bzReadOpen.Contract

/-!
# `BZ2_bzReadGetUnused`: what it takes and what it leaves (`bzlib.c:1224-1241`)

`Pre` is what a call assumes and `Post` what it leaves, by what the Oracle's `Stdio.readGetUnused`
answers. The handle is null, or one that `BZ2_bzReadOpen` made: `ReadAt` (`BZ2_bzReadOpen`'s
relation, on which `BZ2_bzRead` may be called), or `CloseAt` after a decoding error.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn)
open Bzip2.Oracle.Stdio (Code Handle Reply maxUnused)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Disj Bytes Layout Ghost Frame)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Alive)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes codeBits CloseAt ReadAt Mine)

/-- What the function needs of the C library, which it does not call: the contract's clause that
its state does not notice a change outside its footprint. -/
def Unnoticed (L : Lib) : Prop :=
  ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m'

/-- The contract gives it. -/
theorem Unnoticed.of_contract {E : Env} {L : Lib} (h : Contract E L) : Unnoticed L := h.frame

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `bzerror`: null (`none`), or byte `o` of object `b`. -/
  err : Option (Nat × Nat)
  /-- The Oracle's handle, `none` for a null `b`. -/
  handle : Option Handle
  /-- If `b` is not null: it is the base of object `hb`, opened on the stream `f` with verbosity
  `v`. `Y`, `g` and `s` name the decompressor's layout, ghost and state, as in `ReadAt`. -/
  hb : Nat
  f : Ptr
  v : BitVec 32
  Y : Layout
  g : Ghost
  s : OState
  /-- `unused` and `nUnused`; if the call stores through them, they are byte `uo` of object `ub`
  and byte `no` of object `nb`. -/
  unused : Ptr
  ub : Nat
  uo : Nat
  nUnused : Ptr
  nb : Nat
  no : Nat
  /-- The Oracle's allocator, which the function does not use. -/
  alloc : Alloc

/-- `b`. -/
def Args.ptr (a : Args) : Ptr := if a.handle.isSome then .mem a.hb 0 else .null

/-- Neither `unused` nor `nUnused` is null (`bzlib.c:1235`). -/
def Args.hasPtrs (a : Args) : Bool := !(a.unused == .null || a.nUnused == .null)

/-- The arguments, as the C function takes them. -/
def Args.vals (a : Args) : List Val :=
  [.ptr (errPtr a.err), .ptr a.ptr, .ptr a.unused, .ptr a.nUnused]

/-- The call gets as far as `bzlib.c:1235`. -/
def Args.AtEnd (a : Args) : Prop := ∃ h, a.handle = some h ∧ h.lastErr = .streamEnd

/-- The caller's bytes that the call writes: `*bzerror`, and on success `*nUnused` and
`*unused`. -/
def Args.Slots (a : Args) : Nat → Nat → Prop := fun b k =>
  errBytes a.err b k ∨
    ((a.AtEnd ∧ a.hasPtrs = true) ∧ (Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k))

/-- All the bytes that the call writes: the caller's, and the handle's `lastErr`. -/
def Args.Writes (a : Args) : Nat → Nat → Prop := fun b k =>
  a.Slots b k ∨ (a.handle.isSome = true ∧ Bytes a.hb 5096 4 b k)

/-- **What a call assumes.** -/
structure Pre (L : Lib) (m : Mem) (a : Args) : Prop where
  /-- `bzerror`, if not null, points to an `int`. -/
  err : ∀ b o, a.err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0
  /-- The C library is between two calls. -/
  ready : L.Ready m
  /-- The handle, if not null, is one opened for reading: one on which `BZ2_bzRead` may be called,
  or one whose decompressor has failed. The code of such a failure is not `BZ_STREAM_END`, nor is
  one that a later call of this function stores. -/
  handle : ∀ h, a.handle = some h → ReadAt L a.hb a.f a.v a.Y a.g a.s h m ∨
    (CloseAt L a.hb a.f a.Y a.s.parser h.file h.lastErr m ∧ h.lastErr ≠ .streamEnd)
  /-- Only after `BZ_STREAM_END` are `unused` and `nUnused` looked at (`bzlib.c:1235`): each is null
  or may be used. -/
  usable : a.AtEnd → Usable m a.unused ∧ Usable m a.nUnused
  /-- And only if neither is null does the call store through them: they point to a `void*` and an
  `int`, which overlap neither each other nor `*bzerror`. -/
  slots : a.AtEnd → a.hasPtrs = true →
    (a.unused = .mem a.ub (a.uo : Int) ∧ Reg m a.ub a.uo 8 ∧ a.uo % 8 = 0) ∧
    (a.nUnused = .mem a.nb (a.no : Int) ∧ Reg m a.nb a.no 4 ∧ a.no % 4 = 0) ∧
    Disj a.nb a.no 4 a.ub a.uo 8 ∧
    ∀ b k, errBytes a.err b k → ¬ Bytes a.nb a.no 4 b k ∧ ¬ Bytes a.ub a.uo 8 b k
  /-- What the call writes for the caller is neither the C library's nor the handle's. -/
  apart : ∀ b k, a.Slots b k → ¬ L.Own m b k ∧
    (a.handle.isSome = true → ¬ Mine a.hb a.Y a.s.parser b k)

/-- **What a call leaves**, for the Oracle's answer `R`: the memory `m'`. -/
structure Post (L : Lib) (m : Mem) (a : Args) (R : Reply (Option ByteArray)) (m' : Mem) :
    Prop where
  /-- `*bzerror`, if `bzerror` is not null, is the Oracle's code. -/
  code : ∃ c, R.code = some c ∧
    ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c))
  /-- If the Oracle answers the bytes `u`: `*unused` is a pointer into `buf`, which is bytes 8 to
  5007 of the `bzFile`, `*nUnused` is the number of bytes of `u`, and they are there. -/
  value : ∀ u, R.value = some u → ∃ off, off + u.size ≤ maxUnused ∧
    a.unused = .mem a.ub (a.uo : Int) ∧
    At m' a.ub a.uo (encodePtr (.mem a.hb ((8 + off : Nat) : Int))) ∧
    a.nUnused = .mem a.nb (a.no : Int) ∧
    At m' a.nb a.no (encode 32 (BitVec.ofNat 32 u.size)) ∧
    ∀ k < u.size, At m' a.hb (8 + off + k) [.val (u.get! k).toBitVec]
  /-- The handle holds the Oracle's: `BZ2_bzRead` may be called on it if it could before, and
  `BZ2_bzReadClose`. -/
  handle : ∀ h, a.handle = some h → ∃ h', R.handle = some h' ∧
    CloseAt L a.hb a.f a.Y a.s.parser h'.file h'.lastErr m' ∧
    (ReadAt L a.hb a.f a.v a.Y a.g a.s h m → ReadAt L a.hb a.f a.v a.Y a.g a.s h' m')
  /-- The stream holds the Oracle's file. -/
  file : ∀ F, R.file = some F → L.Holds .read a.f F m'
  /-- Nothing else changes: `*unused` and `*nUnused` only if the Oracle answers bytes, `lastErr`
  only if there is a handle, and no object is made, ended or given another shape. -/
  frame : Frame (fun b k => errBytes a.err b k ∨
    (R.handle.isSome = true ∧ Bytes a.hb 5096 4 b k) ∨
    (R.value.isSome = true ∧ (Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k))) m m'
  /-- The C library's state is what it was. -/
  library : L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
    ∀ d f, L.Std d f m → L.Std d f m'
  /-- So are the allocations. -/
  allocs : R.alloc = a.alloc ∧ ∀ b, Alive m' b ↔ Alive m b

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

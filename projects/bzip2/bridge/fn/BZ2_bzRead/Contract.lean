import fn.BZ2_bzRead.Memory
import fn.BZ2_bzReadOpen.Contract
import fn.BZ2_bzDecompress.Spec

/-!
# `BZ2_bzRead`: what it takes and what it leaves (`bzlib.c:1164-1220`)

`Pre` is what a call assumes, for every argument the API allows and every one that it rejects
(`bzlib.c:1175-1182`), `bzerror` null or not. `Post` is what it leaves, by what the Oracle's
`Stdio.read` answers.

The function calls `malloc` only through `BZ2_bzDecompress`, for the block arrays, when that reads
the last byte of the stream's header (`decompress.c:211-220`). `Mallocs E db m a` is the contract of
those calls, with failures: each succeeds or fails as the Oracle's allocator `a` says. `Pre.heap`
asks for it only in the memories `Reached`, those in which this call calls `BZ2_bzDecompress`, and
of them only where the header is still being read (`InHeader`).
`Mallocs.of_heap` gives it from `Heap`, the contract that `BZ2_bzBuffToBuffDecompress` assumes, when
no allocation is to fail. The stack and heap addresses in `Later` are the ones chosen by
`alloca` and successful calls to `malloc` in this environment.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region)
open Bzip2.Oracle.Stdio (File Code Reply Handle Writer maxUnused)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Oracle (Crc.table)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (Heap Later)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState allocated bytesOf)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (Attempt errPtr errBytes setErr codeBits ReadIn CloseIn)

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `bzerror`: null (`none`), or byte `o` of object `b`. -/
  err : Option (Nat × Nat)
  /-- The Oracle's handle: `none` for a null `b`. -/
  handle : Option Handle
  /-- The `bzFile` is object `hb`, on the stream pointer `f`, opened with `verbosity`. -/
  hb : Nat
  f : Ptr
  verbosity : BitVec 32
  /-- `buf`; if the call reads, it is byte `oo` of object `ob`. -/
  buf : Ptr
  ob : Nat
  oo : Nat
  len : BitVec 32
  /-- The Oracle's allocator: it says which allocation fails, if one does. -/
  alloc : Alloc
  /-- A bound on where the handle's bytes are (`ReadIn`). The caller has no pointer to the `DState`
  and the block arrays, and says here what it knows of them, that its own objects are not among
  them. -/
  mine : Nat → Nat → Prop

/-- `b`. -/
def Args.ptr (a : Args) : Ptr :=
  match a.handle with
  | none => .null
  | some _ => .mem a.hb 0

/-- The arguments, as the C function takes them. -/
def Args.vals (a : Args) : List Val :=
  [.ptr (errPtr a.err), .ptr a.ptr, .ptr a.buf, .int 32 (Bits.ofBitVec a.len)]

/-- The call comes to the loop (`bzlib.c:1187`), with the handle `h` and the decompressor `s`. -/
structure Args.Reads (a : Args) (h : Handle) (s : OState) : Prop where
  handle : a.handle = some h
  strm : h.strm = .decompress s
  buf : a.buf ≠ .null
  len : 0 < a.len.toInt

/-- The `len` bytes at `buf`, if the call comes to the loop. -/
def Args.out (a : Args) : Region := fun b k =>
  (∃ h s, a.Reads h s) ∧ Region.range a.ob a.oo a.len.toNat b k

/-- The bytes of the caller's that the call may change. -/
def Args.writes (a : Args) : Region := fun b k =>
  errBytes a.err b k ∨ a.out b k ∨ a.mine b k

/-- What `BZ_SETERR` writes (`bzlib.c:886-890`): `*bzerror`, and `lastErr` if `b` is not null. A
return before the loop writes nothing else. -/
def Args.slots (a : Args) : Region := fun b k =>
  errBytes a.err b k ∨ a.handle ≠ none ∧ Bytes a.hb 5096 4 b k

/-! ## The memories of the loop -/

/-- The memory when the loop begins (`bzlib.c:1173`, `bzlib.c:1184-1185`): `*bzerror` and `lastErr`
are 0, `avail_out` is `len` and `next_out` is `buf`. -/
def begun (a : Args) (m : Mem) : Mem :=
  putBytes (putBytes (putBytes (setErr m a.err 0) a.hb 5096 (encode 32 (0 : BitVec 32)))
    a.hb 5048 (encode 32 a.len)) a.hb 5040 (encodePtr a.buf)

/-- `n` bytes were read into `buf` (`bzlib.c:1197-1199`). -/
def refilled (hb : Nat) (m : Mem) (n : BitVec 32) : Mem :=
  putBytes (putBytes (putBytes m hb 5008 (encode 32 n)) hb 5024 (encode 32 n))
    hb 5016 (encodePtr (.mem hb ((8 : Nat) : Int)))

/-- **One pass, from the loop's head `m` to the call of `BZ2_bzDecompress`** (`bzlib.c:1189-1200`):
`ferror` answers 0; then there is input left (`avail_in` is not 0), or `myfeof` says that the file
is at its end, or `fread` reads `n` bytes into `buf` and `ferror` answers 0 again. -/
inductive Refill (E : Env) (f : Ptr) (hb : Nat) (m : Mem) : Mem → Prop
  | input {m1 : Mem} {u : BitVec 32} :
      (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec 0), m1) →
      At m1 hb 5024 (encode 32 u) → u ≠ 0 → Refill E f hb m m1
  | atEnd {m1 m2 : Mem} {r : BitVec 8} :
      (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec 0), m1) →
      At m1 hb 5024 (encode 32 (0 : BitVec 32)) →
      (E.call "myfeof" [.ptr f]).run m1 = .ok (.int 8 (Bits.ofBitVec r), m2) → r ≠ 0 →
      Refill E f hb m m2
  | read {m1 m2 m3 m4 : Mem} {n : Nat} :
      (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec 0), m1) →
      At m1 hb 5024 (encode 32 (0 : BitVec 32)) →
      (E.call "myfeof" [.ptr f]).run m1 = .ok (.int 8 (Bits.ofBitVec 0), m2) →
      (callExt E "fread" [.ptr (.mem hb ((8 : Nat) : Int)), .int 64 (1 : BitVec 64),
        .int 64 (5000 : BitVec 64), .ptr f]).run m2 =
          .ok (.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n)), m3) → n ≤ maxUnused →
      (callExt E "ferror" [.ptr f]).run m3 = .ok (.int 32 (Bits.ofBitVec 0), m4) →
      Refill E f hb m (refilled hb m4 (BitVec.ofNat 32 n))

/-- **From one call of `BZ2_bzDecompress`, in `m`, to the next head of the loop**
(`bzlib.c:1202-1215`): it returns `BZ_OK`, `myfeof` is asked, the input has not ended too soon, and
there is room left in the output. -/
inductive Again (E : Env) (f : Ptr) (hb : Nat) (m : Mem) : Mem → Prop
  | mk {m1 m2 : Mem} {r : BitVec 8} {v : BitVec 32} :
      (E.call "BZ2_bzDecompress" [.ptr (.mem hb ((5016 : Nat) : Int))]).run m =
        .ok (.int 32 (Bits.ofBitVec 0), m1) →
      (E.call "myfeof" [.ptr f]).run m1 = .ok (.int 8 (Bits.ofBitVec r), m2) →
      (r ≠ 0 → ¬ At m2 hb 5024 (encode 32 (0 : BitVec 32))) →
      At m2 hb 5048 (encode 32 v) → v ≠ 0 → Again E f hb m m2

/-- **The memories in which this call calls `BZ2_bzDecompress`** (`bzlib.c:1202`), from the
caller's `m`: in the first pass, and in each later one. The callees are functions of their arguments
and the memory, so these are the memories of one run, in its order. -/
inductive Reached (E : Env) (a : Args) (m : Mem) : Mem → Prop
  | first {m1 : Mem} : Refill E a.f a.hb (begun a m) m1 → Reached E a m m1
  | next {m1 m2 m3 : Mem} : Reached E a m m1 → Again E a.f a.hb m1 m2 →
      Refill E a.f a.hb m2 m3 → Reached E a m m3

/-! ## The allocations -/

/-- The allocator after an attempt, whatever came of it (`decompress.c:212-213`: the second
allocation is made after the first has failed too). -/
def next (a : Alloc) : Alloc :=
  match a.take with
  | some a' => a'
  | none => a.afterFailure

/-- **`malloc`, for the block arrays**, from the memory `m` in which `BZ2_bzDecompress` is called on
the `DState` `db`. The level is in `blockSize100k`, at byte 40 of the `DState`. -/
def Mallocs (E : Env) (db : Nat) (m : Mem) (a : Alloc) : Prop :=
  ∀ (m1 : Mem) (level : Nat), Later E m m1 → 1 ≤ level → level ≤ 9 →
    At m1 db 40 (encode 32 (BitVec.ofNat 32 level)) →
    -- `tt` (`decompress.c:218`), or `ll16` and then `ll4` (`decompress.c:212-215`)
    Attempt E m1 (4 * (100000 * level)) a ∧ Attempt E m1 (2 * (100000 * level)) a ∧
      Attempt E m1 ((1 + 100000 * level) / 2) (next a)

/-- The `DState` `db` of the handle is in the stream's header: `s->state` is `BZ_X_MAGIC_1` to
`BZ_X_MAGIC_4`, 10 to 13 (`bzlib_private.h:294-297`). -/
def InHeader (hb db : Nat) (m : Mem) : Prop :=
  At m hb 5064 (encodePtr (.mem db ((0 : Nat) : Int))) ∧
    ∃ c : Nat, 10 ≤ c ∧ c ≤ 13 ∧ At m db 8 (encode 32 (BitVec.ofNat 32 c))

/-- `Heap`, the contract that `BZ2_bzBuffToBuffDecompress` assumes, is `Mallocs` where no allocation
is to fail. -/
theorem Mallocs.of_heap {E : Env} {db : Nat} {m : Mem} {a : Alloc} (h : Heap E m)
    (nf : a.failIn = none) : Mallocs E db m a := by
  intro m1 level later l1 l9 _
  have t : ∀ a : Alloc, a.failIn = none → a.take = some { a with live := a.live + 1 } :=
    fun _ h => BZ2_bzBuffToBuffDecompress.take_some h
  have big : BZ2_bzBuffToBuffDecompress.maxBlock = 3600000 := rfl
  have hn : next a = { a with live := a.live + 1 } := by unfold next; rw [t a nf]
  refine ⟨?_, ?_, ?_⟩
  · unfold Attempt
    rw [t a nf]
    exact h.malloc m1 _ later (by omega)
  · unfold Attempt
    rw [t a nf]
    exact h.malloc m1 _ later (by omega)
  · unfold Attempt
    rw [hn, t { a with live := a.live + 1 } nf]
    exact h.malloc m1 _ later (by omega)

/-! ## The precondition -/

/-- A constant table of `n` words at `ptr`, in an object of its own: not the handle's, not `buf`'s
and not `bzerror`'s. -/
def Table (m : Mem) (a : Args) (ptr : Ptr) (n : Nat) (entry : Nat → BitVec 32) : Prop :=
  ∃ b o : Nat, ptr = .mem b (o : Nat) ∧ o % 4 = 0 ∧
    (∃ x, m[b]? = some x ∧ x.live = true ∧ o + 4 * n ≤ x.bytes.size ∧
      ∀ i < n, readBytes x.bytes (o + 4 * i) 4 = encode 32 (entry i)) ∧
    b ≠ a.ob ∧ (∀ k, ¬ a.mine b k) ∧ ∀ k, ¬ errBytes a.err b k

/-- What a call that comes to the loop needs beside the handle. -/
structure PreRead (E : Env) (L : Lib) (m : Mem) (a : Args) (h : Handle) : Prop where
  /-- `buf` points to `len` bytes of the caller's, which need not be defined. -/
  buf : a.buf = .mem a.ob (a.oo : Int) ∧ Reg m a.ob a.oo a.len.toNat
  buf_apart : ∀ k, a.oo ≤ k → k < a.oo + a.len.toNat →
    ¬ L.Own m a.ob k ∧ ¬ a.mine a.ob k ∧ ¬ errBytes a.err a.ob k
  /-- The constant tables (`crctable.c`, `randtable.c`). -/
  crc : Table m a (E.glob "BZ2_crc32Table") 256 fun i => (Crc.table[i]!).toBitVec
  rnums : Table m a (E.glob "BZ2_rNums") 512 fun i =>
    BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!
  /-- `s->currBlockNo` is an `int` that is counted up for each block (`decompress.c:237`), and a
  block has at least 80 bits: with a file of more than 21 GB the count could pass its range. -/
  size : 32 + 8 * (maxUnused + max h.file.pos h.file.data.size) ≤ 80 * (BitVec.intMax 32).toNat

/-- What a call needs of a handle that was opened for writing, which it refuses
(`bzlib.c:1178-1179`): the `bzFile`, with `writing` set, on an open stream. -/
structure WriteAt (L : Lib) (a : Args) (h : Handle) (m : Mem) : Prop where
  reg : Reg m a.hb 0 5104
  writing : At m a.hb 5012 [.val 1]
  mine : ∀ k, a.mine a.hb k
  apart : ∀ k, ¬ L.Own m a.hb k
  file : L.Holds .write a.f h.file m

/-- The address of the `bzFile` is one that `malloc` gives: not 0, and the object ends below
`2 ^ 64` (`Placement.valid`). The compiled `bzf == NULL` (`bzlib.c:1175`) compares the address. -/
def Placed (hb : Nat) (m : Mem) : Prop :=
  ∃ x ad, m[hb]? = some x ∧ x.addr = some ad ∧ 0 < ad ∧ ad + x.bytes.size < 2 ^ 64

/-- What a call assumes of its arguments and of the caller's memory: all but the allocator. -/
structure Given (E : Env) (L : Lib) (m : Mem) (a : Args) : Prop where
  /-- The C library is between two calls. -/
  ready : L.Ready m
  /-- `bzerror`, if not null, points to an `int` of the caller's. -/
  err : ∀ b o, a.err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
    ∀ k, o ≤ k → k < o + 4 → ¬ L.Own m b k ∧ ¬ a.mine b k
  /-- `buf` is null or a pointer that may be used (`bzlib.c:1175` compares it). -/
  usable : Usable m a.buf
  /-- `b` is null, or where `malloc` put the `bzFile`. -/
  placed : a.handle ≠ none → Placed a.hb m
  /-- `b` is null, or a handle opened for reading on which no call has ended with a decoding error,
  with a verbosity below 2, which `BZ2_bzDecompress`'s `Spec` asks for. -/
  read : ∀ h s, a.handle = some h → h.strm = .decompress s →
    ReadIn L a.hb a.f a.verbosity a.mine h m ∧ a.verbosity.toInt < 2
  /-- Or one opened for writing. -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w → WriteAt L a h m
  /-- The rest is asked only if the call comes to the loop. -/
  loop : ∀ h s, a.Reads h s → PreRead E L m a h

/-- **What a call assumes.** -/
structure Pre (E : Env) (L : Lib) (m : Mem) (a : Args) : Prop extends Given E L m a where
  /-- `malloc` in the memories in which the call can ask for it: those in which it calls
  `BZ2_bzDecompress` while the stream's header is being read. `heap_of_top` (`HeaderHeap.lean`)
  proves it for the bridge's own `malloc`. -/
  heap : (∃ h s, a.Reads h s) → ∀ m1 db, Reached E a m m1 → InHeader a.hb db m1 →
    Mallocs E db m1 a.alloc

/-! ## The postcondition -/

/-- Where the handle's bytes are after the call: where they were, or in new objects. -/
def Args.mine' (a : Args) (m : Mem) : Nat → Nat → Prop := fun b k => a.mine b k ∨ m.size ≤ b

/-- **What a call leaves**, for the Oracle's answer `R`: the value `r` it returns and the memory
`m'`. -/
structure Post (L : Lib) (m : Mem) (a : Args) (R : Reply ByteArray) (r : Bits 32) (m' : Mem) :
    Prop where
  /-- `*bzerror`, if `bzerror` is not null, is the Oracle's code. -/
  code : ∃ c, R.code = some c ∧
    ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c))
  /-- The return value is the number of bytes read, 0 if the code is neither `BZ_OK` nor
  `BZ_STREAM_END`. -/
  value : r = Bits.ofBitVec (BitVec.ofNat 32 R.value.size)
  value_le : R.value.size ≤ a.len.toNat
  value_error : R.code ≠ some .ok → R.code ≠ some .streamEnd → R.value = .empty
  /-- These bytes are at `buf`. -/
  bytes : 0 < R.value.size →
    a.buf = .mem a.ob (a.oo : Int) ∧ At m' a.ob a.oo (bytesOf R.value)
  /-- **After `BZ_OK` and `BZ_STREAM_END` the read handle is ready for the next call.** -/
  ok : ∀ h, R.handle = some h → h.writing = false →
    R.code = some .ok ∨ R.code = some .streamEnd →
    ReadIn L a.hb a.f a.verbosity (a.mine' m) h m'
  /-- So it is after an error that is not the decompressor's end, `BZ_IO_ERROR` for one. -/
  live : ∀ h s, R.handle = some h → h.strm = .decompress s →
    (∀ status, s.stage ≠ .halted status) → ReadIn L a.hb a.f a.verbosity (a.mine' m) h m'
  /-- **In every case, a decoding error included, `BZ2_bzReadClose` may be called.** -/
  close : ∀ h, R.handle = some h → h.writing = false → CloseIn L a.hb a.f (a.mine' m) h m'
  /-- A handle opened for writing gets the code in `lastErr` and is otherwise the one it was;
  `frame` says that no other byte of it has changed. -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w →
    ∃ c, R.handle = some { h with lastErr := c } ∧ WriteAt L a h m' ∧
      At m' a.hb 5096 (encode 32 (codeBits c))
  /-- **A return before the loop writes `*bzerror` and `lastErr` and nothing else**: for a null
  `b`, a parameter error, a handle opened for writing and `len` 0. No object is new, and every
  other byte of memory is the same: the caller's, the compressor's and the C library's. -/
  frame : (∀ h s, ¬ a.Reads h s) → Frame a.slots m m'
  /-- And every stream holds what it held. -/
  quiet : (∀ h s, ¬ a.Reads h s) → ∀ d f F, L.Holds d f F m → L.Holds d f F m'
  /-- In every case each stream but the handle's does. -/
  others : L.Others a.f m m'
  /-- Of the caller's bytes only `*bzerror`, the `len` bytes at `buf` and the handle's change. -/
  step : L.Step a.writes m m'
  /-- The live allocations have gone up by the block arrays that the handle has now and had not
  before, so none is lost. -/
  allocs : ∀ h s h' s', a.handle = some h → h.strm = .decompress s → R.handle = some h' →
    h'.strm = .decompress s' →
    R.alloc.live + allocated s.parser = a.alloc.live + allocated s'.parser

end Bzip2.Bridge.Fn.BZ2_bzRead

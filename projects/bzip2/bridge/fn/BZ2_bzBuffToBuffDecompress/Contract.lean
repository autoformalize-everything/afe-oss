import fn.BZ2_bzBuffToBuffDecompress.Closing
import fn.BZ2_bzBuffToBuffDecompress.OracleSpec

/-!
# `BZ2_bzBuffToBuffDecompress`: what it takes and what it leaves

`Pre`: the API's preconditions (the bzip2 manual, 3.5.2, and `bzlib.c:1302-1351`). `Post`: the
result, by what the one call of the Oracle's `Stream.Decompress.run small input
[(sourceLen, *destLen)]` (Init, one call, End) answered.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Preserves)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (bytesOf)

/-- What one call of the Oracle's stream shows its caller. -/
abbrev Answer := Bzip2.Oracle.Stream.Step

/-- The arguments of a call whose parameters are valid, and what the caller has in memory. -/
structure Args where
  /-- `dest`; if `*destLen` is not 0, it is byte `oo` of object `ob`. -/
  dest : Ptr
  ob : Nat
  oo : Nat
  /-- `destLen` is byte `lo` of object `lb`. -/
  lb : Nat
  lo : Nat
  /-- `source`; if `sourceLen` is not 0, it is byte `io` of object `ib`. -/
  source : Ptr
  ib : Nat
  io : Nat
  /-- The `sourceLen` bytes at `source`. -/
  input : ByteArray
  /-- `*destLen` before the call. -/
  room : BitVec 32
  small : Bool
  verbosity : BitVec 32

/-- `sourceLen`. -/
def Args.sourceLen (a : Args) : BitVec 32 := BitVec.ofNat 32 a.input.size

/-- The arguments, as the C function takes them. -/
def Args.vals (a : Args) : List Val :=
  [.ptr a.dest, .ptr (.mem a.lb a.lo), .ptr a.source, .int 32 (Bits.ofBitVec a.sourceLen),
    .int 32 (Bits.ofBitVec (BZ2_bzDecompressInit.modeBits 32 a.small)),
    .int 32 (Bits.ofBitVec a.verbosity)]

/-- A constant table of `n` 32-bit words at `ptr`: live, aligned, with the words `entry`, and in
another object than the output buffer, if there is room for output. -/
def Table (m : Mem) (a : Args) (ptr : Ptr) (n : Nat) (entry : Nat → BitVec 32) : Prop :=
  ∃ b o : Nat, ptr = .mem b o ∧ o % 4 = 0 ∧ (0 < a.room.toNat → b ≠ a.ob) ∧
    ∃ x, m[b]? = some x ∧ x.live = true ∧ o + 4 * n ≤ x.bytes.size ∧
      ∀ i < n, readBytes x.bytes (o + 4 * i) 4 = encode 32 (entry i)

/-- **What a call with valid parameters assumes of the arguments and the caller's memory**:
`Pre` without the contract of `malloc` and `free`. -/
structure ApiPre (E : Env) (m : Mem) (a : Args) : Prop where
  /-- `dest` and `source` are compared with `NULL` (`bzlib.c:1313-1314`). -/
  dest_usable : Usable m a.dest
  dest_nonnull : a.dest ≠ .null
  source_usable : Usable m a.source
  source_nonnull : a.source ≠ .null
  /-- `dest` has room for `*destLen` bytes. -/
  dest : 0 < a.room.toNat → a.dest = .mem a.ob a.oo ∧ Reg m a.ob a.oo a.room.toNat
  /-- `source` has `sourceLen` bytes. -/
  source_size : a.input.size < 2 ^ 32
  source : 0 < a.input.size → a.source = .mem a.ib a.io ∧
    ∃ x, m[a.ib]? = some x ∧ x.live = true ∧ a.io + a.input.size ≤ x.bytes.size
  source_bytes : ∀ k < a.input.size, At m a.ib (a.io + k) [.val (a.input.get! k).toBitVec]
  /-- `destLen` points to an `unsigned int`. -/
  destLen : Reg m a.lb a.lo 4
  destLen_aligned : a.lo % 4 = 0
  destLen_value : At m a.lb a.lo (encode 32 a.room)
  /-- Neither `source`'s bytes nor `*destLen` is in the output buffer. -/
  source_apart : ∀ b k, Bytes a.ib a.io a.input.size b k → ¬ Bytes a.ob a.oo a.room.toNat b k
  destLen_apart : ∀ b k, Bytes a.lb a.lo 4 b k → ¬ Bytes a.ob a.oo a.room.toNat b k
  /-- The constant tables (`crctable.c`, `randtable.c`). -/
  crc : Table m a (E.glob "BZ2_crc32Table") 256 fun i => (Crc.table[i]!).toBitVec
  rnums : Table m a (E.glob "BZ2_rNums") 512 fun i =>
    BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!
  /-- `BZ2_bzDecompress`'s `Spec` asks for `verbosity < 2`, and the API for `0 ≤ verbosity`. -/
  verbosity : a.verbosity = 0 ∨ a.verbosity = 1

/-- **What a call with valid parameters assumes.** -/
structure Pre (E : Env) (m : Mem) (a : Args) : Prop extends ApiPre E m a where
  /-- `malloc` and `free`, from this memory. -/
  heap : Heap E m

/-- The return value (`bzlib.c:1331-1350`), for what the one call answered. -/
def returned (st : Answer) (room : Nat) : BitVec 32 :=
  match st.status with
  | .streamEnd => 0
  | .ok => if st.produced.size < room then BitVec.ofInt 32 (-7) else BitVec.ofInt 32 (-8)
  | status => BitVec.ofInt 32 status.code

/-- The caller's bytes that may change: the `*destLen` bytes at `dest`, and on success
`*destLen`. -/
def Writes (a : Args) (st : Answer) : Nat → Nat → Prop := fun b k =>
  Bytes a.ob a.oo a.room.toNat b k ∨ (st.status = .streamEnd ∧ Bytes a.lb a.lo 4 b k)

/-- **What a call with valid parameters leaves**, for the Oracle's answer `st` to the one call. -/
structure Post (m : Mem) (a : Args) (st : Answer) (rv : BitVec 32) (m' : Mem) : Prop where
  value : rv = returned st a.room.toNat
  fits : st.produced.size ≤ a.room.toNat
  /-- The bytes reported are at `dest`. -/
  bytes : st.produced.size ≠ 0 → At m' a.ob a.oo (bytesOf st.produced)
  /-- On success `*destLen` is their number. -/
  length : st.status = .streamEnd → At m' a.lb a.lo (encode 32 (BitVec.ofNat 32 st.produced.size))
  /-- Otherwise it is as it was. -/
  length_kept : st.status ≠ .streamEnd → At m' a.lb a.lo (encode 32 a.room)
  /-- The caller's objects stay, and nothing else in them changes. -/
  frame : Preserves (Writes a st) m m'
  /-- The live stack objects are the caller's. -/
  stack : Mem.Same m m'
  /-- `free` has ended the lifetime of as many heap objects, all new since the call began, as the
  Oracle has live allocations before End: the `DState` and each block array. -/
  freed : ∃ blocks : List Nat, blocks.length = st.allocs ∧ blocks.Nodup ∧
    ∀ b ∈ blocks, m.size ≤ b ∧ ∃ o, m'[b]? = some o ∧ o.kind = .heap ∧ o.live = false
  /-- **Every allocation is freed**, on every return: no object that is new since the call began is
  live, whatever its kind. The live objects are the caller's. -/
  clean : ∀ b, m.size ≤ b → ¬ BZ2_bzDecompress.Alive m' b

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

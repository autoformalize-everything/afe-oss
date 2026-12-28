import fn.BZ2_bzWrite.OracleLoop
import fn.BZ2_bzWriteOpen.Spec
import fn.BZ2_bzCompress.Spec

/-!
# `BZ2_bzWrite`: what it takes and what it leaves (`bzlib.c:964-1005`)

`Pre` is what a call assumes, for every argument the API allows and every one that it refuses
(`bzlib.c:974-979`), `bzerror` null or not. `Post` is what it leaves, by what the Oracle's
`Stdio.write` answers: `WriteRep` before gives `WriteRep` after, whatever the code.

**The placement.** `BZ2_bzCompress` needs the 256 bytes of `generateMTFValues`'s `yy`
(`compress.c:122`) below `2 ^ 64`, because `compress.c:205` makes an integer of its address.
`Reached E a m` has the memories in which this call calls `BZ2_bzCompress`, and
`PreLoop.fits` asks for the placement in those and in what `BZ2_bzCompress` makes of them
(`Grown`: dead objects are added). `fwrite` and `ferror` may allocate, so the live objects of these
memories are the caller's, the handle's and those of the C library. `fits_reuse` proves it for the
default placement when they all lie below `2 ^ 62`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn)
open Bzip2.Oracle.Stdio (File Code Reply Handle Writer maxUnused)
open Bzip2.Oracle.Stream (Alloc)
open BZ2_bzCompressInit (field)
open BZ2_bzDecompressInit (Address Region write)
open BZ2_compressBlock (Layout Grown)
open BZ2_bzWriteOpen (WriteRep IntAt errPtr errRegion setErr blocks objects)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-! ## The C library -/

/-- What the function needs of the C library: the contract's clauses for its two calls, `ferror`
and `fwrite`, and three about the library's state: `own_globals`, and `Framed`'s `holds_ready` and
`frame`. -/
structure Callees (E : Env) (Lb : Lib) : Prop extends BZ2_bzWriteOpen.Framed Lb where
  ferror : Lb.Ferror fun args => callExt E "ferror" args
  fwrite : Lb.Fwrite fun args => callExt E "fwrite" args
  own_globals : ∀ {m b o}, Lb.Ready m → ∀ g ∈ Globals.all, E.glob g.name = .mem b o →
    ∀ i, ¬ Lb.Own m b i

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {Lb : Lib} (h : Contract E Lb) : Callees E Lb where
  toFramed := .of_contract h
  ferror := h.ferror
  fwrite := h.fwrite
  own_globals := h.own_globals

/-! ## The arguments -/

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `bzerror`: null (`none`) or an address. -/
  err : Option Address
  /-- The Oracle's handle: `none` for a null `b`. -/
  handle : Option Handle
  /-- Where the handle is. The `bzFile` is object `L.stream.block`. The rest is asked of a handle
  opened for writing only. -/
  L : Layout
  /-- The stream pointer in the `bzFile`. -/
  f : Ptr
  /-- `buf`, and what the Oracle has for it: `none` for a null pointer. If the call comes to the
  loop, `ptr` is the address `src`. -/
  ptr : Ptr
  buf : Option ByteArray
  src : Address
  len : BitVec 32
  alloc : Alloc

namespace Args

/-- The number of the `bzFile`'s object. -/
def hb (a : Args) : Nat := a.L.stream.block

/-- `b`. -/
def handlePtr (a : Args) : Ptr :=
  match a.handle with
  | none => .null
  | some _ => .mem a.hb 0

/-- The arguments, as the C function takes them. -/
def vals (a : Args) : List Val :=
  [.ptr (errPtr a.err), .ptr a.handlePtr, .ptr a.ptr, .int 32 (Bits.ofBitVec a.len)]

/-- The Oracle's reply. -/
def reply (a : Args) : Reply Unit :=
  Bzip2.Oracle.Stdio.write a.handle a.buf a.len.toInt a.alloc

/-- The call comes to the loop (`bzlib.c:987`): with the compressor `w` and the bytes `c`. -/
structure Loops (a : Args) (h : Handle) (w : Writer) (c : ByteArray) : Prop where
  handle : a.handle = some h
  strm : h.strm = .compress w
  buf : a.buf = some c
  len : 0 < a.len.toInt
  noError : h.file.ferror = false

/-- The bytes that a call may change: `*bzerror`, and the handle's. -/
def writes (a : Args) : Stdio.Region := fun b i =>
  errRegion a.err b i ∨ a.handle ≠ none ∧ b ∈ blocks a.L

end Args

/-! ## The memories of the loop -/

/-- `BZ_SETERR(v)` with a handle (`bzlib.c:886-890`): `*bzerror`, then `lastErr`. -/
def setBoth (err : Option Address) (hb : Nat) (v : BitVec 32) (m : Mem) : Mem :=
  write (setErr err v m) ⟨hb, 0⟩ 5096 (encode 32 v)

/-- `avail_in = len; next_in = buf` (`bzlib.c:984-985`). -/
def loaded (a : Args) (m : Mem) : Mem :=
  write (write m ⟨a.hb, 0⟩ 5024 (encode 32 a.len)) ⟨a.hb, 0⟩ 5016 (encodePtr a.ptr)

/-- `avail_out = BZ_MAX_UNUSED; next_out = bzf->buf` (`bzlib.c:988-989`). -/
def armed (hb : Nat) (m : Mem) : Mem :=
  write (write m ⟨hb, 0⟩ 5048 (encode 32 (5000 : BitVec 32))) ⟨hb, 0⟩ 5040
    (encodePtr (.mem hb 8))

/-- **From the return of `BZ2_bzCompress` to the test of `avail_in`** (`bzlib.c:994-1002`): there is
nothing to write, or `fwrite` writes the `n` bytes and `ferror` answers 0. -/
inductive Wrote (E : Env) (f : Ptr) (hb : Nat) (m : Mem) : Mem → Prop
  | nothing : field m ⟨hb, 0⟩ 5048 4 = some (encode 32 (5000 : BitVec 32)) → Wrote E f hb m m
  | bytes {n : Nat} {m1 m2 : Mem} : 1 ≤ n → n ≤ 5000 →
      field m ⟨hb, 0⟩ 5048 4 = some (encode 32 (BitVec.ofNat 32 (5000 - n))) →
      (callExt E "fwrite" [.ptr (.mem hb 8), .int 64 (1 : BitVec 64),
        .int 64 (BitVec.ofNat 64 n), .ptr f]).run m = .ok (.int 64 (BitVec.ofNat 64 n), m1) →
      (callExt E "ferror" [.ptr f]).run m1 = .ok (.int 32 (0 : BitVec 32), m2) →
      Wrote E f hb m m2

/-- **The memories in which this call calls `BZ2_bzCompress`** (`bzlib.c:990`), from the caller's
`m`: in the first pass, and in each later one, for as long as it answers `BZ_RUN_OK`, all is written
and `avail_in` is not 0. The callees are functions of their arguments and the memory, so these are
the memories of one run, in its order. -/
inductive Reached (E : Env) (a : Args) (m : Mem) : Mem → Prop
  | first {m1 : Mem} :
      (callExt E "ferror" [.ptr a.f]).run (setBoth a.err a.hb 0 m) =
        .ok (.int 32 (0 : BitVec 32), m1) →
      Reached E a m (armed a.hb (loaded a m1))
  | next {m1 m2 m3 : Mem} : Reached E a m m1 →
      (E.call "BZ2_bzCompress" [.ptr (.mem a.hb 5016), .int 32 (0 : BitVec 32)]).run m1 =
        .ok (.int 32 (1 : BitVec 32), m2) →
      Wrote E a.f a.hb m2 m3 →
      field m3 ⟨a.hb, 0⟩ 5024 4 ≠ some (encode 32 (0 : BitVec 32)) →
      Reached E a m (armed a.hb m3)

/-! ## The precondition -/

/-- The address of the `bzFile` is one that `malloc` gives: not 0, and the object ends below
`2 ^ 64` (`Placement.valid`). The compiled `bzf == NULL` (`bzlib.c:974`) compares the address. -/
def Placed (hb : Nat) (m : Mem) : Prop :=
  ∃ x ad, m[hb]? = some x ∧ x.addr = some ad ∧ 0 < ad ∧ ad + x.bytes.size < 2 ^ 64

/-- **What another call of the compressor needs besides `WriteRep`** (`BZ2_bzCompress`'s `Ready`,
without the placement). `BZ2_bzWriteOpen` leaves it, if the constant table is in place and
`verbosity` is below 2, and a call of `BZ2_bzWrite` keeps it. -/
structure Able (E : Env) (L : Layout) (w : Writer) (m : Mem) : Prop where
  /-- No progress message is printed. -/
  quiet : L.verbosity.toInt < 2
  /-- The compressor is between two calls of this layer. -/
  runs : Runs w.state
  /-- `ftab` holds no byte of a stored pointer. It may be undefined. -/
  clean : ∀ o, m[L.ftab.block]? = some o → ∀ x : Nat, (o.bytes[x]!).bits ≠ none
  /-- The sort's constant table `incs` (`blocksort.c:480-482`) is linked in. -/
  incs : ∃ (kg : Nat) (obg : Obj), E.glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    kg ∉ blocks L

/-- The bytes `c` at `s`, if there are any: defined, in a live object, and none of them the C
library's. -/
structure Src (Lb : Lib) (m : Mem) (s : Address) (c : ByteArray) : Prop where
  bytes : 0 < c.size → ∃ o, m[s.block]? = some o ∧ o.live = true ∧
    s.offset + c.size ≤ o.bytes.size ∧
    ∀ j < c.size, o.bytes[s.offset + j]! = .val (c[j]!).toBitVec
  apart : ∀ i, s.offset ≤ i → i < s.offset + c.size → ¬ Lb.Own m s.block i

/-- What a call that comes to the loop needs besides `WriteRep`. -/
structure PreLoop (E : Env) (Lb : Lib) (m : Mem) (a : Args) (w : Writer) (c : ByteArray) :
    Prop where
  able : Able E a.L w m
  /-- `buf` points to `len` defined bytes. -/
  ptr : a.ptr = a.src.ptr
  size : a.len.toNat ≤ c.size
  src : Src Lb m a.src (c.extract 0 a.len.toNat)
  /-- They are not in the handle, nor in `*bzerror`. -/
  src_apart : a.src.block ∉ blocks a.L
  src_err : ∀ e, a.err = some e → e.block = a.src.block →
    e.offset + 4 ≤ a.src.offset ∨ a.src.offset + a.len.toNat ≤ e.offset
  /-- `*bzerror` is not in the constant table. -/
  err : ∀ e o, a.err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o
  /-- `s->blockNo` is an `int` that is counted up for each block (`bzlib.c:125`). -/
  number : ∀ h' w', a.reply.handle = some h' → h'.strm = .compress w' → w'.state.blockNo < 2 ^ 31
  /-- **The placement**: in the memories that the call can reach, the 256 bytes of `yy` are put
  below `2 ^ 64`. This is about addresses only. -/
  fits : ∀ m1, Reached E a m m1 → ∀ m', Grown m1 m' → E.stackPlace m' 256 + 256 < 2 ^ 64

/-- What a call needs of a handle opened for reading, which it refuses (`bzlib.c:976-977`): the
`bzFile`, with `writing` clear. -/
structure ReadFile (Lb : Lib) (hb : Nat) (m : Mem) : Prop where
  region : Region m ⟨hb, 0⟩ 5104
  writing : field m ⟨hb, 0⟩ 5012 1 = some (encode 8 (0 : BitVec 8))
  apart : ∀ i, ¬ Lb.Own m hb i

/-- **What a call assumes.** -/
structure Pre (E : Env) (Lb : Lib) (m : Mem) (a : Args) : Prop where
  /-- The C library is between two calls. -/
  ready : Lb.Ready m
  /-- `bzerror`, if not null, points to an aligned, writable `int` of the caller's. -/
  err : ∀ e, a.err = some e → IntAt m e ∧ ∀ i, e.offset ≤ i → i < e.offset + 4 →
    ¬ Lb.Own m e.block i
  /-- `buf` is null or a pointer that may be used (`bzlib.c:974` compares it). -/
  usable : Usable m a.ptr
  null : a.ptr = .null ↔ a.buf = none
  /-- `b` is null, or where `malloc` put the `bzFile`, which does not hold `*bzerror`. -/
  placed : a.handle ≠ none → Placed a.hb m ∧ ∀ e, a.err = some e → e.block ≠ a.hb
  /-- `b` is null, or an open handle: for writing, ... -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w →
    WriteRep E Lb a.L a.f h w m ∧ ∀ e, a.err = some e → e.block ∉ objects a.L
  /-- ... or for reading. -/
  read : ∀ h s, a.handle = some h → h.strm = .decompress s → ReadFile Lb a.hb m
  /-- The rest is asked only if the call comes to the loop. -/
  loop : ∀ h w c, a.Loops h w c → PreLoop E Lb m a w c

/-! ## The postcondition -/

/-- **What a call leaves**, for the Oracle's reply `r`. -/
structure Post (E : Env) (Lb : Lib) (a : Args) (m : Mem) (r : Reply Unit) (m' : Mem) : Prop where
  /-- `*bzerror`, if `bzerror` is not null, is the reply's code. -/
  code : ∃ c, r.code = some c ∧ ∀ e, a.err = some e →
    field m' e 0 4 = some (encode 32 (BitVec.ofInt 32 c.value))
  /-- **A handle opened for writing is the reply's handle, whatever the code**, on the stream that
  holds the reply's file. No address changes: only the totals of the layout move on. What the next
  call needs is there again. -/
  write : ∀ h w, a.handle = some h → h.strm = .compress w →
    ∃ h' w' n k, r.handle = some h' ∧ r.file = some h'.file ∧
      WriteRep E Lb (a.L.moved n k) a.f h' w' m' ∧ Placed a.hb m' ∧
      (Able E a.L w m → (∀ e o, a.err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o) →
        Able E (a.L.moved n k) w' m')
  /-- **A null handle and one opened for reading are refused**: `*bzerror` is set, and `lastErr` if
  there is a handle, and that is all that changes in memory. -/
  null : a.handle = none → m' = setErr a.err (BitVec.ofInt 32 (-2)) (setErr a.err 0 m)
  read : ∀ h s, a.handle = some h → h.strm = .decompress s → ∃ c, r.code = some c ∧
    r.handle = some { h with lastErr := c } ∧
      m' = setBoth a.err a.hb (BitVec.ofInt 32 c.value) (setBoth a.err a.hb 0 m)
  /-- Every stream but the handle's holds the file it held. -/
  others : Lb.Others a.f m m'
  /-- Of the bytes that are not the C library's, only `*bzerror` and the handle's change. No object
  goes away, and the live stack objects are the same. -/
  step : Lb.Step a.writes m m'
  /-- The function allocates and frees nothing itself. -/
  alloc : r.alloc = a.alloc

/-! ## The placement for the default one -/

/-- **`PreLoop.fits` holds for the default placement** when the live objects lie below `2 ^ 62` in
the memories in which the call calls `BZ2_bzCompress`. -/
theorem fits_reuse {E : Env} {a : Args} {m : Mem}
    (hp : E.stackPlace = Placement.reuse E.addrBase) (hb : E.addrBase < 2 ^ 62)
    (room : ∀ m1, Reached E a m m1 → ∀ (b : Nat) (o : Obj), m1[b]? = some o → o.live = true →
      E.addr m1 b + o.bytes.size < 2 ^ 62) :
    ∀ m1, Reached E a m m1 → ∀ m', Grown m1 m' → E.stackPlace m' 256 + 256 < 2 ^ 64 :=
  fun m1 r => handle_compress.fits_reuse hp hb (room m1 r)

end Bzip2.Bridge.Fn.BZ2_bzWrite

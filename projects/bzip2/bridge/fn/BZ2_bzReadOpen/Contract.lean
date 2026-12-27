import fn.BZ2_bzReadOpen.Handle

/-!
# `BZ2_bzReadOpen`: what it takes and what it leaves (`bzlib.c:1090-1142`)

`Pre` is what a call assumes, for every argument the API allows and every one that it rejects with
`BZ_PARAM_ERROR`. `Post` is what it leaves, by what the Oracle's `Stdio.readOpen` answers.

`Mallocs E m a` is the contract of the two calls of `malloc` and the call of `free` that the
function leads to: `Heap` of `BZ2_bzBuffToBuffDecompress`, with failures. Each `malloc` succeeds or
fails as the Oracle's allocator `a` says. `Mallocs.of_heap` gives it from `Heap` when none fails.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract AgreeOn)
open Bzip2.Oracle.Stdio (File Code Reply)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg putList)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (Heap Later block callbacks)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)

/-- What the function needs of the C library's stdio: the contract's clause for `ferror`, its only
call of it, and what the footprint is good for. -/
structure Callees (E : Env) (L : Lib) : Prop where
  ferror : L.Ferror fun args => callExt E "ferror" args
  holds_usable : ∀ {d f F m}, L.Holds d f F m → F.closed = false → Usable m f ∧ f ≠ .null
  own_lt : ∀ {m b i}, L.Ready m → L.Own m b i → b < m.size
  frame : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m'

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {L : Lib} (h : Contract E L) : Callees E L :=
  ⟨h.ferror, h.holds_usable, h.own_lt, h.frame⟩

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `bzerror`: null (`none`), or byte `o` of object `b`. -/
  err : Option (Nat × Nat)
  /-- `f`, and the file it holds: `none` for a null `f`. -/
  file : Ptr
  oracleFile : Option File
  verbosity : BitVec 32
  small : BitVec 32
  /-- `unused`; if `nUnused` bytes are read there, it is byte `uo` of object `ub`. -/
  unused : Ptr
  ub : Nat
  uo : Nat
  /-- The bytes at `unused`, at least `nUnused` of them: `none` for a null `unused`. -/
  bytes : Option ByteArray
  nUnused : BitVec 32
  /-- The Oracle's allocator: it says which allocation fails, if one does. -/
  alloc : Alloc

/-- `bzerror`. -/
def errPtr : Option (Nat × Nat) → Ptr
  | none => .null
  | some (b, o) => .mem b (o : Int)

/-- The four bytes at `bzerror`, if it is not null. -/
def errBytes : Option (Nat × Nat) → Region
  | none => Region.none
  | some (b, o) => Region.range b o 4

/-- `BZ_SETERR` for `bzerror` (`bzlib.c:886-888`): `*bzerror = v`, if it is not null. -/
def setErr (m : Mem) (e : Option (Nat × Nat)) (v : BitVec 32) : Mem :=
  match e with
  | none => m
  | some (b, o) => putBytes m b o (encode 32 v)

/-- The arguments, as the C function takes them. -/
def Args.vals (a : Args) : List Val :=
  [.ptr (errPtr a.err), .ptr a.file, .int 32 (Bits.ofBitVec a.verbosity),
    .int 32 (Bits.ofBitVec a.small), .ptr a.unused, .int 32 (Bits.ofBitVec a.nUnused)]

/-- One `malloc(n)` in the memory `m`, as the Oracle's allocator `a` has it: it returns null and
changes nothing, or it returns the base of a new heap object of `n` bytes, none of them
defined. -/
def Attempt (E : Env) (m : Mem) (n : Nat) (a : Alloc) : Prop :=
  match a.take with
  | none => (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
      .ok (.ptr .null, m)
  | some _ => ∃ x, (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
      .ok (.ptr (.mem m.size 0), m.push (block n x))

/-- The stores of `bzlib.c:1117-1125` into the `bzFile`, in order. -/
def fieldWrites (hb : Nat) (f : Ptr) : List (Nat × Nat × List Byte) :=
  [(hb, 5096, encode 32 (0 : BitVec 32)), (hb, 5100, encode 8 (0 : BitVec 8)),
    (hb, 0, encodePtr f), (hb, 5008, encode 32 (0 : BitVec 32)),
    (hb, 5012, encode 8 (0 : BitVec 8)), (hb, 5072, encodePtr .null), (hb, 5080, encodePtr .null),
    (hb, 5088, encodePtr .null)]

/-- `bzf->strm`. -/
def strm (hb : Nat) : BZ2_bzDecompressInit.Address := ⟨hb, 5016⟩

/-- The memory in which `malloc(sizeof(DState))` is called (`bzlib.c:508`) if `nUnused` is 0, from
the memory `m1` in which `malloc(sizeof(bzFile))` was called: the new `bzFile` at the address `x`,
`BZ_SETERR(BZ_OK)`, the stores into the `bzFile` and the initializer's two callbacks. -/
def atState (m1 : Mem) (e : Option (Nat × Nat)) (f : Ptr) (x : Nat) : Mem :=
  callbacks.installed (putList (fieldWrites m1.size f) (setErr (m1.push (block 5104 x)) e 0))
    (strm m1.size)

/-- A memory `m` in which the function can call `malloc(sizeof(DState))` (`bzlib.c:508`), from the
memory `m0` in which it called `malloc(sizeof(bzFile))`. If `nUnused` is 0 there is only one. -/
def StateCall (E : Env) (a : Args) (m0 m : Mem) : Prop :=
  Later E m0 m ∧ (a.nUnused = 0 → ∃ x,
    (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 5104))]).run m0 =
      .ok (.ptr (.mem m0.size 0), m0.push (block 5104 x)) ∧ m = atState m0 a.err a.file x)

/-- **`malloc` and `free`**, from the memory `m0` in which `malloc(sizeof(bzFile))` is called. -/
structure Mallocs (E : Env) (m0 : Mem) (a : Args) : Prop where
  /-- The `bzFile` (`bzlib.c:1113`). -/
  file : Attempt E m0 5104 a.alloc
  /-- The `DState` (`bzlib.c:508`), in any memory that the function can have made of `m0`: with
  `nUnused` 0, in the one memory in which it is called. -/
  state : ∀ m a', StateCall E a m0 m → a.alloc.take = some a' → Attempt E m 64144 a'
  /-- `free` of the base of a live heap object ends its lifetime and changes nothing else. -/
  free : ∀ (m : Mem) b obj, m[b]? = some obj → obj.kind = .heap → obj.live = true →
    (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { obj with live := false })

/-- `Heap`, the contract that `BZ2_bzBuffToBuffDecompress` assumes, is `Mallocs` where no allocation
is to fail. -/
theorem Mallocs.of_heap {E : Env} {m0 : Mem} {a : Args} (h : Heap E m0)
    (nf : a.alloc.failIn = none) : Mallocs E m0 a := by
  have t : ∀ a : Alloc, a.failIn = none → a.take = some { a with live := a.live + 1 } :=
    fun _ h => BZ2_bzBuffToBuffDecompress.take_some h
  have big : 5104 ≤ BZ2_bzBuffToBuffDecompress.maxBlock ∧
      64144 ≤ BZ2_bzBuffToBuffDecompress.maxBlock := by decide
  refine ⟨?_, fun m a' later e => ?_, h.free⟩
  · unfold Attempt
    rw [t a.alloc nf]
    exact h.malloc m0 _ Later.refl big.1
  · rw [t a.alloc nf, Option.some.injEq] at e
    subst e
    unfold Attempt
    rw [t { live := a.alloc.live + 1, failIn := a.alloc.failIn } nf]
    exact h.malloc m _ later.1 big.2

/-- **What a call assumes.** Nothing is asked of the values of `verbosity`, `small` and `nUnused`
but that they are defined. -/
structure Pre (E : Env) (L : Lib) (m : Mem) (a : Args) : Prop where
  /-- `bzerror`, if not null, points to an `int` of the caller's. -/
  err : ∀ b o, a.err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
    ∀ k, o ≤ k → k < o + 4 → ¬ L.Own m b k
  /-- The C library is between two calls. -/
  ready : L.Ready m
  /-- `f` is null, or a stream open for reading. -/
  null_file : a.oracleFile = none → a.file = .null
  file : ∀ F, a.oracleFile = some F → L.Holds .read a.file F m ∧ F.closed = false
  /-- `unused` is null, or a pointer that may be used (`bzlib.c:1106-1107` compare it). -/
  null_unused : a.bytes = none → a.unused = .null
  unused : ∀ u, a.bytes = some u → Usable m a.unused ∧ a.unused ≠ .null
  /-- If the call reads bytes there (`bzlib.c:1127-1131`), they are defined bytes of the caller's
  and not `*bzerror`. With `nUnused` 0 nothing is asked of them. -/
  copied : ∀ u, a.bytes = some u → 0 < a.nUnused.toInt → a.nUnused.toInt ≤ 5000 →
    a.unused = .mem a.ub (a.uo : Int) ∧ a.nUnused.toNat ≤ u.size ∧
    (∃ x, m[a.ub]? = some x ∧ x.live = true) ∧
    ∀ k < a.nUnused.toNat, At m a.ub (a.uo + k) [.val (u.get! k).toBitVec] ∧
      ¬ L.Own m a.ub (a.uo + k) ∧ ¬ errBytes a.err a.ub (a.uo + k)
  /-- `malloc` and `free`, from the memory that `ferror` leaves (`bzlib.c:1110`), unless the error
  indicator is set: then the function returns before it calls either. -/
  heap : (∀ F, a.oracleFile = some F → F.ferror = false) → ∀ r m1,
    (callExt E "ferror" [.ptr a.file]).run (setErr m a.err 0) = .ok (r, m1) → Mallocs E m1 a

/-- `n` is the number of objects when the function's own allocations begin: the caller's, or those
there are after `ferror` (which may make objects of the C library's). -/
def Begins (E : Env) (m : Mem) (a : Args) (n : Nat) : Prop :=
  n = m.size ∨ ∃ r m1,
    (callExt E "ferror" [.ptr a.file]).run (setErr m a.err 0) = .ok (r, m1) ∧ n = m1.size

/-- **The new handle rests on two objects**, the `bzFile` `hb` and the `DState` `db`, both new since
the call began, with no byte of the C library's: it is a `ReadRep` in every memory that has these
two as they are, in which the stream `f` holds the file and they have no byte of the C library's. So
it survives the end of any other object, a stack object of the caller's included, which
`ReadAt.frame` does not cover. -/
def Rests (L : Lib) (hb : Nat) (f : Ptr) (v : BitVec 32) (h : Oracle.Stdio.Handle) (m m' : Mem) :
    Prop :=
  ∃ db, m.size ≤ db ∧ Alive m' hb ∧ Alive m' db ∧
    (∀ k, ¬ L.Own m' hb k ∧ ¬ L.Own m' db k) ∧ ∀ m'' : Mem, m''[hb]? = m'[hb]? →
    m''[db]? = m'[db]? → L.Holds .read f h.file m'' → (∀ k, ¬ L.Own m'' hb k ∧ ¬ L.Own m'' db k) →
    ReadRep L hb f v h m''

/-- **What a call leaves**, for the Oracle's answer `R`: the pointer `p` it returns and the memory
`m'`. -/
structure Post (E : Env) (L : Lib) (m : Mem) (a : Args) (R : Reply Unit) (p : Ptr) (m' : Mem) :
    Prop where
  /-- `*bzerror`, if `bzerror` is not null, is the Oracle's code. -/
  code : ∃ c, R.code = some c ∧
    ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c))
  /-- Null, if the Oracle answers no handle. -/
  null : R.handle = none → p = .null
  /-- Or a new `bzFile` that holds the Oracle's handle, one of the function's own allocations. -/
  handleIn : ∀ h, R.handle = some h → ∃ hb, m.size ≤ hb ∧ (∀ n, Begins E m a n → n ≤ hb) ∧
    p = .mem hb 0 ∧ ReadIn L hb a.file a.verbosity (fun b _ => m.size ≤ b) h m' ∧
    Rests L hb a.file a.verbosity h m m'
  /-- `f` holds the Oracle's file, and every other stream what it held. -/
  file : ∀ F, R.file = some F → L.Holds .read a.file F m'
  others : L.Others a.file m m'
  /-- Outside the C library's own bytes only `*bzerror` changes: every object of the caller stays,
  with its size, kind, liveness and address, and the live stack objects are the caller's. -/
  step : L.Step (errBytes a.err) m m'
  /-- **Nothing is lost.** The live objects that the function's own allocations made are the
  Oracle's live allocations: the `bzFile` and the `DState` on success, and none otherwise. -/
  allocs : ∃ (n : Nat) (blocks : List Nat), Begins E m a n ∧ blocks.Nodup ∧
    a.alloc.live + blocks.length = R.alloc.live ∧ (∀ b ∈ blocks, n ≤ b) ∧
    ∀ b, n ≤ b → (Alive m' b ↔ b ∈ blocks)

/-- The handle guarantee for callers that do not need the bound on its bytes. -/
theorem Post.handle {E : Env} {L : Lib} {m m' : Mem} {a : Args} {R : Reply Unit} {p : Ptr}
    (post : Post E L m a R p m') (h : Oracle.Stdio.Handle) (e : R.handle = some h) :
    ∃ hb, m.size ≤ hb ∧ (∀ n, Begins E m a n → n ≤ hb) ∧ p = .mem hb 0 ∧
      ReadRep L hb a.file a.verbosity h m' ∧ Rests L hb a.file a.verbosity h m m' := by
  obtain ⟨hb, le, first, hp, r, rests⟩ := post.handleIn h e
  exact ⟨hb, le, first, hp, r.rep, rests⟩

end Bzip2.Bridge.Fn.BZ2_bzReadOpen

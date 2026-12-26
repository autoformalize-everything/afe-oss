import Bzip2.Bridge.Lifted.Globals
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Bridge.Proofs.Stack
import Bzip2.Oracle.Stdio

/-!
# What the bridge assumes of C's stdio

The stdio functions of `bzlib.c` call `fread`, `fwrite`, `fgetc`, `ungetc`, `ferror`, `fflush`,
`fclose`, `fopen` and `fdopen` through `callExt`, and `bzopen_or_bzdopen` also calls `strcat`,
`strcmp` and `__ctype_b_loc` (`bzlib.c:1414-1424`). `Contract E L` is all that a proof may assume
of them, against `Bzip2.Oracle.Stdio.File`. `Stdio/Meets.lean` proves that it can be met.

## The state is in memory

The bridge has no state but memory, so the C library's state, and what the outside world will do,
are part of it. `Lib` holds the predicates that read them there; the environment supplies it, and
nothing is said about where a `FILE` is or what it contains:

* `L.Holds d f F m`: the stream pointer `f` stands for the oracle's `File` `F`, open in
  direction `d`;
* `L.Own m b i`: byte `i` of object `b` belongs to the C library, its *footprint*;
* `L.Opens src d r m`: `fopen` or `fdopen` of `src` would answer `r` (`Host.opened`);
* `L.Std d f m`: `stdin` (for `.read`) or `stdout` (for `.write`) is the usable pointer `f`;
* `L.Ready m`: the C library is between two calls. A stream that holds a file implies it, and
  so does an answer to `fopen`.

## Choices, and why a real C library meets them

* **One footprint for the library, not one for each file.** A C library links its `FILE`s to each
  other and may keep them in one table, so opening or closing one file may write to another's
  `FILE`. That a call on one file keeps every other is therefore a clause of its own (`Others`).
  Where two streams do influence each other, as two on one file of the disk, the oracle's `File`,
  whose input is fixed, does not describe them: an environment has such a stream hold none.
* **The footprint is a set of bytes.** `setvbuf` can give the library part of an object of the
  caller's. Owning an object as a whole is owning `(b, i)` for every `i`, past its end too.
* **A direction.** C11 gives no result to rely on for output to a stream open for reading only,
  and leaves `fflush` of an input stream undefined (7.21.5.2p2), and the oracle's `File` does not
  say which way it is open. So input calls are for `.read` streams and output calls for `.write`
  streams.
* **`ungetc` only directly after `fgetc`**, of the byte that call returned: C11 7.21.7.10p3
  guarantees one byte of pushback, not two in a row.
* **A closed file.** After `fclose` the pointer may dangle (C11 7.21.3p4), so no clause takes
  a stream whose `File` is `closed`, and it need not be usable. `Holds` of it only records that
  the call was made. A later `fopen` may return the same pointer.
* **Results.** `ferror` gives some nonzero `int`, not 1. The results the library ignores
  (`ungetc`, `fflush`, `fclose`) may be any `int`, even an undefined one.
* **New objects.** A call may allocate (a buffer, a `FILE`): memory may grow, and only the new
  objects may join the footprint.
-/

namespace Bzip2.Bridge.Stdio

open Bzip2.Oracle.Stdio (File)

/-! ## Bytes and regions -/

/-- A set of bytes of memory: byte `i` of object `b`. -/
abbrev Region := Nat → Nat → Prop

/-- No bytes. -/
def Region.none : Region := fun _ _ => False

/-- The `n` bytes from offset `o` of object `b`. -/
def Region.range (b o n : Nat) : Region := fun b' i => b' = b ∧ o ≤ i ∧ i < o + n

/-- The object `o'` is `o` but for its bytes, of which it has as many. -/
structure Shape (o o' : Obj) : Prop where
  size : o'.bytes.size = o.bytes.size
  kind : o'.kind = o.kind
  live : o'.live = o.live
  writable : o'.writable = o.writable
  addr : o'.addr = o.addr

/-- `m'` has the bytes `m` has in the region `R`, in objects of the same shape. -/
structure AgreeOn (R : Region) (m m' : Mem) : Prop where
  size_le : m.size ≤ m'.size
  bytes : ∀ b i o, m[b]? = some o → R b i →
    ∃ o', m'[b]? = some o' ∧ Shape o o' ∧ o'.bytes[i]? = o.bytes[i]?

/-- The bytes from `o` on are the integer bytes `bs`. -/
def BytesAt (x : Obj) (o : Nat) (bs : List (BitVec 8)) : Prop :=
  ∀ i (h : i < bs.length), x.bytes[o + i]? = some (.val bs[i])

/-- The bytes from `o` on are defined and have the values `bs`. -/
def DefinedAt (x : Obj) (o : Nat) (bs : List (BitVec 8)) : Prop :=
  ∀ i (h : i < bs.length), x.bytes[o + i]?.bind Byte.bits = some (bs[i], 255)

/-- The bytes of a `ByteArray`. -/
def bytesOf (a : ByteArray) : List (BitVec 8) := a.data.toList.map UInt8.toBitVec

/-! ## What the environment supplies -/

/-- Which way a stream is open. -/
inductive Dir where
  /-- For input, as `stdin` and `fopen` with `"rb"`. -/
  | read
  /-- For output, as `stdout` and `fopen` with `"wb"`. -/
  | write
  deriving Repr, DecidableEq, Inhabited

/-- The mode string `bzopen_or_bzdopen` builds (`bzlib.c:1420-1421`): `"rb"` or `"wb"`. -/
def Dir.mode : Dir → List (BitVec 8)
  | .read => [114, 98]
  | .write => [119, 98]

/-- The variable that holds the standard stream of this direction. -/
def Dir.stdName : Dir → String
  | .read => "stdin"
  | .write => "stdout"

/-- What is to be opened. -/
inductive Source where
  /-- `fopen` of the file with this name. -/
  | path (name : List (BitVec 8))
  /-- `fdopen` of this descriptor. -/
  | fd (n : BitVec 32)

/-- What memory means to the C library. The environment chooses it; `Contract` says what a proof
may assume of it. -/
structure Lib where
  /-- The C library is between two calls. -/
  Ready : Mem → Prop
  /-- The bytes that belong to the C library, its footprint. -/
  Own : Mem → Region
  /-- The stream pointer stands for the `File`, open in the direction `Dir`. -/
  Holds : Dir → Ptr → File → Mem → Prop
  /-- What opening the source in that direction would give: a file, or `none` if it fails. -/
  Opens : Source → Dir → Option File → Mem → Prop
  /-- The standard stream of the direction is this pointer, and it may be used. -/
  Std : Dir → Ptr → Mem → Prop

namespace Lib

variable (L : Lib)

/-- `[o, o + n)` lies in the live object `x`, number `b`, outside the footprint: the caller's
own bytes, which a call may be given. -/
structure Buf (m : Mem) (b o n : Nat) (x : Obj) : Prop where
  object_at : m[b]? = some x
  live : x.live = true
  fits : o + n ≤ x.bytes.size
  apart : ∀ i, o ≤ i → i < o + n → ¬ L.Own m b i

/-- A C string of the caller's: the bytes `s`, none of them 0, and a 0. -/
structure CStr (m : Mem) (b o : Nat) (x : Obj) (s : List (BitVec 8)) : Prop where
  buf : L.Buf m b o (s.length + 1) x
  bytes : BytesAt x o (s ++ [0])
  nonzero : ∀ c ∈ s, c ≠ 0

/-- What every call does to memory at most, `W` being the bytes it is asked to write. -/
structure Step (W : Region) (m m' : Mem) : Prop where
  /-- The C library is ready for the next call. -/
  ready : L.Ready m'
  /-- No object goes away. -/
  size_le : m.size ≤ m'.size
  /-- Outside the footprint, only the bytes of `W` change. -/
  keeps : ∀ b i o, m[b]? = some o → ¬ L.Own m b i →
    ∃ o', m'[b]? = some o' ∧ Shape o o' ∧ (¬ W b i → o'.bytes[i]? = o.bytes[i]?)
  /-- The footprint grows by new objects only. -/
  own : ∀ b i, L.Own m' b i → L.Own m b i ∨ m.size ≤ b
  /-- The live stack objects are the same. -/
  stack : Mem.Same m m'
  /-- `stdin` and `stdout` are the same usable pointers. -/
  std : ∀ d f, L.Std d f m → L.Std d f m'

/-- Every stream but `f` holds the file it held. -/
def Others (f : Ptr) (m m' : Mem) : Prop :=
  ∀ d g G, g ≠ f → L.Holds d g G m → L.Holds d g G m'

/-- Every stream holds the file it held, and opening gives what it would have given. -/
structure Quiet (m m' : Mem) : Prop where
  holds : ∀ d f F, L.Holds d f F m → L.Holds d f F m'
  opens : ∀ src d r, L.Opens src d r m → L.Opens src d r m'

/-! ## The calls

`call` is the call of the function named, as `callExt` makes it. -/

/-- The `int` `fgetc` returns: the byte, or `EOF` (-1, the value compiled into `bzlib.c:909`). -/
def charOrEof : Option UInt8 → BitVec 32
  | some c => c.toBitVec.setWidth 32
  | none => BitVec.ofInt 32 (-1)

/-- `ferror(f)`: nonzero exactly if the error indicator is set. -/
def Ferror (call : List Val → M Val) : Prop :=
  ∀ d f F m, L.Holds d f F m → F.closed = false →
    ∃ (r : BitVec 32) (m' : Mem), (call [.ptr f]).run m = .ok (.int 32 r, m') ∧
      (r ≠ 0 ↔ F.ferror = true) ∧ L.Holds d f F m' ∧ L.Step .none m m' ∧ L.Others f m m'

/-- `fgetc(f)`: `File.fgetc`. -/
def Fgetc (call : List Val → M Val) : Prop :=
  ∀ f F m, L.Holds .read f F m → F.closed = false →
    ∃ m' : Mem, (call [.ptr f]).run m = .ok (.int 32 (charOrEof F.fgetc.1), m') ∧
      L.Holds .read f F.fgetc.2 m' ∧ L.Step .none m m' ∧ L.Others f m m'

/-- `ungetc(c, f)` in the memory a call of `fgetc(f)` left when it returned the byte `c`:
`File.ungetc`. -/
def Ungetc (fgetc call : List Val → M Val) : Prop :=
  ∀ f F c m m₁, L.Holds .read f F m → F.closed = false → F.fgetc.1 = some c →
    (fgetc [.ptr f]).run m = .ok (.int 32 (charOrEof (some c)), m₁) →
    ∃ (r : Bits 32) (m' : Mem),
      (call [.int 32 (charOrEof (some c)), .ptr f]).run m₁ = .ok (.int 32 r, m') ∧
      L.Holds .read f (F.fgetc.2.ungetc c) m' ∧ L.Step .none m₁ m' ∧ L.Others f m₁ m'

/-- `fread(buf, 1, n, f)`, for `n` writable bytes at `buf`: `File.fread`. Only the bytes read are
written to `buf` (C11 7.21.8.1p2). -/
def Fread (call : List Val → M Val) : Prop :=
  ∀ f F b o x (n : BitVec 64) m, L.Holds .read f F m → F.closed = false →
    L.Buf m b o n.toNat x → x.writable = true →
    ∃ (m' : Mem) (x' : Obj),
      (call [.ptr (.mem b (o : Int)), .int 64 (1 : BitVec 64), .int 64 n, .ptr f]).run m =
        .ok (.int 64 (BitVec.ofNat 64 (F.fread n.toNat).1.size), m') ∧
      m'[b]? = some x' ∧ BytesAt x' o (bytesOf (F.fread n.toNat).1) ∧
      L.Holds .read f (F.fread n.toNat).2 m' ∧
      L.Step (.range b o (F.fread n.toNat).1.size) m m' ∧ L.Others f m m'

/-- `fwrite(buf, 1, n, f)`, for the `n` defined bytes `bs` at `buf`: `File.fwrite`. -/
def Fwrite (call : List Val → M Val) : Prop :=
  ∀ f F b o x (n : BitVec 64) (bs : ByteArray) m, L.Holds .write f F m → F.closed = false →
    L.Buf m b o n.toNat x → bs.size = n.toNat → DefinedAt x o (bytesOf bs) →
    ∃ m' : Mem,
      (call [.ptr (.mem b (o : Int)), .int 64 (1 : BitVec 64), .int 64 n, .ptr f]).run m =
        .ok (.int 64 (BitVec.ofNat 64 (F.fwrite bs).1), m') ∧
      L.Holds .write f (F.fwrite bs).2 m' ∧ L.Step .none m m' ∧ L.Others f m m'

/-- `fflush(f)` of an output stream: `File.fflush`. -/
def Fflush (call : List Val → M Val) : Prop :=
  ∀ f F m, L.Holds .write f F m → F.closed = false →
    ∃ (r : Bits 32) (m' : Mem), (call [.ptr f]).run m = .ok (.int 32 r, m') ∧
      L.Holds .write f F.fflush m' ∧ L.Step .none m m' ∧ L.Others f m m'

/-- `fclose(f)` of a stream that is not `stdin` or `stdout`, which the library never closes
(`bzlib.c:1450`, `bzlib.c:1532`): `File.fclose`. -/
def Fclose (call : List Val → M Val) : Prop :=
  ∀ d f F m, L.Holds d f F m → F.closed = false → F.std = false →
    ∃ (r : Bits 32) (m' : Mem), (call [.ptr f]).run m = .ok (.int 32 r, m') ∧
      L.Holds d f F.fclose m' ∧ L.Step .none m m' ∧ L.Others f m m'

/-- What an open call that answers `r` leaves, `p` being the pointer it returns: null and every
stream as it was, or a stream unlike every open one, which holds the file. -/
def Opened (d : Dir) (p : Ptr) (m m' : Mem) : Option File → Prop
  | none => p = .null ∧ ∀ e g G, L.Holds e g G m → L.Holds e g G m'
  | some F => L.Holds d p { F with std := false } m' ∧ L.Others p m m' ∧
      ∀ e g G, L.Holds e g G m → G.closed = false → g ≠ p

/-- `fopen(path, mode)`, `mode` being the string the C builds. -/
def Fopen (call : List Val → M Val) : Prop :=
  ∀ b o x name b₁ o₁ x₁ d r m, L.CStr m b o x name → L.CStr m b₁ o₁ x₁ d.mode →
    L.Opens (.path name) d r m →
    ∃ (p : Ptr) (m' : Mem),
      (call [.ptr (.mem b (o : Int)), .ptr (.mem b₁ (o₁ : Int))]).run m = .ok (.ptr p, m') ∧
      L.Opened d p m m' r ∧ L.Step .none m m'

/-- `fdopen(fd, mode)`, `mode` being the string the C builds. -/
def Fdopen (call : List Val → M Val) : Prop :=
  ∀ (fd : BitVec 32) b₁ o₁ x₁ d r m, L.CStr m b₁ o₁ x₁ d.mode → L.Opens (.fd fd) d r m →
    ∃ (p : Ptr) (m' : Mem),
      (call [.int 32 fd, .ptr (.mem b₁ (o₁ : Int))]).run m = .ok (.ptr p, m') ∧
      L.Opened d p m m' r ∧ L.Step .none m m'

/-- `strcat(dst, src)` (C11 7.24.3.1), with room for the result and no overlap: `src` and its 0
go over the 0 of `dst`, which it returns. -/
def Strcat (call : List Val → M Val) : Prop :=
  ∀ b o x s b₁ o₁ x₁ t m, L.Ready m → L.CStr m b o x s → L.CStr m b₁ o₁ x₁ t →
    L.Buf m b o (s.length + t.length + 1) x → x.writable = true →
    (b₁ = b → o₁ + t.length < o ∨ o + s.length + t.length < o₁) →
    ∃ (m' : Mem) (x' : Obj),
      (call [.ptr (.mem b (o : Int)), .ptr (.mem b₁ (o₁ : Int))]).run m =
        .ok (.ptr (.mem b (o : Int)), m') ∧
      m'[b]? = some x' ∧ BytesAt x' (o + s.length) (t ++ [0]) ∧ L.Quiet m m' ∧
      L.Step (.range b (o + s.length) (t.length + 1)) m m'

/-- `strcmp(a, b)` (C11 7.24.4.2): 0 exactly if the strings are equal, all that `bzlib.c:1424`
asks. -/
def Strcmp (call : List Val → M Val) : Prop :=
  ∀ b o x s b₁ o₁ x₁ t m, L.Ready m → L.CStr m b o x s → L.CStr m b₁ o₁ x₁ t →
    ∃ (r : BitVec 32) (m' : Mem),
      (call [.ptr (.mem b (o : Int)), .ptr (.mem b₁ (o₁ : Int))]).run m = .ok (.int 32 r, m') ∧
      (r = 0 ↔ s = t) ∧ L.Quiet m m' ∧ L.Step .none m m'

/-- `__ctype_b_loc()`, which `isdigit` is compiled to: a pointer to a pointer to a table of 16-bit
entries, whose bit 2048 says of an `unsigned char` whether it is a decimal digit (C11 7.4.1.5).
The accesses are the ones the lifted code makes (`gep`, `load`). -/
def CtypeB (call : List Val → M Val) : Prop :=
  ∀ m, L.Ready m → ∃ (q t : Ptr) (m' : Mem), (call []).run m = .ok (.ptr q, m') ∧
    (loadPtr q 8).run m' = .ok (t, m') ∧
    (∀ c : Nat, c < 256 → ∃ (e : Ptr) (v : BitVec 16),
      (gep t [(c : Int) * 2]).run m' = .ok (e, m') ∧
      (load 16 e 2).run m' = .ok ((v : Bits 16), m') ∧
      (v &&& 2048 ≠ 0 ↔ 48 ≤ c ∧ c ≤ 57)) ∧
    L.Quiet m m' ∧ L.Step .none m m'

end Lib

/-! ## The contract -/

/-- What a proof may assume of the C library behind `E`, whose state `L` reads in memory. -/
structure Contract (E : Env) (L : Lib) : Prop where
  /-- A stream belongs to a library that is ready. -/
  holds_ready : ∀ {d f F m}, L.Holds d f F m → L.Ready m
  /-- So does an answer to `fopen`. -/
  opens_ready : ∀ {src d r m}, L.Opens src d r m → L.Ready m
  /-- A stream that is not closed is a usable pointer and not null. -/
  holds_usable : ∀ {d f F m}, L.Holds d f F m → F.closed = false → Usable m f ∧ f ≠ .null
  /-- A file that is about to be opened is not closed. -/
  opens_open : ∀ {src d F m}, L.Opens src d (some F) m → F.closed = false
  /-- `File.std` says whether the stream is `stdin` or `stdout`. -/
  std_iff : ∀ {d f F m}, L.Holds d f F m → F.closed = false →
    (F.std = true ↔ ∃ e, L.Std e f m)
  /-- The variables `stdin` and `stdout`, as the lifted code reads them. -/
  std_load : ∀ {d f m}, L.Std d f m →
    (loadPtr (E.glob d.stdName) 8).run m = .ok (f, m) ∧ Usable m f
  /-- The footprint lies in the objects there are, so a new object is apart from it. -/
  own_lt : ∀ {m b i}, L.Ready m → L.Own m b i → b < m.size
  /-- The library's own globals are apart from the footprint. -/
  own_globals : ∀ {m b o}, L.Ready m → ∀ g ∈ Globals.all, E.glob g.name = .mem b o →
    ∀ i, ¬ L.Own m b i
  /-- What the state says depends on the footprint only: after any change outside it (a store to
  the library's objects, a new object, the end of one) everything still holds. -/
  frame : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m'
  /-- So does what opening would give, unless the caller allocates: `fopen` allocates too, and may
  then fail for want of memory. Between its entry and the call `bzopen_or_bzdopen` only makes
  stack objects. -/
  frame_opens : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    (∀ b x, m.size ≤ b → m'[b]? = some x → x.kind = .stack) →
    ∀ src d r, L.Opens src d r m → L.Opens src d r m'
  ferror : L.Ferror fun args => callExt E "ferror" args
  fgetc : L.Fgetc fun args => callExt E "fgetc" args
  ungetc : L.Ungetc (fun args => callExt E "fgetc" args) fun args => callExt E "ungetc" args
  fread : L.Fread fun args => callExt E "fread" args
  fwrite : L.Fwrite fun args => callExt E "fwrite" args
  fflush : L.Fflush fun args => callExt E "fflush" args
  fclose : L.Fclose fun args => callExt E "fclose" args
  fopen : L.Fopen fun args => callExt E "fopen" args
  fdopen : L.Fdopen fun args => callExt E "fdopen" args
  strcat : L.Strcat fun args => callExt E "strcat" args
  strcmp : L.Strcmp fun args => callExt E "strcmp" args
  ctypeB : L.CtypeB fun args => callExt E "__ctype_b_loc" args

/-- Memory before a call of `BZ2_bzopen` or `BZ2_bzdopen` on the oracle's host `H`: `stdin` and
`stdout` are two streams that hold its standard files, and opening `src` gives `H.opened`. -/
def Lib.HostIs (L : Lib) (H : Oracle.Stdio.Host) (src : Source) (d : Dir) (m : Mem) : Prop :=
  ∃ i o, i ≠ o ∧ L.Std .read i m ∧ L.Std .write o m ∧
    L.Holds .read i { H.stdin with std := true } m ∧
    L.Holds .write o { H.stdout with std := true } m ∧ L.Opens src d H.opened m

/-! ## Using it -/

theorem Shape.refl (o : Obj) : Shape o o := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Objects of one shape with the same bytes are equal. -/
theorem Shape.eq {o o' : Obj} (h : Shape o o') (hb : ∀ i : Nat, o'.bytes[i]? = o.bytes[i]?) :
    o' = o := by
  obtain ⟨_, hk, hl, hw, ha⟩ := h
  have : o'.bytes = o.bytes := Array.ext_getElem? hb
  cases o; cases o'; simp_all

theorem lt_size {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : b < m.size := by
  by_contra hn
  simp [Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at h

theorem getElem?_set! {α : Type} (a : Array α) {b : Nat} (x : α) (h : b < a.size) (c : Nat) :
    (a.set! b x)[c]? = if c = b then some x else a[c]? := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hc : b = c
  · subst hc; simp [h]
  · simp [hc, Ne.symm hc]

theorem length_bytesOf (a : ByteArray) : (bytesOf a).length = a.size := by
  rw [bytesOf, List.length_map, Array.length_toList]
  rfl

/-- Byte `i` after a write. -/
theorem getElem?_writeBytes (bs : List Byte) : ∀ (a : Array Byte) (o i : Nat),
    o + bs.length ≤ a.size → (writeBytes a o bs)[i]? =
      if o ≤ i ∧ i < o + bs.length then bs[i - o]? else a[i]? := by
  induction bs with
  | nil => intro a o i _; simp [writeBytes]
  | cons c bs ih =>
    intro a o i h
    simp only [List.length_cons] at h
    rw [writeBytes, ih _ _ _ (by simp; omega), getElem?_set! _ _ (by omega)]
    by_cases h1 : i = o
    · subst h1; simp
    · by_cases h2 : o + 1 ≤ i
      · obtain ⟨k, rfl⟩ : ∃ k, i = o + 1 + k := ⟨i - (o + 1), by omega⟩
        have e1 : o + 1 + k - (o + 1) = k := by omega
        have e2 : o + 1 + k - o = k + 1 := by omega
        simp only [e1, e2, List.getElem?_cons_succ, List.length_cons, h1, ite_false]
        by_cases h3 : k < bs.length
        · rw [ite_pos (by omega), ite_pos (by omega)]
        · rw [ite_neg (by omega), ite_neg (by omega)]
      · rw [ite_neg (by omega), ite_neg h1, ite_neg (by simp only [List.length_cons]; omega)]

namespace Lib.Step

variable {L : Lib} {W : Region} {m m' : Mem}

/-- What was apart from the footprint still is. -/
theorem apart (h : L.Step W m m') {b i : Nat} (hb : b < m.size) (ha : ¬ L.Own m b i) :
    ¬ L.Own m' b i := fun ho => (h.own b i ho).elim ha (fun hge => absurd hb (by omega))

/-- An object apart from the footprint in which nothing was to be written is as it was. -/
theorem object (h : L.Step W m m') {b : Nat} {o : Obj} (ho : m[b]? = some o)
    (ha : ∀ i, ¬ L.Own m b i) (hw : ∀ i, ¬ W b i) : m'[b]? = some o := by
  obtain ⟨o', h', hs, -⟩ := h.keeps b 0 o ho (ha 0)
  rw [h', hs.eq fun i => ?_]
  obtain ⟨o₂, h₂, -, he⟩ := h.keeps b i o ho (ha i)
  rw [h'] at h₂
  cases h₂
  exact he (hw i)

/-- An object apart from the footprint in which the bytes `bs` were to be written at `o` (`fread`,
`strcat`) is as it was but for them. -/
theorem written {b o : Nat} {x x' : Obj} {bs : List (BitVec 8)}
    (h : L.Step (.range b o bs.length) m m') (hx : m[b]? = some x) (hx' : m'[b]? = some x')
    (ha : ∀ i, ¬ L.Own m b i) (hfit : o + bs.length ≤ x.bytes.size) (hbs : BytesAt x' o bs) :
    x' = { x with bytes := writeBytes x.bytes o (bs.map .val) } := by
  obtain ⟨y, hy, hs, -⟩ := h.keeps b 0 x hx (ha 0)
  rw [hx'] at hy
  cases hy
  have hs' : Shape { x with bytes := writeBytes x.bytes o (bs.map .val) } x' :=
    ⟨by rw [hs.size, StackNeutral.writeBytes_size], hs.kind, hs.live, hs.writable, hs.addr⟩
  refine hs'.eq fun i => ?_
  rw [getElem?_writeBytes _ _ _ _ (by simpa using hfit)]
  by_cases hi : o ≤ i ∧ i < o + bs.length
  · obtain ⟨k, rfl⟩ : ∃ k, i = o + k := ⟨i - o, by omega⟩
    have hk : k < bs.length := by omega
    rw [ite_pos (by simpa using hi), hbs k hk]
    simp [hk]
  · rw [ite_neg (by simpa using hi)]
    obtain ⟨y, hy, -, he⟩ := h.keeps b i x hx (ha i)
    rw [hx'] at hy
    cases hy
    exact he fun hw => hi hw.2

/-- One call after another. -/
theorem trans {W' : Region} {m₂ : Mem} (h : L.Step W m m') (h' : L.Step W' m' m₂) :
    L.Step (fun b i => W b i ∨ W' b i) m m₂ where
  ready := h'.ready
  size_le := Nat.le_trans h.size_le h'.size_le
  keeps b i o ho ha := by
    obtain ⟨o₁, h₁, s₁, e₁⟩ := h.keeps b i o ho ha
    obtain ⟨o₂, h₂, s₂, e₂⟩ := h'.keeps b i o₁ h₁ (h.apart (lt_size ho) ha)
    exact ⟨o₂, h₂, ⟨s₂.size.trans s₁.size, s₂.kind.trans s₁.kind, s₂.live.trans s₁.live,
      s₂.writable.trans s₁.writable, s₂.addr.trans s₁.addr⟩,
      fun hn => (e₂ fun hw => hn (.inr hw)).trans (e₁ fun hw => hn (.inl hw))⟩
  own b i ho := (h'.own b i ho).elim (h.own b i) fun hge => .inr (Nat.le_trans h.size_le hge)
  stack := h.stack.trans h'.stack
  std d f hs := h'.std d f (h.std d f hs)

/-- A call that writes less writes no more. -/
theorem mono {W' : Region} (h : L.Step W m m') (hw : ∀ b i, W b i → W' b i) : L.Step W' m m' :=
  { h with
    keeps := fun b i o ho ha =>
      let ⟨o', h', hs, he⟩ := h.keeps b i o ho ha
      ⟨o', h', hs, fun hn => he fun hw' => hn (hw b i hw')⟩ }

/-- Two calls that write nothing of the caller's. -/
theorem trans_none {m₂ : Mem} (h : L.Step .none m m') (h' : L.Step .none m' m₂) :
    L.Step .none m m₂ :=
  (h.trans h').mono fun _ _ hw => hw.elim id id

end Lib.Step

theorem Lib.Others.trans {L : Lib} {f : Ptr} {m m₁ m₂ : Mem} (h : L.Others f m m₁)
    (h' : L.Others f m₁ m₂) : L.Others f m m₂ :=
  fun d g G hg hh => h' d g G hg (h d g G hg hh)

/-- Replacing an object apart from the footprint (a store, `free`) keeps what the footprint
says. -/
theorem AgreeOn.set! {R : Region} {m : Mem} {b : Nat} (x : Obj) (hb : ∀ i, ¬ R b i) :
    AgreeOn R m (m.set! b x) where
  size_le := by simp
  bytes c i o ho hr := by
    have hc : c ≠ b := fun h => hb i (h ▸ hr)
    refine ⟨o, ?_, Shape.refl o, rfl⟩
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_neg (Ne.symm hc), ho]

/-- Writing bytes apart from the footprint keeps what the footprint says, also in an object that
is partly in it. -/
theorem AgreeOn.write {R : Region} {m : Mem} {b o : Nat} {x : Obj} {bs : List Byte}
    (hx : m[b]? = some x) (hfit : o + bs.length ≤ x.bytes.size)
    (ha : ∀ i, o ≤ i → i < o + bs.length → ¬ R b i) :
    AgreeOn R m (m.set! b { x with bytes := writeBytes x.bytes o bs }) where
  size_le := by simp
  bytes c i y hy hr := by
    rw [getElem?_set! _ _ (lt_size hx)]
    by_cases hc : c = b
    · subst hc
      rw [hx] at hy
      cases hy
      refine ⟨_, ite_pos rfl, ⟨StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [getElem?_writeBytes _ _ _ _ hfit, ite_neg fun h => ha i h.1 h.2 hr]
    · exact ⟨y, by rw [ite_neg hc, hy], Shape.refl y, rfl⟩

/-- A new object (`malloc`, `alloca`) keeps what the footprint says. -/
theorem AgreeOn.push {R : Region} (m : Mem) (x : Obj) : AgreeOn R m (m.push x) where
  size_le := by simp
  bytes c i o ho _ := by
    refine ⟨o, ?_, Shape.refl o, rfl⟩
    rw [Array.getElem?_push, ite_neg (Nat.ne_of_lt (lt_size ho)), ho]

/-- The contract depends on `E` only through the addresses of globals and the external calls. -/
theorem Contract.congr {E E' : Env} {L : Lib} (h : Contract E L) (hg : E'.glob = E.glob)
    (hc : ∀ f ∈ ["ferror", "fgetc", "ungetc", "fread", "fwrite", "fflush", "fclose", "fopen",
      "fdopen", "strcat", "strcmp", "__ctype_b_loc"],
      ∀ args, callExt E' f args = callExt E f args) :
    Contract E' L := by
  have e (f) (hf) : (fun args => callExt E' f args) = fun args => callExt E f args :=
    funext (hc f hf)
  exact {
    holds_ready := h.holds_ready
    opens_ready := h.opens_ready
    holds_usable := h.holds_usable
    opens_open := h.opens_open
    std_iff := h.std_iff
    std_load := by rw [hg]; exact h.std_load
    own_lt := h.own_lt
    own_globals := by rw [hg]; exact h.own_globals
    frame := h.frame
    frame_opens := h.frame_opens
    ferror := by rw [e _ (by simp)]; exact h.ferror
    fgetc := by rw [e _ (by simp)]; exact h.fgetc
    ungetc := by rw [e _ (by simp), e _ (by simp)]; exact h.ungetc
    fread := by rw [e _ (by simp)]; exact h.fread
    fwrite := by rw [e _ (by simp)]; exact h.fwrite
    fflush := by rw [e _ (by simp)]; exact h.fflush
    fclose := by rw [e _ (by simp)]; exact h.fclose
    fopen := by rw [e _ (by simp)]; exact h.fopen
    fdopen := by rw [e _ (by simp)]; exact h.fdopen
    strcat := by rw [e _ (by simp)]; exact h.strcat
    strcmp := by rw [e _ (by simp)]; exact h.strcmp
    ctypeB := by rw [e _ (by simp)]; exact h.ctypeB }

end Bzip2.Bridge.Stdio

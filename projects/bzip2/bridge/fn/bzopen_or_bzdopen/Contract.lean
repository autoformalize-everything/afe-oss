import fn.bzopen_or_bzdopen.Lifted
import fn.BZ2_bzReadOpen.Spec
import fn.BZ2_bzWriteOpen.Spec

/-!
# `bzopen_or_bzdopen`: what it takes and what it leaves (`bzlib.c:1386-1454`)

`Pre` is what a call assumes, for every mode string and both ways to open. `Post` is what it
leaves, by what the Oracle's `Stdio.openMode` answers.

* **Strings.** A C string is the list of its bytes before the 0. `text` is the Oracle's `String` of
  such a list, one character for each byte, so every C string has one, UTF-8 or not.
* **Up to the inner open.** `opening` is the calls of the function up to the one that gives the
  stream, in order: its three stack objects, `memset`, `__ctype_b_loc` for each character that is
  not `r`, `w` or `s`, `strcat` twice, `strcmp`, and `fopen` or `fdopen`. It says in which memory
  the inner open is called.
* **The allocator.** `malloc` decides which allocation fails; the Oracle's `Alloc` is told.
  `mallocFailure` is the number of the inner open's allocations that succeed before the first that
  fails, and `Pending` says that the Oracle's allocator has that failure pending.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract AgreeOn BytesAt Dir Source)
open Bzip2.Oracle.Stdio (File Handle Host Mode Reply parseMode emptyPath)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)

/-! ## The arguments -/

/-- The Oracle's `String` for the C string `s`: a character for each byte. -/
def text (s : List (BitVec 8)) : String := String.ofList (s.map fun c => Char.ofNat c.toNat)

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `path`, and the string there: `none` for a null `path`. Only `BZ2_bzopen` has one. -/
  pathPtr : Ptr
  path : Option (List (BitVec 8))
  /-- `fd`. -/
  fd : BitVec 32
  /-- `mode`, and the string there: `none` for a null `mode`. -/
  modePtr : Ptr
  mode : Option (List (BitVec 8))
  /-- `open_mode`: 0 for `BZ2_bzopen`, and anything else for `BZ2_bzdopen`. -/
  openMode : BitVec 32
  /-- The Oracle's outside world: `stdin`, `stdout`, and what `fopen` or `fdopen` gives. -/
  host : Host
  /-- The Oracle's allocator: it says which allocation fails, if one does. -/
  alloc : Alloc

namespace Args

variable (a : Args)

/-- The arguments, as the C function takes them. -/
def vals : List Val :=
  [.ptr a.pathPtr, .int 32 (Bits.ofBitVec a.fd), .ptr a.modePtr, .int 32 (Bits.ofBitVec a.openMode)]

/-- What the Oracle reads in the mode string. -/
def parsed : Mode := parseMode (text (a.mode.getD []))

/-- Whether the call uses `stdin` or `stdout` (`bzlib.c:1423-1425`): the Oracle's test. -/
def std : Bool := a.openMode == 0 && emptyPath (a.path.map text)

/-- The file the inner open is given, as in the Oracle: `none` if there is none to be had. -/
def file : Option File :=
  if a.std then some { (if a.parsed.writing then a.host.stdout else a.host.stdin) with std := true }
  else a.host.opened.map ({ · with std := false })

/-- Which way the stream is opened. -/
def dir : Dir := if a.parsed.writing then .write else .read

/-- What is opened, if it is not `stdin` or `stdout`. -/
def source : Source := if a.openMode = 0 then .path (a.path.getD []) else .fd a.fd

end Args

/-! ## The C library -/

/-- What the function needs of the C library's stdio: the contract's clauses for its own calls and
for `ferror`, which both inner opens call, and what the contract says of streams and of the
footprint. -/
structure Callees (E : Env) (L : Lib) : Prop where
  holds_ready : ∀ {d f F m}, L.Holds d f F m → L.Ready m
  holds_usable : ∀ {d f F m}, L.Holds d f F m → F.closed = false → Usable m f ∧ f ≠ .null
  opens_open : ∀ {src d F m}, L.Opens src d (some F) m → F.closed = false
  std_iff : ∀ {d f F m}, L.Holds d f F m → F.closed = false → (F.std = true ↔ ∃ e, L.Std e f m)
  std_load : ∀ {d f m}, L.Std d f m →
    (loadPtr (E.glob d.stdName) 8).run m = .ok (f, m) ∧ Usable m f
  own_lt : ∀ {m b i}, L.Ready m → L.Own m b i → b < m.size
  own_globals : ∀ {m b o}, L.Ready m → ∀ g ∈ Globals.all, E.glob g.name = .mem b o →
    ∀ i, ¬ L.Own m b i
  frame : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m'
  frame_opens : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    (∀ b x, m.size ≤ b → m'[b]? = some x → x.kind = .stack) →
    ∀ src d r, L.Opens src d r m → L.Opens src d r m'
  ferror : L.Ferror fun args => callExt E "ferror" args
  fclose : L.Fclose fun args => callExt E "fclose" args
  fopen : L.Fopen fun args => callExt E "fopen" args
  fdopen : L.Fdopen fun args => callExt E "fdopen" args
  strcat : L.Strcat fun args => callExt E "strcat" args
  strcmp : L.Strcmp fun args => callExt E "strcmp" args
  ctypeB : L.CtypeB fun args => callExt E "__ctype_b_loc" args

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {L : Lib} (h : Contract E L) : Callees E L :=
  { h with }

/-- What `BZ2_bzReadOpen` needs of the C library. -/
theorem Callees.read {E : Env} {L : Lib} (h : Callees E L) : BZ2_bzReadOpen.Callees E L :=
  ⟨h.ferror, h.holds_usable, h.own_lt, h.frame⟩

/-- What `BZ2_bzWriteOpen` needs of it. -/
theorem Callees.write {E : Env} {L : Lib} (h : Callees E L) : BZ2_bzWriteOpen.Callees E L where
  holds_ready := h.holds_ready
  frame := h.frame
  ferror := h.ferror
  holds_usable := h.holds_usable
  own_lt := h.own_lt
  own_globals := h.own_globals

/-! ## Up to the inner open -/

/-- The calls of the loop over the mode string (`bzlib.c:1405-1419`): `isdigit`, which is a call of
`__ctype_b_loc`, for each character that is not `r`, `w` or `s`. -/
def scan (E : Env) : List (BitVec 8) → M Unit
  | [] => pure ()
  | c :: s =>
    if c = 114 ∨ c = 119 ∨ c = 115 then scan E s
    else do
      let _ ← callExt E "__ctype_b_loc" []
      scan E s

/-- The literal `"w"` or `"r"` (`bzlib.c:1420`). -/
def letter (E : Env) (writing : Bool) : Ptr :=
  if writing then E.glob "bzlib.c:.str.6" else E.glob "bzlib.c:.str.7"

/-- `bzlib.c:1393-1421`: the stack objects, with `mode2` zeroed, the loop over the mode string, and
the two calls of `strcat`. The result is `mode2`. -/
def building (E : Env) (a : Args) : M Ptr := do
  let _ ← alloca E 4
  let _ ← alloca E 5000
  let mode2 ← alloca E 10
  memset mode2 (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec (10 : BitVec 64))
  scan E (a.mode.getD [])
  let _ ← callExt E "strcat" [.ptr mode2, .ptr (letter E a.parsed.writing)]
  let _ ← callExt E "strcat" [.ptr mode2, .ptr (E.glob "bzlib.c:.str.8")]
  pure mode2

/-- `bzlib.c:1423-1436`: `strcmp` for a path, and the stream: the variable `stdin` or `stdout`, or
what `fopen` or `fdopen` returns. -/
def choosing (E : Env) (a : Args) (mode2 : Ptr) : M Ptr :=
  if a.openMode = 0 then
    match a.path with
    | none => loadPtr (E.glob a.dir.stdName) 8
    | some name => do
      let _ ← callExt E "strcmp" [.ptr a.pathPtr, .ptr (E.glob "bzlib.c:.str.9")]
      if name = [] then loadPtr (E.glob a.dir.stdName) 8
      else callExt E "fopen" [.ptr a.pathPtr, .ptr mode2] >>= Val.asPtr
  else callExt E "fdopen" [.int 32 (Bits.ofBitVec a.fd), .ptr mode2] >>= Val.asPtr

/-- The two together: the result is `fp`, and the memory is the one in which the inner open is
called, if `fp` is not null. -/
def opening (E : Env) (a : Args) : M Ptr := building E a >>= choosing E a

/-! ## The inner open and its allocations -/

/-- `blockSize100k` as `BZ2_bzWriteOpen` gets it (`bzlib.c:1441-1442`). -/
def level (a : Args) : BitVec 32 := BitVec.ofNat 32 (min (max a.parsed.blockSize100k 1) 9)

/-- The call of `BZ2_bzReadOpen` (`bzlib.c:1446-1447`) on the stream `f`, from a memory whose
objects `n` and `n + 1` are `bzerr` and `unused`. -/
def readArgs (a : Args) (n : Nat) (f : Ptr) : BZ2_bzReadOpen.Args where
  err := some (n, 0)
  file := f
  oracleFile := a.file
  verbosity := 0
  small := if a.parsed.small then 1 else 0
  unused := .mem (n + 1) 0
  ub := n + 1
  uo := 0
  bytes := some .empty
  nUnused := 0
  alloc := a.alloc

/-- The inner open (`bzlib.c:1439-1448`) on the stream `f`. -/
def innerOpen (E : Env) (a : Args) (n : Nat) (f : Ptr) : M Val :=
  if a.parsed.writing then
    E.call "BZ2_bzWriteOpen" (BZ2_bzWriteOpen.callArgs (some ⟨n, 0⟩) f (level a) 0 30)
  else E.call "BZ2_bzReadOpen" (readArgs a n f).vals

/-- How many of the two allocations of `BZ2_bzReadOpen` succeed before the first that fails, for a
call on `f` in the memory `m`: the `bzFile` (`bzlib.c:1113`), in the memory `ferror` leaves, and the
`DState` (`bzlib.c:508`). `none` if neither fails. -/
def readFailure (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (err : Option (Nat × Nat)) (f : Ptr) (m : Mem) : Option Nat :=
  match (callExt E "ferror" [.ptr f]).run (BZ2_bzReadOpen.setErr m err 0) with
  | .ok (_, m1) =>
    if ok m1 5104 = false then some 0
    else if ok (BZ2_bzReadOpen.atState m1 err f (place m1 5104)) 64144 = false then some 1
    else none
  | .error _ => none

/-- **Which allocation fails first**, for a call from the memory `m`: how many of the inner open's
calls of `malloc` succeed before it. `none` if none fails. -/
def mallocFailure (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat) (a : Args)
    (m : Mem) : Option Nat :=
  match (opening E a).run m with
  | .ok (f, m1) =>
    if a.parsed.writing then
      BZ2_bzWriteOpen.mallocFailure E ok (fun m n => some (place m n)) (some ⟨m.size, 0⟩) f
        (level a) m1
    else readFailure E ok place (some (m.size, 0)) f m1
  | .error _ => none

/-- The Oracle's allocator has the failure `x` pending, or, if `x` is none, no failure within the
next `n` allocations. -/
def Pending (n : Nat) (a : Alloc) (x : Option Nat) : Prop :=
  a.failIn = x ∨ x = none ∧ ∃ k, a.failIn = some (k + n)

/-! ## Before the call -/

/-- The string `s` is at `name`, one of the library's literals. -/
def Literal (E : Env) (m : Mem) (name : String) (s : List (BitVec 8)) : Prop :=
  ∃ (b o : Nat) (x : Obj), E.glob name = .mem b (o : Int) ∧ m[b]? = some x ∧ x.live = true ∧
    o + (s.length + 1) ≤ x.bytes.size ∧ BytesAt x o (s ++ [0])

/-- `p` is null for `none`, and else points to the C string, none of whose bytes is the C
library's. -/
def StringArg (L : Lib) (m : Mem) (p : Ptr) : Option (List (BitVec 8)) → Prop
  | none => p = .null
  | some s => ∃ (b o : Nat) (x : Obj), p = .mem b (o : Int) ∧ L.CStr m b o x s

/-- **What a call assumes.** With a null `mode` only the first two fields say anything. -/
structure Pre (E : Env) (L : Lib) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat) (m : Mem)
    (a : Args) : Prop where
  /-- The C library is between two calls. -/
  ready : L.Ready m
  /-- `mode` is null or a C string. -/
  mode : StringArg L m a.modePtr a.mode
  /-- So is `path`, for `BZ2_bzopen`. `BZ2_bzdopen` does not look at it. -/
  path : a.mode ≠ none → a.openMode = 0 → StringArg L m a.pathPtr a.path
  /-- The four literals of `bzlib.c:1420-1424` are in place. -/
  w : a.mode ≠ none → Literal E m "bzlib.c:.str.6" [119]
  r : a.mode ≠ none → Literal E m "bzlib.c:.str.7" [114]
  b : a.mode ≠ none → Literal E m "bzlib.c:.str.8" [98]
  empty : a.mode ≠ none → Literal E m "bzlib.c:.str.9" []
  /-- And the CRC table (`crctable.c`), which a writing handle refers to. -/
  table : a.mode ≠ none → ∃ tb tof ot, add_pair_to_block.Table E.glob m m.size tb tof ot
  /-- `stdin` and `stdout` are usable pointers. -/
  std : a.mode ≠ none → (∃ i, L.Std .read i m) ∧ ∃ o, L.Std .write o m
  /-- If the call is for one of them, it holds the host's file, which is not closed. -/
  stream : a.mode ≠ none → a.std = true → ∀ F, a.file = some F →
    F.closed = false ∧ ∃ f, L.Std a.dir f m ∧ L.Holds a.dir f F m
  /-- If not, opening the path or the descriptor gives what the host says. -/
  opens : a.mode ≠ none → a.std = false → L.Opens a.source a.dir a.host.opened m
  /-- The Oracle's allocator has its failure where `malloc` first fails, if the call gets as far as
  `malloc`: `BZ2_bzWriteOpen` calls it at most five times and `BZ2_bzReadOpen` twice. -/
  alloc : a.mode ≠ none → (∀ F, a.file = some F → F.ferror = false) → a.file ≠ none →
    Pending (if a.parsed.writing then 5 else 2) a.alloc (mallocFailure E ok place a m)

/-- What the Oracle's `Host` says of memory (`Lib.HostIs`), and that its standard files are not
closed, gives the fields about streams. -/
theorem streams_of_hostIs {L : Lib} {m : Mem} {a : Args} (h : L.HostIs a.host a.source a.dir m)
    (hi : a.host.stdin.closed = false) (ho : a.host.stdout.closed = false) :
    ((∃ i, L.Std .read i m) ∧ ∃ o, L.Std .write o m) ∧
      (a.std = true → ∀ F, a.file = some F →
        F.closed = false ∧ ∃ f, L.Std a.dir f m ∧ L.Holds a.dir f F m) ∧
      (a.std = false → L.Opens a.source a.dir a.host.opened m) := by
  obtain ⟨i, o, -, si, so, fi, fo, op⟩ := h
  refine ⟨⟨⟨i, si⟩, o, so⟩, fun e F hF => ?_, fun _ => op⟩
  unfold Args.file at hF
  rw [e, ite_eq_left rfl] at hF
  cases hF
  unfold Args.dir
  cases a.parsed.writing
  · exact ⟨hi, i, si, fi⟩
  · exact ⟨ho, o, so, fo⟩

/-! ## After the call -/

/-- The pointer `p` that is returned, and the blocks `own` that belong to it: null and none, or the
Oracle's handle in memory, on the stream `f`. The two relations are the ones that the other write
functions and read functions take. The verbosity is 0 (`bzlib.c:1396`). -/
def HandleAt (E : Env) (L : Lib) (f p : Ptr) (own : List Nat) (m' : Mem) : Option Handle → Prop
  | none => p = .null ∧ own = []
  | some h => (∃ Y w, p = BZ2_bzWriteOpen.handlePtr Y ∧ own = BZ2_bzWriteOpen.blocks Y ∧
        BZ2_bzWriteOpen.WriteRep E L Y f h w m' ∧ Y.verbosity = 0) ∨
      ∃ hb s, h.strm = .decompress s ∧ p = .mem hb 0 ∧ hb ∈ own ∧
        BZ2_bzReadOpen.ReadRep L hb f 0 h m'

/-- Object `b`, which is new since the call began in `m`, was not made by a call of `malloc` of the
inner open: it was there when these began (before the inner open, or when its `ferror` returned), or
it was not when the inner open returned, or it was the C library's then. -/
def Foreign (E : Env) (L : Lib) (a : Args) (m : Mem) (b : Nat) : Prop :=
  ∃ f m1, (opening E a).run m = .ok (f, m1) ∧ (b < m1.size ∨
    (∃ r m2, (callExt E "ferror" [.ptr f]).run (BZ2_bzReadOpen.setErr m1 (some (m.size, 0)) 0) =
      .ok (r, m2) ∧ b < m2.size) ∨
    ∃ r m2, (innerOpen E a m.size f).run m1 = .ok (r, m2) ∧ (m2.size ≤ b ∨ ∃ i, L.Own m2 b i))

/-- What is left of the streams, for the file `R` of the Oracle's reply and the stream `f`. -/
def StreamAt (L : Lib) (a : Args) (m m' : Mem) (f : Ptr) : Option File → Prop
  -- Nothing was opened: every stream holds what it held.
  | none => ∀ d g G, L.Holds d g G m → L.Holds d g G m'
  -- `f` holds the file, closed or not as the Oracle says, and every other stream what it held. It
  -- is `stdin` or `stdout`, or a stream unlike every one that was open.
  | some F => L.Holds a.dir f F m' ∧ L.Others f m m' ∧
      if a.std then L.Std a.dir f m
      else ∀ d g G, L.Holds d g G m → G.closed = false → g ≠ f

/-- **What a call leaves**, for the Oracle's reply `R`: the pointer `p` and the memory `m'`. -/
structure Post (E : Env) (L : Lib) (m : Mem) (a : Args) (R : Reply Unit) (p : Ptr) (m' : Mem) :
    Prop where
  /-- The stream, the pointer, and what is allocated: the live objects that `malloc` made for the
  call are the handle's blocks, as many as the Oracle has allocations more than before. -/
  result : ∃ f own, StreamAt L a m m' f R.file ∧ HandleAt E L f p own m' R.handle ∧
    R.alloc.live = a.alloc.live + own.length ∧ (∀ b ∈ own, m.size ≤ b ∧ Alive m' b) ∧
    ∀ b, m.size ≤ b → Alive m' b → b ∈ own ∨ Foreign E L a m b
  /-- No byte of the caller's changes. Every object of the caller stays, with its size, kind,
  liveness and address, and the live stack objects are the caller's. -/
  step : L.Step .none m m'

end Bzip2.Bridge.Fn.bzopen_or_bzdopen

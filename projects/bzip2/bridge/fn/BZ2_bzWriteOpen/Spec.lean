import fn.BZ2_bzWriteOpen.Success

/-!
# The contract of `BZ2_bzWriteOpen` (`bzlib.c:916-959`)

`Pre`: what a call assumes of memory. `FullPost`: what it leaves, for the `Reply` of the Oracle's
`Stdio.writeOpen`, including the exact final memory. `Spec`: what a caller may assume of
`E.call "BZ2_bzWriteOpen"`.

**The allocator.** The Oracle's `Alloc` says which allocation fails, if one is to fail; in the C
that is for `malloc` to say. `Pending` relates the two: `a.failIn` counts to the first of the
five calls of `malloc` that fails (`mallocFailure`). `mallocFailure_none`: if `malloc` never fails
there is none.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn)
open Bzip2.Oracle.Stdio (Handle Writer Code File Reply writeOpen)
open Bzip2.Oracle.Stream (Alloc)
open BZ2_bzCompressInit (field fresh heapObj Outcome)
open BZ2_bzDecompressInit (Address)
open BZ2_compressBlock (Layout)

/-- The branch condition of the parameter checks (`bzlib.c:928-932`). -/
def badParams (file : Ptr) (level verbosity workFactor : BitVec 32) : Bool :=
  (file == .null) || level.slt 1 || (9 : BitVec 32).slt level ||
    workFactor.slt 0 || (250 : BitVec 32).slt workFactor ||
    verbosity.slt 0 || (4 : BitVec 32).slt verbosity

/-! ## The C library -/

/-- What the function needs of the C library's stdio: the contract's clause for `ferror`, its only
call of it, and what the footprint is good for (`Framed` has `holds_ready` and `frame`). -/
structure Callees (E : Env) (Lb : Lib) : Prop extends Framed Lb where
  ferror : Lb.Ferror fun args => callExt E "ferror" args
  holds_usable : ∀ {d f F m}, Lb.Holds d f F m → F.closed = false → Usable m f ∧ f ≠ .null
  own_lt : ∀ {m b i}, Lb.Ready m → Lb.Own m b i → b < m.size
  own_globals : ∀ {m b o}, Lb.Ready m → ∀ g ∈ Globals.all, E.glob g.name = .mem b o →
    ∀ i, ¬ Lb.Own m b i

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {Lb : Lib} (h : Contract E Lb) : Callees E Lb where
  toFramed := .of_contract h
  ferror := h.ferror
  holds_usable := h.holds_usable
  own_lt := h.own_lt
  own_globals := h.own_globals

/-! ## Before the call -/

/-- **What a call assumes.** `err` is `bzerror`, `f` the `FILE*`, which stands for `file`, and
`t` the address of `BZ2_crc32Table`. -/
structure Pre (E : Env) (Lb : Lib) (m : Mem) (err : Option Address) (f : Ptr)
    (file : Option File) (t : Address) : Prop where
  /-- The C library is between two calls. -/
  ready : Lb.Ready m
  /-- `f` is null, or an open output stream. -/
  file : match file with
    | none => f = .null
    | some F => Lb.Holds .write f F m ∧ F.closed = false
  /-- `bzerror` is null, or a writable, aligned `int` with no byte of the C library's, in another
  object than the CRC table. -/
  err : ∀ a, err = some a → IntAt m a ∧ (∀ i, a.offset ≤ i → i < a.offset + 4 →
    ¬ Lb.Own m a.block i) ∧ a.block ≠ t.block
  /-- The CRC table (`crctable.c`) is in place. -/
  table : ∃ ot, add_pair_to_block.Table E.glob m m.size t.block t.offset ot

/-! ## The five calls of `malloc` -/

/-- The memory at the call of `BZ2_bzCompressInit` (`bzlib.c:951`), from the memory `m₁` that
`ferror` left. -/
def atInit (place : Mem → Nat → Option Nat) (err : Option Address) (f : Ptr) (m₁ : Mem) : Mem :=
  filled m₁.size f (setErr err 0 (m₁.push (heapObj 5104 (place m₁ 5104))))

/-- The outcomes of the initializer's four calls. -/
def attempts (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) (err : Option Address)
    (f : Ptr) (level : BitVec 32) (m₁ : Mem) : Outcome :=
  fresh ok place level (noCallbacks.installed (atInit place err f m₁) (strmAt m₁.size))
    (strmAt m₁.size)

/-- How many calls of `malloc` succeed before the first that fails, from the memory `m₁` that
`ferror` left: the handle's (`bzlib.c:937`), then the initializer's (`bzlib.c:168`,
`bzlib.c:177-179`). `none` if none of the five fails. -/
def firstFailure (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat) (err : Option Address)
    (f : Ptr) (level : BitVec 32) (m₁ : Mem) : Option Nat :=
  let o := attempts ok place err f level m₁
  if ok m₁ 5104 = false then some 0
  else if o.state.target = none then some 1
  else if o.arr1.target = none then some 2
  else if o.arr2.target = none then some 3
  else if o.ftab.target = none then some 4
  else none

/-- The same from the memory `m` before the call. -/
def mallocFailure (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat)
    (err : Option Address) (f : Ptr) (level : BitVec 32) (m : Mem) : Option Nat :=
  match (callExt E "ferror" [.ptr f]).run (setErr err 0 m) with
  | .ok (_, m₁) => firstFailure ok place err f level m₁
  | .error _ => none

/-- The Oracle's allocator has the failure `x` pending, or, if `x` is none, no failure within the
next five allocations. -/
def Pending (a : Alloc) (x : Option Nat) : Prop :=
  a.failIn = x ∨ x = none ∧ ∃ k, a.failIn = some (k + 5)

/-! ## After the call -/

/-- The pointer returned, and the blocks `own` that it owns: null and none, or the handle in
memory with five blocks that are new since the call began, and the compressor's `s->verbosity` is
the `v` of the call. -/
def Result (E : Env) (Lb : Lib) (f : Ptr) (v : BitVec 32) (m m' : Mem) (p : Ptr) (own : List Nat) :
    Option Handle → Prop
  | none => p = .null ∧ own = []
  | some h => ∃ L w, p = handlePtr L ∧ own = blocks L ∧ (∀ b ∈ own, m.size ≤ b) ∧
      WriteRep E Lb L f h w m' ∧ L.verbosity = v

/-- Object `b` was there when the call of `ferror` returned (`bzlib.c:934`). -/
def BeforeMalloc (E : Env) (err : Option Address) (f : Ptr) (m : Mem) (b : Nat) : Prop :=
  ∃ r m₁, (callExt E "ferror" [.ptr f]).run (setErr err 0 m) = .ok (r, m₁) ∧ b < m₁.size

/-- **What a call leaves**, for the Oracle's reply `r`: the pointer `p` and the memory `m'`, from
`live` allocations and the memory `m`. -/
structure Post (E : Env) (Lb : Lib) (err : Option Address) (f : Ptr) (v : BitVec 32) (live : Nat)
    (m : Mem) (r : Reply Unit) (p : Ptr) (m' : Mem) : Prop where
  /-- `*bzerror` is the reply's code. -/
  code : ∀ a, err = some a →
    ∃ c, r.code = some c ∧ field m' a 0 4 = some (encode 32 (BitVec.ofInt 32 c.value))
  /-- The pointer is the reply's handle. What the function allocated and has not freed is the
  handle's blocks, as many as the Oracle has allocations: on an error, none. (An object that is
  older than the first call of `malloc` is the caller's or the C library's.) -/
  result : ∃ own, Result E Lb f v m m' p own r.handle ∧ r.alloc.live = live + own.length ∧
    ∀ b o, m.size ≤ b → m'[b]? = some o → o.live = true → b ∈ own ∨ BeforeMalloc E err f m b
  /-- The stream holds the reply's file, and every other stream the file it held. -/
  file : ∀ F, r.file = some F → Lb.Holds .write f F m'
  others : Lb.Others f m m'
  /-- Nothing else of the caller's changes: only `*bzerror`. No object of the caller's goes away,
  and the live stack objects are the same. -/
  step : Lb.Step (errRegion err) m m'

/-- The arguments of a call. -/
def callArgs (err : Option Address) (f : Ptr) (level v wf : BitVec 32) : List Val :=
  [.ptr (errPtr err), .ptr f, .int 32 (Bits.ofBitVec level), .int 32 (Bits.ofBitVec v),
    .int 32 (Bits.ofBitVec wf)]

/-- Whether the call gets as far as `malloc`: the parameters are good, and the file has no error. -/
def ReachesMalloc (f : Ptr) (file : Option File) (level v wf : BitVec 32) : Prop :=
  badParams f level v wf = false ∧ ∀ F, file = some F → F.ferror = false

/-- The work factor passed to the initializer. -/
def factor (wf : BitVec 32) : BitVec 32 := if wf = 0 then 30 else wf

/-- The complete memory left by each return, relative to the memory returned by `ferror`.
The initializer's `Outcome.memory` includes all four of its allocations and frees. -/
def ExactMemory (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat)
    (err : Option Address) (f : Ptr) (level v wf : BitVec 32) (m m' : Mem) : Prop :=
  if badParams f level v wf = true then
    m' = setErr err (BitVec.ofInt 32 (-2)) (setErr err 0 m)
  else
    ∃ r m₁, (callExt E "ferror" [.ptr f]).run (setErr err 0 m) =
        .ok (.int 32 (Bits.ofBitVec r), m₁) ∧
      if r = 0 then
        if ok m₁ 5104 = true then
          let o := attempts ok place err f level m₁
          let m₂ := o.memory (strmAt m₁.size) v
            (if o.state.target.isSome = true ∧ o.complete = true then
              some (BZ2_bzCompressInit.firstState level (factor wf)) else none)
          if o.state.target.isSome = true ∧ o.complete = true then
            m' = opened m₁.size m₂
          else
            m' = BZ2_bzCompressInit.kill ⟨m₁.size, 0⟩
              (BZ2_bzDecompressInit.write (setErr err (BitVec.ofInt 32 (-3)) m₂)
                ⟨m₁.size, 0⟩ 5096
                (encode 32 (BitVec.ofInt 32 (-3))))
        else m' = setErr err (BitVec.ofInt 32 (-3)) m₁
      else m' = setErr err (BitVec.ofInt 32 (-6)) m₁

/-- The exported postcondition includes both the file relation and exact memory. -/
structure FullPost (E : Env) (Lb : Lib) (ok : Mem → Nat → Bool)
    (place : Mem → Nat → Option Nat) (err : Option Address) (f : Ptr)
    (level v wf : BitVec 32) (live : Nat) (m : Mem) (r : Reply Unit)
    (p : Ptr) (m' : Mem) : Prop where
  post : Post E Lb err f v live m r p m'
  memory : ExactMemory E ok place err f level v wf m m'

/-- What a caller may assume of `E.call "BZ2_bzWriteOpen"`, with a C library `Lb`
that meets `Callees` and an allocator that meets `Heap`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (Lb : Lib) (ok : Mem → Nat → Bool) (place : Mem → Nat → Option Nat),
    Callees E Lb → Heap E ok place →
    ∀ (m : Mem) (err : Option Address) (f : Ptr) (file : Option File) (t : Address)
      (level v wf : BitVec 32) (a : Alloc),
      StackRoom E m 0 → Pre E Lb m err f file t →
      (ReachesMalloc f file level v wf → Pending a (mallocFailure E ok place err f level m)) →
      ∃ p m', (call (callArgs err f level v wf)).run m = .ok (.ptr p, m') ∧
        FullPost E Lb ok place err f level v wf a.live m
          (writeOpen file level.toInt v.toInt wf.toInt a) p m'

/-- If `malloc` never fails, no failure is pending. -/
theorem mallocFailure_none (E : Env) {ok : Mem → Nat → Bool} (place : Mem → Nat → Option Nat)
    (h : ∀ m n, ok m n = true) (err : Option Address) (f : Ptr) (level : BitVec 32) (m : Mem) :
    mallocFailure E ok place err f level m = none := by
  have g (m' : Mem) (n : Nat) : (BZ2_bzCompressInit.grab ok place m' n).target ≠ none := by
    unfold BZ2_bzCompressInit.grab
    rw [ite_pos (h m' n)]
    simp
  unfold mallocFailure
  split
  · rename_i m₁ _
    have h0 : (attempts ok place err f level m₁).state.target ≠ none := g _ _
    have h1 : (attempts ok place err f level m₁).arr1.target ≠ none := g _ _
    have h2 : (attempts ok place err f level m₁).arr2.target ≠ none := g _ _
    have h3 : (attempts ok place err f level m₁).ftab.target ≠ none := g _ _
    simp [firstFailure, h, h0, h1, h2, h3]
  · rfl

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen

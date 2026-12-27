import fn.BZ2_bzdopen.Lifted
import fn.bzopen_or_bzdopen.Spec

/-!
# `BZ2_bzdopen`: what it takes, what it leaves, and its one call (`bzlib.c:1472-1477`)

`BZ2_bzdopen (fd, mode)` returns `bzopen_or_bzdopen (NULL, fd, mode, 1)`.

* `Args` is a call's arguments with the Oracle's, and `Args.inner` the arguments of the inner call:
  a null path, and `open_mode` 1.
* `Pre` is what a call assumes. It has no path, and nothing about what `stdin` and `stdout` hold:
  with `open_mode` 1 the inner function opens neither. `pre_iff`: it is exactly the inner function's
  `Pre` at `Args.inner`.
* `Post` is the inner function's `Post` at `Args.inner`. `Post.stream` says what that is for a
  descriptor: the stream is a new one, never `stdin` or `stdout`.
* `run_lifted`: the one block, from the `Spec` of `bzopen_or_bzdopen` alone.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Host Reply bzdopen openMode)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.bzopen_or_bzdopen (text StringArg Literal Pending mallocFailure Callees)

/-! ## The arguments -/

/-- The arguments of a call, and what the Oracle's call takes for them. -/
structure Args where
  /-- `fd`: any 32-bit integer. -/
  fd : BitVec 32
  /-- `mode`, and the string there: `none` for a null `mode`. -/
  modePtr : Ptr
  mode : Option (List (BitVec 8))
  /-- The Oracle's outside world: `host.opened` is what `fdopen` gives. -/
  host : Host
  /-- The Oracle's allocator: it says which allocation fails, if one does. -/
  alloc : Alloc

namespace Args

variable (a : Args)

/-- The arguments, as the C function takes them. -/
def vals : List Val := [.int 32 (Bits.ofBitVec a.fd), .ptr a.modePtr]

/-- The arguments of the call of `bzopen_or_bzdopen` (`bzlib.c:1476`). -/
def inner : bzopen_or_bzdopen.Args where
  pathPtr := .null
  path := none
  fd := a.fd
  modePtr := a.modePtr
  mode := a.mode
  openMode := 1
  host := a.host
  alloc := a.alloc

/-- The Oracle's answer. -/
def reply : Reply Unit := bzdopen a.host (a.mode.map text) a.alloc

/-- It never uses `stdin` or `stdout`. -/
theorem inner_std : a.inner.std = false := rfl

/-- The Oracle's `bzdopen` is its `openMode` at the arguments of the inner call. -/
theorem inner_reply : openMode a.inner.host (a.inner.path.map text) (a.inner.mode.map text)
    (a.inner.openMode != 0) a.inner.alloc = a.reply := rfl

end Args

/-! ## Before the call -/

/-- **What a call assumes.** With a null `mode` only the first two fields say anything. -/
structure Pre (E : Env) (L : Lib) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat) (m : Mem)
    (a : Args) : Prop where
  /-- The C library is between two calls. -/
  ready : L.Ready m
  /-- `mode` is null or a C string. -/
  mode : StringArg L m a.modePtr a.mode
  /-- The library's literals `"w"`, `"r"`, `"b"` and `""` (`bzlib.c:1420-1424`) are in place. -/
  w : a.mode ≠ none → Literal E m "bzlib.c:.str.6" [119]
  r : a.mode ≠ none → Literal E m "bzlib.c:.str.7" [114]
  b : a.mode ≠ none → Literal E m "bzlib.c:.str.8" [98]
  empty : a.mode ≠ none → Literal E m "bzlib.c:.str.9" []
  /-- And the CRC table (`crctable.c`), which a writing handle refers to. -/
  table : a.mode ≠ none → ∃ tb tof ot, add_pair_to_block.Table E.glob m m.size tb tof ot
  /-- `stdin` and `stdout` are usable pointers: the new stream is compared with them if the inner
  open fails (`bzlib.c:1450`). -/
  std : a.mode ≠ none → (∃ i, L.Std .read i m) ∧ ∃ o, L.Std .write o m
  /-- Opening the descriptor, in the direction `mode` asks for, gives what the host says. -/
  opens : a.mode ≠ none → L.Opens (.fd a.fd) a.inner.dir a.host.opened m
  /-- If that is a stream whose error indicator is clear, the Oracle's allocator has its failure
  where `malloc` first fails. -/
  alloc : a.mode ≠ none → ∀ F, a.host.opened = some F → F.ferror = false →
    Pending (if a.inner.parsed.writing then 5 else 2) a.alloc
      (mallocFailure E ok place a.inner m)

/-- `Pre` is the precondition of the call at `bzlib.c:1476`, no more and no less. -/
theorem pre_iff {E : Env} {L : Lib} {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat} {m : Mem}
    {a : Args} : Pre E L ok place m a ↔ bzopen_or_bzdopen.Pre E L ok place m a.inner := by
  have one_ne : ¬ (1 : BitVec 32) = 0 := by decide
  constructor
  · intro h
    refine ⟨h.ready, h.mode, fun _ e => absurd e one_ne, h.w, h.r, h.b, h.empty, h.table,
      h.std, fun _ e => absurd e (by rw [a.inner_std]; decide), fun mn _ => h.opens mn,
      fun mn noErr some_ => ?_⟩
    cases e : a.host.opened with
    | none =>
      exact absurd (show a.inner.file = none by
        unfold bzopen_or_bzdopen.Args.file
        rw [a.inner_std]
        show a.host.opened.map _ = none
        rw [e]; rfl) some_
    | some F =>
      refine h.alloc mn F e (noErr { F with std := false } ?_)
      unfold bzopen_or_bzdopen.Args.file
      rw [a.inner_std]
      show a.host.opened.map _ = _
      rw [e]; rfl
  · intro h
    refine ⟨h.ready, h.mode, h.w, h.r, h.b, h.empty, h.table, h.std, fun mn => h.opens mn rfl,
      fun mn F e clear => ?_⟩
    have file : a.inner.file = some { F with std := false } := by
      unfold bzopen_or_bzdopen.Args.file
      rw [a.inner_std]
      show a.host.opened.map _ = _
      rw [e]; rfl
    refine h.alloc mn (fun G hG => ?_) (by rw [file]; exact Option.some_ne_none _)
    rw [file] at hG
    cases hG
    exact clear

/-! ## After the call -/

/-- **What a call leaves**, for the Oracle's reply `R`: the pointer `p` and the memory `m'`. It is
what the inner call leaves. -/
def Post (E : Env) (L : Lib) (m : Mem) (a : Args) (R : Reply Unit) (p : Ptr) (m' : Mem) : Prop :=
  bzopen_or_bzdopen.Post E L m a.inner R p m'

/-- What `Post` says of the streams and the pointer. If the reply has no file, every stream holds
what it held. If it has one, a stream `f` unlike every one that was open holds it, and every other
stream holds what it held. The handle, if there is one, is at `p` and on `f`, and else `p` is
null. -/
theorem Post.stream {E : Env} {L : Lib} {m m' : Mem} {a : Args} {R : Reply Unit} {p : Ptr}
    (h : Post E L m a R p m') : ∃ f own,
      (R.file = none → ∀ d g G, L.Holds d g G m → L.Holds d g G m') ∧
      (∀ F, R.file = some F → L.Holds a.inner.dir f F m' ∧ L.Others f m m' ∧
        ∀ d g G, L.Holds d g G m → G.closed = false → g ≠ f) ∧
      bzopen_or_bzdopen.HandleAt E L f p own m' R.handle := by
  obtain ⟨f, own, stream, handle, -⟩ := h.result
  refine ⟨f, own, fun e => ?_, fun F e => ?_, handle⟩
  · rw [e] at stream
    exact stream
  · rw [e] at stream
    obtain ⟨holds, others, new⟩ := stream
    rw [a.inner_std] at new
    exact ⟨holds, others, new⟩

/-! ## The call -/

/-- **The one block** (`bzlib.c:1476`): with any fuel but 0, the inner call's result. -/
theorem run_lifted {E : Env} {n : Nat}
    (callee : bzopen_or_bzdopen.Spec n E (E.call "bzopen_or_bzdopen")) {L : Lib}
    (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n)) (m : Mem) (a : Args)
    (hn : (a.mode.getD []).length ≤ n) (hs : StackRoom E m 5040) (pre : Pre E L ok place m a) :
    ∃ p m', (∀ fuel, (lifted E (fuel + 1) (Bits.ofBitVec a.fd) a.modePtr).run m = .ok (p, m')) ∧
      Post E L m a a.reply p m' := by
  obtain ⟨p, m', run, post⟩ := callee L ok place hc heap m a.inner hn hs (pre_iff.mp pre)
  refine ⟨p, m', fun fuel => ?_, a.inner_reply ▸ post⟩
  have run' : (E.call "bzopen_or_bzdopen" [.ptr Ptr.null, .int 32 (Bits.ofBitVec a.fd),
      .ptr a.modePtr, .int 32 (Bits.ofBitVec (1 : BitVec 32))]).run m = .ok (.ptr p, m') := run
  simp only [lifted, Step.run, step, bb, run_bind, run', Val.asPtr, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzdopen

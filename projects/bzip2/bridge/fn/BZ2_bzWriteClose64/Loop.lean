import fn.BZ2_bzWriteClose64.IO

/-! # Finishing the stream (bzlib.c:1048-1066)

Each pass that continues has filled the output buffer. The potential bound from
the stdio proof makes the Oracle's exhausted-fuel branch unreachable.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code Writer maxUnused finishLoop outputFuel)
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Proofs.Stdio.Write (step_finish)
open Bzip2.Proofs.Stdio.Potential (potFin pending)
open Bzip2.Proofs.Stdio.Bound (zmax)
open BZ2_bzDecompressInit (Address)
open BZ2_compressBlock (Layout Grown)
open BZ2_bzWriteOpen (WriteRep blocks errPtr)
open BZ2_bzWrite (Callees armed Wrote Runs ErrOk setBoth rep_call able_call
  step_call step_trans moved_moved fwrite_closed)

variable {E : Env} {Lb : Lib} {L : Layout} {w : Writer} {F : File} {f : Ptr}
  {e : Option Address} {m m' m0 : Mem} {b : Nat} {a : Alloc} {d : Counters}

/-- The memories just before calling BZ2_bzCompress, including allocations
made by stdio. The first ferror and counter clears precede the loop. -/
inductive Reached (E : Env) (f : Ptr) (b : Nat) (d : Counters) (m0 : Mem) : Mem → Prop
  | first {m : Mem} :
      (callExt E "ferror" [.ptr f]).run m0 = .ok (.int 32 (0 : BitVec 32), m) →
      Reached E f b d m0 (armed b (d.put {} m))
  | next {m m1 m2 : Mem} : Reached E f b d m0 m →
      (E.call "BZ2_bzCompress" [.ptr (.mem b 5016), .int 32 (2 : BitVec 32)]).run m =
        .ok (.int 32 (3 : BitVec 32), m1) →
      Wrote E f b m1 m2 → Reached E f b d m0 (armed b m2)

def Fits (E : Env) (f : Ptr) (b : Nat) (d : Counters) (m0 : Mem) : Prop :=
  ∀ u, Reached E f b d m0 u → ∀ v, Grown u v → E.stackPlace v 256 + 256 < 2 ^ 64

theorem fits_reuse (hp : E.stackPlace = Placement.reuse E.addrBase) (hb : E.addrBase < 2 ^ 62)
    (room : ∀ u, Reached E f b d m0 u → ∀ (k : Nat) (o : Obj), u[k]? = some o → o.live = true →
      E.addr u k + o.bytes.size < 2 ^ 62) : Fits E f b d m0 :=
  fun u r => handle_compress.fits_reuse hp hb (room u r)

/-- The signed block number bound at each Oracle pass. -/
inductive Visit (w : Writer) (a : Alloc) : Writer → Prop
  | first : Visit w a w
  | more {u : Writer} : Visit w a u → (pass u.state a).1.status = .finishOk →
      Visit w a (next u a)

def Numbers (w : Writer) (a : Alloc) : Prop :=
  ∀ u, Visit w a u → (next u a).state.blockNo < 2 ^ 31

def More (w : Writer) (a : Alloc) (n : Nat) : Prop :=
  0 < n ∧ ((pass w.state a).1.status = .finishOk → potFin w.state < n * maxUnused)

theorem enough (h : Runs w.state) : More w a outputFuel := by
  refine ⟨by decide, fun hs => ?_⟩
  by_cases hm : w.state.mode = .idle
  · simp only [pass, Bzip2.Oracle.Stream.Compress.step, hm] at hs
    contradiction
  obtain ⟨_, _, _, _, c⟩ := h.history hm
  have h1 := c.bnd.2
  have h2 : potFin w.state ≤ 2 * zmax := by
    unfold potFin pending
    split <;> omega
  unfold zmax at h2
  unfold outputFuel maxUnused
  omega

theorem cases_pass (h : Runs w.state) (a : Alloc) :
    (pass w.state a).1.status = .sequenceError ∨ (pass w.state a).1.status = .finishOk ∨
      (pass w.state a).1.status = .streamEnd := by
  by_cases hm : w.state.mode = .idle
  · left; simp only [pass, Bzip2.Oracle.Stream.Compress.step, hm]
  obtain ⟨_, _, _, _, c⟩ := h.history hm
  rcases step_finish c a with ⟨he, -⟩ | ⟨hf, -⟩
  · exact .inr (.inr he)
  · exact .inr (.inl hf)

def failed (F : File) (out : ByteArray) : Bool :=
  (F.fwrite out).1 != out.size || (F.fwrite out).2.ferror

theorem unfold_loop (n : Nat) (w : Writer) (F : File) (a : Alloc) :
    let r := (pass w.state a).1
    let F' := (F.fwrite r.produced).2
    finishLoop (n + 1) w .empty F a =
      if r.status != .finishOk && r.status != .streamEnd then
        (.stream r.status, next w a, .empty, F)
      else if failed F r.produced then (.ioError, next w a, .empty, F')
      else if r.status == .streamEnd then (.ok, next w a, .empty, F')
      else finishLoop n (next w a) .empty F' a := by
  have empty (k : Nat) : ByteArray.empty.extract k ByteArray.empty.size = .empty := by
    apply ByteArray.ext
    simp
  simp only [finishLoop, pass, next, failed, empty]
  rfl

def loopHead (e : Option Address) (b : Nat) (d : Counters) :=
  Label.bb62 (errPtr e) (0 : BitVec 32) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh)
    (.mem b 0)

def flushHead (e : Option Address) (b : Nat) (d : Counters) :=
  Label.bb119 (errPtr e) (0 : BitVec 32) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh)
    (.mem b 0)

/-- On failure, m' is the memory just before BZ_SETERR. On success, it is
the memory at the start of the flush. -/
structure Done (E : Env) (Lb : Lib) (L : Layout) (f : Ptr) (e : Option Address) (d : Counters)
    (n : Nat) (m : Mem) (R : Code × Writer × ByteArray × File) (m' : Mem) : Prop where
  empty : R.2.2.1 = .empty
  rep : ∃ i j, WriteRep E Lb (L.moved i j) f (mid R.2.1 R.2.2.2) R.2.1 m'
  step : Lb.Step (fun b _ => b ∈ blocks L) m m'
  others : Lb.Others f m m'
  ok : R.1 = .ok → R.2.2.2.ferror = false
  goes : Goes E n (loopHead e L.stream.block d) m
    (if R.1 = .ok then flushHead e L.stream.block d else .bb178)
    (if R.1 = .ok then m' else setBoth e L.stream.block (BitVec.ofInt 32 R.1.value) m')

/-- At most five blocks on a pass that continues, eight on the last pass. -/
theorem loop (hc : Callees E Lb) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (fit : Fits E f b d m0) {w0 : Writer} (num : Numbers w0 a) (e : Option Address) :
    ∀ (n : Nat) (L : Layout) (w : Writer) (F : File) (m : Mem), L.stream.block = b →
      StackRoom E m 5312 → ErrOk Lb e m → Head E Lb L f w F m → F.ferror = false →
      Reached E f b d m0 (armed b m) → Visit w0 a w → More w a n →
      ∃ m', Done E Lb L f e d (5 * n + 8) m (finishLoop n w .empty F a) m' := by
  intro n
  induction n with
  | zero =>
    intro L w F m hb hs he H ok reach visit more
    exact False.elim (Nat.not_lt_zero _ more.1)
  | succ n ih =>
    intro L w F m hb hs he H ok reach visit more
    have fit' := fit _ reach
    rw [← hb] at reach fit'
    obtain ⟨m1, call, C⟩ := compress_call hc.toFramed hz hs H a
      fit' (num _ visit)
    have oth : Lb.Others f m m1 := fun dir g G _ hg => C.holds dir g G hg
    let arg := errPtr e
    let p := errPtr d.il
    let q := errPtr d.ih
    let s := errPtr d.ol
    let t := errPtr d.oh
    let bz := Ptr.mem L.stream.block 0
    have g := goes_compress H.rep.fields.region arg p q s t call
    rw [unfold_loop]
    rcases cases_pass H.able.runs a with bad | good
    · rw [bad] at g ⊢
      rw [ite_eq_right (by decide)] at g
      rw [ite_eq_left (by decide)]
      refine ⟨m1, rfl, ⟨_, _, C.rep⟩, C.step, oth, fun _ => ok, ?_⟩
      simp only [show Code.stream .sequenceError ≠ .ok by decide, ↓reduceIte]
      exact (g.trans (goes_exit (he.step C.step).intAt C.rep.fields.region _
        (t := .bb76 arg bz _) (l1 := .bb77 bz _) (t1 := .bb79 bz _) (l2 := .bb178)
        rfl rfl rfl rfl)).mono (by omega)
    have code : BitVec.ofInt 32 (pass w.state a).1.status.code = 3 ∨
        BitVec.ofInt 32 (pass w.state a).1.status.code = 4 := by
      rcases good with h | h <;> rw [h] <;> decide
    rw [ite_eq_left code] at g
    rw [ite_eq_right (by rcases good with h | h <;> rw [h] <;> decide)]
    let v := BitVec.ofInt 32 (pass w.state a).1.status.code
    let out := (pass w.state a).1.produced
    let file := (F.fwrite out).2
    obtain ⟨m2, st, other, hold, wr, io⟩ :=
      emit hc C.rep ok C.size C.room C.out arg p q s t v
    have st2 := step_call C.step st
    have oth2 := oth.trans other
    have rep := rep_call C.rep st hold ((fwrite_closed F out).trans C.rep.isOpen)
    have he2 := he.step st2
    have cond : ((F.fwrite (pass w.state a).1.produced).1 != (pass w.state a).1.produced.size ||
        (F.fwrite (pass w.state a).1.produced).2.ferror) =
        failed F (pass w.state a).1.produced := rfl
    rw [cond] at io
    by_cases fail : failed F (pass w.state a).1.produced = true
    · rw [ite_eq_left fail] at io ⊢
      refine ⟨m2, rfl, ⟨_, _, rep⟩, st2, oth2, (fun h => by cases h), ?_⟩
      simp only [show Code.ioError ≠ .ok by decide, ↓reduceIte]
      exact (((g.trans io).trans (goes_exit he2.intAt rep.fields.region (BitVec.ofInt 32 (-6))
        (t := .bb107 arg bz) (l1 := .bb108 bz) (t1 := .bb110 bz) (l2 := .bb178)
        rfl rfl rfl rfl))).mono (by omega)
    rw [ite_eq_right fail] at io ⊢
    have written := wr (Bool.eq_false_iff.mpr fail)
    have ok2 : file.ferror = false := by
      unfold failed at fail
      exact Bool.eq_false_iff.mpr fun e =>
        fail (by change (_ || file.ferror) = true; rw [e, Bool.or_true])
    have last := status_test (E := E) (n := L.stream.block) (m := m2) arg p q s t v
    rcases good with again | stop
    · rw [ite_eq_right (by rw [again]; decide)]
      rw [ite_eq_right (by unfold v; rw [again]; decide)] at last
      have down := (progress H.able.runs a again).2
      have bound := more.2 again
      rw [Nat.add_mul, Nat.one_mul] at bound
      have ab := able_call hc C.rep (C.able again) st
      have reach2 : Reached E f b d m0 (armed b m2) := by
        rw [hb] at reach call
        change Wrote E f L.stream.block m1 m2 at written
        rw [hb] at written
        exact .next reach (by rw [call, again]; rfl) written
      obtain ⟨u, done⟩ := ih (L.moved _ _) _ _ _ hb (hs.of_same st2.stack) he2
        ⟨rep, ab⟩ ok2 reach2 (.more visit again) (by
          unfold More
          unfold maxUnused at down bound ⊢
          constructor <;> intros <;> omega)
      obtain ⟨i, j, hr⟩ := done.rep
      rw [moved_moved] at hr
      exact ⟨u, done.empty, ⟨_, _, hr⟩, step_trans st2 done.step, oth2.trans done.others,
        done.ok, ((((g.trans io).trans last).trans done.goes).mono (by omega))⟩
    · rw [ite_eq_left (by rw [stop]; decide)]
      rw [ite_eq_left (by unfold v; rw [stop]; decide)] at last
      refine ⟨m2, rfl, ⟨_, _, rep⟩, st2, oth2, fun _ => ok2, ?_⟩
      simp only [↓reduceIte]
      exact ((g.trans io).trans last).mono (by omega)

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

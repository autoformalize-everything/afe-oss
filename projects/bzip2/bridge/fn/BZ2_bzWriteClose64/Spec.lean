import fn.BZ2_bzWriteClose64.Finish

/-! # The contract of BZ2_bzWriteClose64 -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (Handle Writer writeClose64)
open Bzip2.Oracle.Stream (Alloc)
open BZ2_bzDecompressInit (Address)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep errPtr setErr)
open BZ2_bzWrite (ErrOk setBoth rep_ready rep_call block_object stream_mem)

variable {E : Env} {Lb : Lib} {L : Layout} {f : Ptr} {h : Handle} {w : Writer}
  {m : Mem} {d : Counters} {e : Option Address} {a : Alloc}

theorem null_run (ok : ErrOk Lb e m) (ab : BitVec 32) (d : Counters) :
    Run E m e .null ab d (setErr e 0 m) := by
  have enter : Goes E 1 (.bb (errPtr e) .null ab (errPtr d.il) (errPtr d.ih)
      (errPtr d.ol) (errPtr d.oh)) m (.bb8 (errPtr e) .null) m := by
    refine Goes.one ?_
    simp only [step, bb, run_bind, run_ptrEq (usable_null m) (usable_null m),
      BEq.rfl, Bits.run_branch, ↓reduceIte, run_pure]
  have store := goes_err (E := E) ok.intAt 0 (l := .bb8 (errPtr e) .null)
    (t := .bb10 (errPtr e) .null) (l' := .bb11 .null) rfl rfl
  have last : Goes E 1 (.bb11 .null) (setErr e 0 m) .bb178 (setErr e 0 m) := by
    refine Goes.one ?_
    simp only [step, bb11, run_bind, run_ptrNe (usable_null _) (usable_null _),
      bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  obtain ⟨k, hk, run⟩ := ((enter.trans store).trans last).ret
  exact ⟨k, by unfold fuelBound; omega, run⟩

theorem writer (hc : Callees E Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (hs : StackRoom E m 5312) (r : WriteRep E Lb L f h w m) (s : Slots Lb L d e m)
    (ab : BitVec 32) (pre : ab = 0 → h.file.ferror = false → h.lastErr = .ok →
      LoopPre E L d f a h w m) :
    ∃ m', Run E m e (.mem L.stream.block 0) ab d m' ∧
      WriterPost E Lb L f d e a m (writeClose64 (some h) (ab != 0) a) m' := by
  by_cases ha : ab = 0
  case neg =>
    obtain ⟨code, val, handle, file, al, k, hk, run⟩ :=
      abandon E Lb hc.toFramed hf df he m hs r s ab ha a
    have z := put hc.toFramed r s {}
    have other : Lb.Others f m (d.put {} m) := fun dir g F _ hg => z.holds dir g F hg
    have rep : WriteRep E Lb (L.moved 0 0) f h w (d.put {} m) := by
      rw [handle_compress.moved_zero]; exact z.rep
    refine ⟨_, ⟨k, by unfold fuelBound; omega, run⟩, released hc.toFramed
      ⟨⟨m, unchanged (rep_ready hc.toFramed r) _, ?_⟩, other⟩ rep z.slots code file handle val al⟩
    rw [val]
    exact unchanged (rep_ready hc.toFramed z.rep) _
  subst ab
  rw [bne_self_eq_false]
  cases ok : h.file.ferror with
  | false => exact normal hc hf df he hz hs r s ok (pre rfl ok)
  | true =>
    obtain ⟨code, val, handle, file, al, _, v, _, _, holds, st, others, k, hk, run⟩ :=
      file_error E Lb hc.ferror m hs r.strm r.fields.region r.fields.writing r.fields.handle
        r.file r.isOpen ok (r.apart _ (block_object (stream_mem L))) (s.ok e (by simp))
        (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) a
    have rep : WriteRep E Lb (L.moved 0 0) f h w v := by
      rw [handle_compress.moved_zero]; exact rep_call r st holds r.isOpen
    refine ⟨_, ⟨k, by unfold fuelBound; omega, run⟩, kept hc.toFramed
      ⟨⟨v, st, ?_⟩, others⟩ rep (s.step st) (c := .ioError) (by decide) code file handle
      (.inl val) al⟩
    rw [val]
    exact unchanged st.ready _

theorem refines (hc : Callees E Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    {x : Args} (hs : StackRoom E m 5312) (pre : Pre E Lb m x) :
    ∃ m', Run E m x.err x.ptr x.abandon x.d m' ∧
      Post E Lb m x (writeClose64 x.handle (x.abandon != 0) x.alloc) m' := by
  cases eh : x.handle with
  | none =>
    refine ⟨_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · simpa only [Args.ptr, eh] using null_run (E := E) pre.err x.abandon x.d
    all_goals simp [eh]
  | some h =>
    simp only [Args.ptr, eh]
    cases hw : h.strm with
    | decompress t =>
      have r := (pre.read h t eh hw).1
      obtain ⟨code, val, handle, file, al, k, hk, run⟩ :=
        read_handle E m hs hw r.region r.writing pre.err.intAt x.abandon
          (errPtr x.d.il) (errPtr x.d.ih) (errPtr x.d.ol) (errPtr x.d.oh) x.alloc
      refine ⟨_, ⟨k, by unfold fuelBound; omega, run⟩, ?_, ?_, ?_⟩
      · simp [eh]
      · intro h' _ e _
        obtain rfl := Option.some.inj (eh.symm.trans e)
        exact ⟨code, val, al, handle, file, rfl⟩
      · intro h' _ e s
        obtain rfl := Option.some.inj (eh.symm.trans e)
        rw [hw] at s
        contradiction
    | compress w =>
      obtain ⟨r, s⟩ := pre.write h w eh hw
      obtain ⟨u, run, post⟩ := writer hc hf df he hz hs r s x.abandon (pre.loop h w eh hw)
      refine ⟨u, run, ?_, ?_, fun _ _ _ _ => post⟩
      · simp [eh]
      · intro h' _ e s
        obtain rfl := Option.some.inj (eh.symm.trans e)
        rw [hw] at s
        contradiction

/-- The lifted close returns for all arguments meeting Pre, including any
combination of null output pointers, and implements the Oracle's reply. -/
theorem BZ2_bzWriteClose64_refines (E : Env) (Lb : Lib) (hc : Contract E Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (m : Mem) (x : Args) (hs : StackRoom E m 5312) (pre : Pre E Lb m x) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr x.err) x.ptr x.abandon
        (errPtr x.d.il) (errPtr x.d.ih) (errPtr x.d.ol) (errPtr x.d.oh)).run m = .ok ((), m')) ∧
      Post E Lb m x (Bzip2.Oracle.Stdio.writeClose64 x.handle (x.abandon != 0) x.alloc) m' :=
  refines (.of_contract hc) hf df he hz hs pre

/-- Pre.loop includes the placement premise Fits whenever finishing. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ Lb : Lib, Callees E Lb → ∀ (m : Mem) (x : Args), StackRoom E m 5312 → Pre E Lb m x →
    ∃ m', (call x.vals).run m = .ok (.void, m') ∧
      Post E Lb m x (writeClose64 x.handle (x.abandon != 0) x.alloc) m'

theorem entry_spec (E : Env) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro Lb hc m x hs pre
  obtain ⟨u, ⟨k, hk, run⟩, post⟩ := refines hc hf df he hz hs pre
  have done := run (fuel - k)
  rw [Nat.sub_add_cancel (hk.trans hfuel)] at done
  refine ⟨u, ?_, post⟩
  simp only [entry, Args.vals, Val.run_asPtr, Val.run_asInt, run_bind, done, run_pure]

theorem setErr_same (e : Option Address) (v : BitVec 32) (m : Mem) :
    Mem.Same m (setErr e v m) := by
  cases e with
  | none => exact .refl m
  | some x => exact BZ2_bzWrite.write_same m x 0 (encode 32 v)

theorem Path.same {u : Mem} {value : Option Bzip2.Oracle.Stdio.Counts}
    (p : Path Lb L f d m value u) : Mem.Same m u := by
  obtain ⟨v, st, st'⟩ := p.before
  refine st.stack.trans (Mem.Same.trans ?_ st'.stack)
  split
  · exact (((setErr_same d.il _ v).trans (setErr_same d.ih _ _)).trans
      (setErr_same d.ol _ _)).trans (setErr_same d.oh _ _)
  · exact .refl v

/-- A retry after any error on a writer, including the abandoning retry
with null outputs in bzlib.c:1525-1527 via bzlib.c:1016-1017. It may
reuse any of the original output slots. No new placement or compressor
premise is needed because lastErr now records the failure. -/
theorem WriterPost.retry {r : Answer} {u : Mem} (hc : BZ2_bzWriteOpen.Framed Lb)
    (hs : StackRoom E m 5312) (p : WriterPost E Lb L f d e a m r u)
    (bad : r.code ≠ some .ok) :
    StackRoom E u 5312 ∧ ∃ i j, ∀ ab al e' (d' : Counters),
      (∀ x ∈ e' :: d'.slots, x = none ∨ x ∈ e :: d.slots) →
      Pre E Lb u ⟨e', r.handle, L.moved i j, f, ab, d', al⟩ := by
  obtain ⟨c, v, i, j, h, w, code, _, _, path, _, result⟩ := p.result
  have ne : c ≠ .ok := fun he => bad (he ▸ code)
  rw [ite_eq_right ne] at result
  obtain ⟨handle, _, _, mem, rep, slots⟩ := result
  refine ⟨?_, i, j, ?_⟩
  · rw [mem]
    exact hs.of_same ((path.same.trans (setErr_same e _ _)).trans
      (BZ2_bzWrite.write_same _ ⟨L.stream.block, 0⟩ 5096 _))
  intro ab al e' d' reuse
  have s : Slots Lb (L.moved i j) d' e' u := by
    constructor
    · intro x hx
      rcases reuse x hx with rfl | hx'
      · intro y eq; contradiction
      · exact slots.ok _ hx'
    · intro x hx y eq
      rcases reuse x hx with rfl | hx'
      · contradiction
      · exact slots.apart x hx' y eq
  rw [handle]
  refine ⟨rep_ready hc rep, s.ok _ (by simp), ?_, ?_, ?_⟩
  · intro h' t eq hd
    obtain rfl := Option.some.inj eq
    rw [rep.strm] at hd
    contradiction
  · intro h' w' eq hw
    obtain rfl := Option.some.inj eq
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (rep.strm.symm.trans hw)
    exact ⟨rep, s⟩
  · intro h' w' eq _ _ _ last
    obtain rfl := Option.some.inj eq
    exact absurd last ne

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

import fn.BZ2_bzWriteClose64.Loop

/-! # Flushing on a non-abandoning close (bzlib.c:1068-1072)

By this point the error indicator is clear, either from the first ferror or
from the last successful pass. The return value of fflush is ignored.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (File Code Handle Writer)
open BZ2_bzDecompressInit (Address Region)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep errPtr gep_handle_nil)
open BZ2_bzCompressInit (field)
open BZ2_bzWrite (loadPtr_field rep_call ErrOk setBoth)

structure Callees (E : Env) (Lb : Lib) : Prop extends BZ2_bzWrite.Callees E Lb where
  fflush : Lb.Fflush fun args => callExt E "fflush" args

theorem Callees.of_contract {E : Env} {Lb : Lib} (hc : Contract E Lb) : Callees E Lb :=
  ⟨.of_contract hc, hc.fflush⟩

variable {E : Env} {Lb : Lib} {L : Layout} {w : Writer} {h : Handle} {f : Ptr}
  {e : Option Address} {m m' u : Mem} {b : Nat} {d : Counters}

def reportHead (e : Option Address) (b : Nat) (d : Counters) :=
  Label.bb143 (errPtr e) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) (.mem b 0)

theorem load_file (r : Region m ⟨b, 0⟩ 5104) (hf : field m ⟨b, 0⟩ 0 8 = some (encodePtr f)) :
    (loadPtr (.mem b 0) 8).run m = .ok (f, m) :=
  loadPtr_field r hf (by decide) (by decide)

theorem before_flush (r : Region m ⟨b, 0⟩ 5104) (hf : field m ⟨b, 0⟩ 0 8 = some (encodePtr f))
    (check : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (0 : BitVec 32), m')) :
    Goes E 2 (flushHead e b d) m
      (.bb126 (errPtr e) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) (.mem b 0))
      m' := by
  refine Goes.trans (n := 1) (n' := 1) (m' := m)
    (l' := .bb121 (errPtr e) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) (.mem b 0))
    (Goes.one ?_) (Goes.one ?_)
  · simp only [flushHead, step, bb119, bits_simp, run_bind, Bits.run_branch,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  · simp only [step, bb121, run_bind, gep_handle_nil r,
      load_file r hf,
      check, Val.run_asInt, bits_simp, Bits.run_branch, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]

theorem flush_block (r : Region m ⟨b, 0⟩ 5104) (hf : field m ⟨b, 0⟩ 0 8 = some (encodePtr f))
    (r' : Region u ⟨b, 0⟩ 5104) (hf' : field u ⟨b, 0⟩ 0 8 = some (encodePtr f))
    {x : Bits 32} {v : BitVec 32}
    (call : (callExt E "fflush" [.ptr f]).run m = .ok (.int 32 x, u))
    (check : (callExt E "ferror" [.ptr f]).run u = .ok (.int 32 v, m')) :
    Goes E 1 (.bb126 (errPtr e) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh)
      (.mem b 0)) m (if v ≠ 0 then .bb134 (errPtr e) (.mem b 0) else reportHead e b d) m' := by
  refine Goes.one ?_
  simp only [step, bb126, reportHead, run_bind, gep_handle_nil r, gep_handle_nil r',
    load_file r hf,
    load_file r' hf', call, check, Val.run_asInt, bits_simp,
    Bits.run_branch, bne_iff_ne]
  split <;> rfl

theorem flush (hc : Callees E Lb) (r : WriteRep E Lb L f h w m) (ok : h.file.ferror = false)
    (he : ErrOk Lb e m) (d : Counters) :
    ∃ u, Lb.Step .none m u ∧ Lb.Others f m u ∧
      WriteRep E Lb L f { h with file := h.file.fflush } w u ∧
      Goes E 7 (flushHead e L.stream.block d) m
        (if h.file.fflush.ferror then .bb178 else reportHead e L.stream.block d)
        (if h.file.fflush.ferror then setBoth e L.stream.block (BitVec.ofInt 32 (-6)) u
         else u) := by
  obtain ⟨v, m1, check, iff, file1, s1, o1⟩ := hc.ferror .write f h.file m r.file r.isOpen
  have eq : v = 0 := by by_contra ne; rw [iff.mp ne] at ok; contradiction
  subst v
  have r1 := rep_call r s1 file1 r.isOpen
  obtain ⟨x, m2, call, file2, s2, o2⟩ := hc.fflush f _ m1 file1 r.isOpen
  have ho : h.file.fflush.closed = false := by
    unfold File.fflush
    split <;> exact r.isOpen
  have r2 := rep_call r1 s2 file2 ho
  obtain ⟨v, m3, test, iff', file3, s3, o3⟩ := hc.ferror .write f _ m2 file2 ho
  have r3 := rep_call r2 s3 file3 ho
  have st := (s1.trans_none s2).trans_none s3
  have g := (before_flush (e := e) (d := d) r.fields.region r.fields.handle check).trans
    (flush_block r1.fields.region r1.fields.handle r2.fields.region r2.fields.handle call test)
  refine ⟨m3, st, (o1.trans o2).trans o3, r3, ?_⟩
  by_cases bad : h.file.fflush.ferror = true
  · rw [ite_eq_left (iff'.mpr bad)] at g
    rw [ite_eq_left bad, ite_eq_left bad]
    let bz := Ptr.mem L.stream.block 0
    exact g.trans (goes_exit (he.step st).intAt r3.fields.region (BitVec.ofInt 32 (-6))
      (t := .bb136 (errPtr e) bz) (l1 := .bb137 bz) (t1 := .bb139 bz) rfl rfl rfl rfl)
  · rw [ite_eq_right (mt iff'.mp bad)] at g
    rw [ite_eq_right bad, ite_eq_right bad]
    exact g.mono (by decide)

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

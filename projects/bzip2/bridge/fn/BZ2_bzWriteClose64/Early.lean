import fn.BZ2_bzWriteClose64.Blocks
import Bzip2.Bridge.Stdio

/-! # The returns before the counters are cleared (bzlib.c:1033-1041) -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open BZ2_bzCompressInit (field)
open BZ2_bzWriteOpen (errPtr setErr IntAt errPtr_usable run_store_err gep_handle gep_handle_nil)
open Bzip2.Bridge.Stdio (Lib Contract)
open BZ2_bzDecompressInit (Address Region)
open Bzip2.Oracle.Stdio (Handle Writer Code File writeClose64)
open Bzip2.Oracle.Stream (Alloc)

variable {E : Env} {err : Option Address} {n : Nat} {m m' : Mem} {f : Ptr}

/-- A live handle reaches the test of the writing flag. -/
theorem enter (r : Region m ⟨n, 0⟩ 5104) (arg : Ptr) (a : Bits 32) (p q s t : Ptr) :
    Goes E 1 (.bb arg (.mem n 0) a p q s t) m (.bb16 arg a p q s t (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb, run_bind, run_ptrEq (usable_handle r) (usable_null _),
    Bits.run_branch, show (Ptr.mem n 0 == Ptr.null) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **A handle opened for writing** or not (`bzlib.c:1035`). -/
theorem goes_writing (r : Region m ⟨n, 0⟩ 5104) {v : BitVec 8}
    (hv : field m ⟨n, 0⟩ 5012 1 = some (encode 8 v)) (arg : Ptr) (a : Bits 32) (p q s t : Ptr) :
    Goes E 1 (.bb16 arg a p q s t (.mem n 0)) m
      (if v = 0 then .bb20 arg (.mem n 0) else .bb28 arg a p q s t (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb16]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, show (5012 : Int) = ((5012 : Nat) : Int) from rfl,
    load_field (by decide) r hv (decode_encode8 v) (by decide) (by decide) (by decide)]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : v = 0
  · subst h0; rfl
  · have : (v != 0) = true := bne_iff_ne.mpr h0
    simp only [this, h0, ↓reduceIte, run_pure]

/-- `if (ferror(bzf->handle))` (`bzlib.c:1040`). -/
theorem goes_ferror (r : Region m ⟨n, 0⟩ 5104) (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f))
    {v : BitVec 32} (h : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec v), m'))
    (arg : Ptr) (a : Bits 32) (p q s t : Ptr) :
    Goes E 1 (.bb30 arg a p q s t (.mem n 0)) m
      (if v = 0 then .bb43 arg a p q s t (.mem n 0) else .bb35 arg (.mem n 0)) m' := by
  refine Goes.one ?_
  simp only [step, bb30]
  rw [run_bind, gep_handle_nil r]
  dsimp only
  rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    loadPtr_field r hf (by decide) (by decide)]
  dsimp only
  rw [run_bind, run_bind, h]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : v = 0
  · subst h0; rfl
  · have : (v != 0) = true := bne_iff_ne.mpr h0
    simp only [this, h0, ↓reduceIte, run_pure]

/-- The read handle and the caller receive the same sequence error. The counter
pointers are arbitrary, even when closing with abandon. -/
theorem read_handle (E : Env) (m : Mem) (_hs : StackRoom E m 5312)
    {h : Handle} {d : Bzip2.Oracle.Stream.Decompress.State} (hd : h.strm = .decompress d)
    (r : Region m ⟨n, 0⟩ 5104) (flag : field m ⟨n, 0⟩ 5012 1 = some (encode 8 (0 : BitVec 8)))
    (he : ∀ e, err = some e → IntAt m e) (a : BitVec 32) (p q s t : Ptr) (al : Alloc) :
    let reply := writeClose64 (some h) (a != 0) al
    reply.code = some .sequenceError ∧ reply.value = none ∧
    reply.handle = some { h with lastErr := .sequenceError } ∧ reply.file = some h.file ∧
    reply.alloc = al ∧ ∃ k ≤ 7, ∀ fuel,
      (lifted E (fuel + k) (errPtr err) (.mem n 0) a p q s t).run m =
        .ok ((), setBoth err n (BitVec.ofInt 32 Code.sequenceError.value) m) := by
  have g := (enter (E := E) r (errPtr err) a p q s t).trans
    (goes_writing r flag (errPtr err) a p q s t)
  rw [ite_eq_left rfl] at g
  have last := goes_exit (E := E) he r (BitVec.ofInt 32 (-1))
    (l := .bb20 (errPtr err) (.mem n 0)) (t := .bb22 (errPtr err) (.mem n 0))
    (l1 := .bb23 (.mem n 0)) (t1 := .bb25 (.mem n 0)) (l2 := .bb178) rfl rfl rfl rfl
  have reply : writeClose64 (some h) (a != 0) al =
      Bzip2.Oracle.Stdio.setErr (some h) .sequenceError none al := by
    simp only [writeClose64, hd]
  rw [reply]
  exact ⟨rfl, rfl, rfl, rfl, rfl, (g.trans last).ret⟩

/-- Abandon bypasses the initial file check even on a stream in error. -/
theorem abandon_test (arg : Ptr) (a : BitVec 32) (p q s t : Ptr) :
    Goes E 1 (.bb28 arg a p q s t (.mem n 0)) m
      (if a = 0 then .bb30 arg a p q s t (.mem n 0) else .bb43 arg a p q s t (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb28, bits_simp, run_bind, Bits.run_branch]
  by_cases ha : a = 0
  · subst ha; rfl
  · simp only [bne_iff_ne.mpr ha, ha, ↓reduceIte, run_pure]

/-- The error slot belongs to the caller and remains writable across stdio calls. -/
def Slot (L : Lib) (m : Mem) (err : Option Address) : Prop :=
  ∀ e, err = some e → IntAt m e ∧ ∀ i, e.offset ≤ i → i < e.offset + 4 → ¬ L.Own m e.block i

theorem Slot.step {L : Lib} (h : Slot L m err) {W : Stdio.Region} (st : L.Step W m m') :
    Slot L m' err := by
  intro e he
  obtain ⟨⟨ha, o, ho, hl, hw, hz⟩, apart⟩ := h e he
  obtain ⟨o', ho', sh, -⟩ := st.keeps _ _ _ ho (apart e.offset le_rfl (by omega))
  exact ⟨⟨ha, o', ho', sh.live.trans hl, sh.writable.trans hw, by rw [sh.size]; exact hz⟩,
    fun i hi hj => st.apart (Stdio.lt_size ho) (apart i hi hj)⟩

/-- The first ferror reports an error. The exact memory is the one left by
ferror followed by the two conditional stores in bzlib.c:886-890. -/
theorem file_error (E : Env) (L : Lib) (hc : Contract E L) (m : Mem) (_hs : StackRoom E m 5312)
    {h : Handle} {w : Writer} (hw : h.strm = .compress w)
    (r : Region m ⟨n, 0⟩ 5104) (flag : field m ⟨n, 0⟩ 5012 1 = some (encode 8 (1 : BitVec 8)))
    (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f)) (holds : L.Holds .write f h.file m)
    (ho : h.file.closed = false) (bad : h.file.ferror = true) (apart : ∀ i, ¬ L.Own m n i)
    (he : Slot L m err) (p q s t : Ptr) (al : Alloc) :
    let reply := writeClose64 (some h) false al
    reply.code = some .ioError ∧ reply.value = none ∧
    reply.handle = some { h with lastErr := .ioError } ∧ reply.file = some h.file ∧
    reply.alloc = al ∧ ∃ (v : BitVec 32) (m₁ : Mem), v ≠ 0 ∧
      (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 v, m₁) ∧
      L.Holds .write f h.file m₁ ∧ L.Step .none m m₁ ∧ L.Others f m m₁ ∧
      ∃ k ≤ 9, ∀ fuel,
        (lifted E (fuel + k) (errPtr err) (.mem n 0) (0 : BitVec 32) p q s t).run m =
          .ok ((), setBoth err n (BitVec.ofInt 32 Code.ioError.value) m₁) := by
  obtain ⟨v, m₁, call, iff, holds', st, others⟩ := hc.ferror .write f h.file m holds ho
  have ne := iff.mpr bad
  have r' : Region m₁ ⟨n, 0⟩ 5104 := by
    obtain ⟨ha, x, hx, hr⟩ := id r
    exact ⟨ha, x, st.object hx apart (fun _ => id), hr⟩
  have g := (enter (E := E) r (errPtr err) (0 : BitVec 32) p q s t).trans
    (goes_writing r flag (errPtr err) (0 : BitVec 32) p q s t)
  rw [ite_eq_right (by decide)] at g
  have test := abandon_test (E := E) (n := n) (m := m) (errPtr err) 0 p q s t
  rw [ite_eq_left rfl] at test
  have check := goes_ferror r hf call (errPtr err) (0 : BitVec 32) p q s t
  rw [ite_eq_right ne] at check
  have last := goes_exit (E := E) (fun e he' => (he.step st e he').1) r' (BitVec.ofInt 32 (-6))
    (l := .bb35 (errPtr err) (.mem n 0)) (t := .bb37 (errPtr err) (.mem n 0))
    (l1 := .bb38 (.mem n 0)) (t1 := .bb40 (.mem n 0)) (l2 := .bb178) rfl rfl rfl rfl
  have reply : writeClose64 (some h) false al =
      Bzip2.Oracle.Stdio.setErr (some h) .ioError none al := by
    simp only [writeClose64, hw, bad, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [reply]
  exact ⟨rfl, rfl, rfl, rfl, rfl, v, m₁, ne, call, holds', st, others,
    (((g.trans test).trans check).trans last).ret⟩

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

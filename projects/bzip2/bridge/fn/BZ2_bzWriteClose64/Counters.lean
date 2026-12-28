import fn.BZ2_bzWriteClose64.Blocks

/-! # Zeroing and reporting the counters (bzlib.c:1043-1046 and bzlib.c:1074-1081)

Use the same ordered stores in both phases. The slots can be null independently,
can point into a shared object, and can even coincide.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open BZ2_bzCompressInit (field)
open BZ2_bzWrite (region_err load_field)
open BZ2_bzWriteOpen (errPtr setErr IntAt errPtr_usable run_store_err gep_handle gep_handle_nil)
open BZ2_bzDecompressInit (Address Region write)
open Bzip2.Oracle.Stdio (Counts)
open unRLE_obuf_to_output_SMALL (decode_encode32)

structure Counters where
  il : Option Address
  ih : Option Address
  ol : Option Address
  oh : Option Address

namespace Counters

variable {E : Env} {m : Mem} {b : Nat} {c : Counts} {d : Counters}

def slots (d : Counters) := [d.il, d.ih, d.ol, d.oh]

def put (d : Counters) (c : Counts) (m : Mem) : Mem :=
  setErr d.oh c.outHi.toBitVec (setErr d.ol c.outLo.toBitVec
    (setErr d.ih c.inHi.toBitVec (setErr d.il c.inLo.toBitVec m)))

def Valid (d : Counters) (m : Mem) : Prop :=
  ∀ p ∈ d.slots, ∀ x, p = some x → IntAt m x

def Apart (d : Counters) (b : Nat) : Prop :=
  ∀ p ∈ d.slots, ∀ x, p = some x → x.block ≠ b

theorem Valid.store (h : d.Valid m) (p : Option Address) (v : BitVec 32) :
    d.Valid (setErr p v m) := by
  cases p with
  | none => exact h
  | some y =>
    intro q hq x hx
    obtain ⟨a, o, ho, l, w, z⟩ := h q hq x hx
    refine ⟨a, ?_⟩
    change ∃ o, (write m y 0 (encode 32 v))[x.block]? = some o ∧ _
    by_cases e : y.block = x.block
    · refine ⟨{ o with bytes := writeBytes o.bytes (y.offset + 0) (encode 32 v) },
        by simp [write, Array.getElem?_modify, e, ho], l, w, ?_⟩
      simpa only [StackNeutral.writeBytes_size] using z
    · exact ⟨o, by simp [write, Array.getElem?_modify, e, ho], l, w, z⟩

/-- Clear every supplied counter, reaching the test of abandon. -/
theorem zero (h : d.Valid m) (arg : Ptr) (a : Bits 32) (bz : Ptr) :
    Goes E 8 (.bb43 arg a (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) bz) m
      (.bb55 arg a (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) bz) (d.put {} m) := by
  have h1 := h.store d.il 0
  have h2 := h1.store d.ih 0
  have h3 := h2.store d.ol 0
  let l := errPtr d.il
  let i := errPtr d.ih
  let o := errPtr d.ol
  let u := errPtr d.oh
  exact (((goes_err (h d.il (by simp [slots])) 0
    (l := .bb43 arg a l i o u bz) (t := .bb45 arg a l i o u bz)
    (l' := .bb46 arg a l i o u bz) rfl rfl).trans
    (goes_err (h1 d.ih (by simp [slots])) 0 (t := .bb48 arg a l i o u bz)
      (l' := .bb49 arg a l i o u bz) rfl rfl)).trans
    (goes_err (h2 d.ol (by simp [slots])) 0 (t := .bb51 arg a l i o u bz)
      (l' := .bb52 arg a l i o u bz) rfl rfl)).trans
    (goes_err (h3 d.oh (by simp [slots])) 0 (t := .bb54 arg a l i o u bz) rfl rfl)

/-- The four words of the stream, starting at byte 5016 of the handle. -/
structure Totals (m : Mem) (b : Nat) (c : Counts) : Prop where
  region : Region m ⟨b, 0⟩ 5104
  il : field m ⟨b, 0⟩ 5028 4 = some (encode 32 c.inLo.toBitVec)
  ih : field m ⟨b, 0⟩ 5032 4 = some (encode 32 c.inHi.toBitVec)
  ol : field m ⟨b, 0⟩ 5052 4 = some (encode 32 c.outLo.toBitVec)
  oh : field m ⟨b, 0⟩ 5056 4 = some (encode 32 c.outHi.toBitVec)

theorem Totals.store (h : Totals m b c) {p : Option Address}
    (apart : ∀ x, p = some x → x.block ≠ b) (v : BitVec 32) :
    Totals (setErr p v m) b c := by
  have eq : (setErr p v m)[b]? = m[b]? := by
    cases p with
    | none => rfl
    | some x => simp [setErr, Option.elim, write, Array.getElem?_modify, apart x rfl]
  refine ⟨region_err h.region _, ?_, ?_, ?_, ?_⟩
  all_goals unfold field; rw [eq]
  exacts [h.il, h.ih, h.ol, h.oh]

/-- The load of the corresponding stream field only happens on the non-null path. -/
theorem copy {p : Option Address} (h : ∀ x, p = some x → IntAt m x)
    (r : Region m ⟨b, 0⟩ 5104) (j align : Nat) {v : BitVec 32}
    (read : field m ⟨b, 0⟩ (5016 + j) 4 = some (encode 32 v))
    (fits : 5016 + j + 4 ≤ 5104) (ha : (5016 + j) % align = 0)
    {l t l' : Label}
    (test : step E l = (do
      let i ← ptrNe E (errPtr p) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l')))
    (save : step E t = (do
      let s ← gep (.mem b 0) [5016]
      let x ← gep s [j]
      let y ← load 32 x align
      store y (errPtr p) 4
      pure (.jump l'))) :
    Goes E 2 l m l' (setErr p v m) := by
  have hc := run_ptrNe (E := E) (errPtr_usable h) (usable_null m)
  cases p with
  | none =>
    refine (Goes.one ?_).mono (by omega)
    rw [test]
    simp only [run_bind, hc, Bits.run_branch, show (errPtr none != Ptr.null) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | some x =>
    refine Goes.trans (n := 1) (n' := 1) (m' := m) (l' := t) (Goes.one ?_) (Goes.one ?_)
    · rw [test]
      simp only [run_bind, hc, Bits.run_branch, show (errPtr (some x) != Ptr.null) = true from rfl,
        ↓reduceIte, run_pure]
    · rw [save, run_bind, gep_handle r (by decide) (by decide) (by decide)]
      dsimp only
      rw [Int.zero_add, run_bind, gep_handle r (by decide) (by omega) (by omega)]
      dsimp only
      rw [run_bind, show (5016 : Int) + j = ((5016 + j : Nat) : Int) by omega,
        load_field (by decide) r read (decode_encode32 v) (by decide) fits ha]
      simp only [run_bind, run_store_err (h x rfl), run_pure]

/-- All totals have been copied before the final BZ_SETERR. -/
theorem report (h : d.Valid m) (apart : d.Apart b) (r : Totals m b c) (arg : Ptr) :
    Goes E 8 (.bb143 arg (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh) (.mem b 0)) m
      (.bb167 arg (.mem b 0)) (d.put c m) := by
  have h1 := h.store d.il c.inLo.toBitVec
  have h2 := h1.store d.ih c.inHi.toBitVec
  have h3 := h2.store d.ol c.outLo.toBitVec
  have r1 := r.store (apart d.il (by simp [slots])) c.inLo.toBitVec
  have r2 := r1.store (apart d.ih (by simp [slots])) c.inHi.toBitVec
  have r3 := r2.store (apart d.ol (by simp [slots])) c.outLo.toBitVec
  let l := errPtr d.il
  let i := errPtr d.ih
  let o := errPtr d.ol
  let u := errPtr d.oh
  let bz := Ptr.mem b 0
  exact (((copy (h d.il (by simp [slots])) r.region 12 4 r.il (by decide) (by decide)
    (l := .bb143 arg l i o u bz) (t := .bb145 arg l i o u bz)
    (l' := .bb149 arg i o u bz) rfl rfl).trans
    (copy (h1 d.ih (by simp [slots])) r1.region 16 8 r1.ih (by decide) (by decide)
      (t := .bb151 arg i o u bz) (l' := .bb155 arg o u bz) rfl rfl)).trans
    (copy (h2 d.ol (by simp [slots])) r2.region 36 4 r2.ol (by decide) (by decide)
      (t := .bb157 arg o u bz) (l' := .bb161 arg u bz) rfl rfl)).trans
    (copy (h3 d.oh (by simp [slots])) r3.region 40 8 r3.oh (by decide) (by decide)
      (t := .bb163 arg u bz) rfl rfl)

end Counters

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

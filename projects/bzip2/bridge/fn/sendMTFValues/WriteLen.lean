import fn.sendMTFValues.WriteBase
import Bzip2.Proofs.Compress.WriteLengths

/-!
# `sendMTFValues`: the code lengths (`compress.c:529-542`)

`len_goes`: for each table the first length in 5 bits, then for each symbol the steps `10` or
`11` to its length and a `0`, one `bsW` each: the bits `Lengths.tablesBits` of the Oracle's
tables, which are those of the Oracle's `writeLengths` (`writes_writeLengths`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Tables (written)
open Bzip2.Proofs.Compress.Lengths (deltaBits lensBits tableBits tablesBits)

/-- `s->len[t][v]`. -/
def lenOf (c : Call) (t v : Nat) : Nat := (c.tables.len[t]!)[v]!

/-- The lengths of table `t`. -/
def lensOf (c : Call) (t : Nat) : List Nat := (List.range' 0 c.alpha).map (lenOf c t)

theorem lenOf_bounds {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) {t v : Nat}
    (ht : t < c.nGroups) (hv : v < c.alpha) : 1 ≤ lenOf c t v ∧ lenOf c t v ≤ 17 :=
  (assert_bounds h.1.hyps.toInputs).2.2.2.1 t ht v hv

theorem alpha_bounds {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    2 ≤ c.alpha ∧ c.alpha ≤ 258 := by
  have := h.1.hyps.nInUse_le
  unfold Call.alpha
  omega

/-- The Oracle's lists of lengths are `lensOf`, table by table. -/
theorem tables_lens {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    c.tables.len.toList.map Array.toList = (List.range' 0 c.nGroups).map (lensOf c) := by
  obtain ⟨h2, h258⟩ := alpha_bounds h
  obtain ⟨hsz, hone⟩ := Bzip2.Proofs.Huffman.Tables.choose_lengths c.mtfv c.alpha h2 h258
  have hg : c.tables.nGroups = c.nGroups := (sizes_of_hyps h.1.hyps).1
  change c.tables.len.size = c.tables.nGroups at hsz
  apply List.ext_getElem
  · simp [hsz, hg]
  · intro t h1 h3
    have ht : t < c.tables.len.size := by simpa using h1
    have hsize : (c.tables.len[t]!).size = c.alpha := (hone t (by
      change t < c.tables.nGroups
      omega)).1
    rw [List.getElem_map, List.getElem_map, List.getElem_range', Array.getElem_toList,
      ← getElem!_pos c.tables.len t ht, Nat.zero_add, Nat.one_mul]
    apply List.ext_getElem
    · simp [lensOf, hsize]
    · intro v h4 h5
      have hv : v < (c.tables.len[t]!).size := by simpa using h4
      simp only [lensOf, lenOf, List.getElem_map, List.getElem_range', Nat.zero_add,
        Nat.one_mul, Array.getElem_toList]
      rw [getElem!_pos (c.tables.len[t]!) v hv]

private theorem written22 : written 2 2 = [true, false] := rfl

private theorem written23 : written 2 3 = [true, true] := rfl

private theorem written10 : written 1 0 = [false] := rfl

private theorem dec32 (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 17) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 k))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (k - 1)), m) := by
  have a : BitVec.saddOverflow (BitVec.ofNat 32 k) (BitVec.ofInt 32 (-1)) = false := by
    interval_cases k <;> decide
  have b : BitVec.ofNat 32 k + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (k - 1) := by
    interval_cases k <;> decide
  rw [run_add_nsw (by rw [a]; decide), b]

/-- The steps up: `k` times `10`. -/
def ups (k : Nat) : List Bool := (List.replicate k [true, false]).flatten

/-- The steps down: `k` times `11`. -/
def downs (k : Nat) : List Bool := (List.replicate k [true, true]).flatten

private theorem deltaBits_eq (curr len : Nat) :
    deltaBits curr len = ups (len - curr) ++ downs (max curr len - len) := by
  unfold deltaBits ups downs
  split
  · rw [show max curr len - len = 0 by omega]
    simp
  · rw [show len - curr = 0 by omega, show max curr len - len = curr - len by omega]
    simp

section
variable (E : Env) (c : Call) (st : Nat) (m1 : Mem)

private abbrev S : Ptr := .mem c.sb c.so
private abbrev V : Ptr := .mem c.vb c.vo
private abbrev A : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.alpha)
private abbrev G : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nGroups)
private abbrev N : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors)
/-- A number as an `i32`. -/
local notation "w32 " n => Bits.ofBitVec (BitVec.ofNat 32 n)

variable (hb : bsW.Spec E (E.call "bsW")) (h : Start E c st m1) (nB : BitVec 32)
include hb h

/-- The test of the loop over the tables (`compress.c:531`). -/
private def headT (t : Nat) : Label :=
  .bb2327 (w32 t) (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)

/-- The test of the loop over a table's symbols (`compress.c:534`). -/
private def headV (t v curr : Nat) : Label :=
  .bb2336 (w32 v) (w32 curr) (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t)

/-- The test of the loop of steps up (`compress.c:535`). -/
private def headUp (t v curr : Nat) : Label :=
  .bb2339 (w32 curr) (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v)

/-- The test of the loop of steps down (`compress.c:536`). -/
private def headDown (t v curr : Nat) : Label :=
  .bb2351 (w32 curr) (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v)

omit hb in
/-- `s->len[t][v]`, as `compress.c:535` and `536` load it. -/
private theorem loadLen {bits : List Bool} {last : Option Nat} {m : Mem}
    (o : Out c m1 bits last m) (t v : Nat) (ht : t < c.nGroups) (hv : v < c.alpha) :
    (gep (.mem c.sb c.so) [37708]).run m = .ok (.mem c.sb (c.so + 37708 : Nat), m) ∧
    (gep (.mem c.sb (c.so + 37708 : Nat)) [(t : Int) * 258]).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) ∧
    (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) [(v : Int)]).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * t + v : Nat), m) ∧
    (load 8 (.mem c.sb (c.so + 37708 + 258 * t + v : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 (lenOf c t v)), m) := by
  have hg := nGroups_bounds c
  have ha := alpha_bounds h
  refine ⟨gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega),
    gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega),
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega),
    load_8 o.s_obj _ _ (by omega) ?_⟩
  rw [o.s_byte h (by unfold NotWriter; omega)]
  exact h.2.len_bytes t ht v hv

/-- The steps up (`compress.c:535`). -/
private theorem loopUp (t v : Nat) (ht : t < c.nGroups) (hv : v < c.alpha) :
    ∀ k curr, lenOf c t v - curr = k → curr ≤ 17 → ∀ (m : Mem) (bits : List Bool)
      (last : Option Nat), Out c m1 bits last m → (bits ++ ups k).length ≤ writeBound c →
      Goes E (2 * k + 1) (headUp c nB t v curr) m
        (headDown c nB t v (max curr (lenOf c t v))) fun m' =>
        ∃ last', Out c m1 (bits ++ ups k) last' m' := by
  have hl := lenOf_bounds h ht hv
  have hg := nGroups_bounds c
  have ha := alpha_bounds h
  intro k
  induction k with
  | zero =>
    intro curr hk hc m bits last o _
    obtain ⟨g1, g2, g3, l1⟩ := loadLen E c st m1 h o t v ht hv
    refine Goes.block (l' := headDown c nB t v (max curr (lenOf c t v))) (m' := m) ?_
      (Goes.done ⟨last, by simpa [ups] using o⟩)
    rw [show max curr (lenOf c t v) = curr by omega]
    simp only [step, headUp, headDown, bb2339, run_bind, bits_simp, g1, idx32 t (by omega), g2,
      idx32 v (by omega), g3, l1, setWidth32_byte (lenOf c t v) (by omega), Bits.slt_ofBitVec,
      Bits.run_branch, slt_ofNat32 curr (lenOf c t v) (by omega) (by omega),
      show ¬ curr < lenOf c t v by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  | succ k ih =>
    intro curr hk hc m bits last o hbound
    have hlt : curr < lenOf c t v := by omega
    have hsplit : ups (k + 1) = [true, false] ++ ups k := by
      simp [ups, List.replicate_succ]
    rw [hsplit, ← List.append_assoc] at hbound
    rw [hsplit, ← List.append_assoc]
    obtain ⟨g1, g2, g3, l1⟩ := loadLen E c st m1 h o t v ht hv
    have b1 : (step E (headUp c nB t v curr)).run m = .ok (.jump
        (.bb2348 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v) (w32 curr)),
        m) := by
      simp only [step, headUp, bb2339, run_bind, bits_simp, g1, idx32 t (by omega), g2,
        idx32 v (by omega), g3, l1, setWidth32_byte (lenOf c t v) (by omega), Bits.slt_ofBitVec,
        Bits.run_branch, slt_ofNat32 curr (lenOf c t v) (by omega) (by omega), hlt, decide_true,
        ↓reduceIte]
      rfl
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 2 2 (by omega) (by omega) (by omega)
      (by simp only [List.length_append] at hbound; omega)
    rw [written22] at o'
    have b2 : (step E (.bb2348 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v)
        (w32 curr))).run m = .ok (.jump (headUp c nB t v (curr + 1)), m') := by
      simp only [step, bb2348, run_bind, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl]
      rw [hrun]
      simp only [bits_simp, run_bind, run_pure, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        addn curr 1 (by omega)]
      rfl
    have rest := ih (curr + 1) (by omega) (by omega) m' _ _ o' hbound
    rw [show max (curr + 1) (lenOf c t v) = max curr (lenOf c t v) by omega] at rest
    exact (Goes.block b1 (Goes.block b2 rest)).mono (by omega)

/-- The steps down (`compress.c:536`), and the `0` after them (`compress.c:537`). -/
private theorem loopDown (t v : Nat) (ht : t < c.nGroups) (hv : v < c.alpha) :
    ∀ k curr, curr - lenOf c t v = k → lenOf c t v ≤ curr → curr ≤ 17 → ∀ (m : Mem)
      (bits : List Bool) (last : Option Nat), Out c m1 bits last m →
      (bits ++ (downs k ++ [false])).length ≤ writeBound c →
      Goes E (2 * k + 2) (headDown c nB t v curr) m
        (headV c nB t (v + 1) (lenOf c t v)) fun m' =>
        ∃ last', Out c m1 (bits ++ (downs k ++ [false])) last' m' := by
  have hl := lenOf_bounds h ht hv
  have hg := nGroups_bounds c
  have ha := alpha_bounds h
  intro k
  induction k with
  | zero =>
    intro curr hk hle hc m bits last o hbound
    have e : curr = lenOf c t v := by omega
    obtain ⟨g1, g2, g3, l1⟩ := loadLen E c st m1 h o t v ht hv
    have b1 : (step E (headDown c nB t v curr)).run m = .ok (.jump
        (.bb2362 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v) (w32 curr)),
        m) := by
      simp only [step, headDown, bb2351, run_bind, bits_simp, g1, idx32 t (by omega), g2,
        idx32 v (by omega), g3, l1, setWidth32_byte (lenOf c t v) (by omega), Bits.slt_ofBitVec,
        Bits.run_branch, slt_ofNat32 (lenOf c t v) curr (by omega) (by omega),
        show ¬ lenOf c t v < curr by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 1 0 (by omega) (by omega) (by omega)
      (by simp only [List.length_append] at hbound; omega)
    rw [written10] at o'
    have b2 : (step E (.bb2362 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v)
        (w32 curr))).run m = .ok (.jump (headV c nB t (v + 1) (lenOf c t v)), m') := by
      simp only [step, bb2362, run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl]
      rw [hrun]
      simp only [bits_simp, run_bind, run_pure, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        addn v 1 (by omega)]
      rw [e]
      rfl
    exact Goes.block b1 (Goes.block b2 (Goes.done ⟨_, by simpa [downs] using o'⟩))
  | succ k ih =>
    intro curr hk hle hc m bits last o hbound
    have hlt : lenOf c t v < curr := by omega
    have hsplit : downs (k + 1) ++ [false] = [true, true] ++ (downs k ++ [false]) := by
      simp [downs, List.replicate_succ]
    rw [hsplit, ← List.append_assoc] at hbound
    rw [hsplit, ← List.append_assoc]
    obtain ⟨g1, g2, g3, l1⟩ := loadLen E c st m1 h o t v ht hv
    have b1 : (step E (headDown c nB t v curr)).run m = .ok (.jump
        (.bb2360 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v) (w32 curr)),
        m) := by
      simp only [step, headDown, bb2351, run_bind, bits_simp, g1, idx32 t (by omega), g2,
        idx32 v (by omega), g3, l1, setWidth32_byte (lenOf c t v) (by omega), Bits.slt_ofBitVec,
        Bits.run_branch, slt_ofNat32 (lenOf c t v) curr (by omega) (by omega), hlt, decide_true,
        ↓reduceIte]
      rfl
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 2 3 (by omega) (by omega) (by omega)
      (by simp only [List.length_append] at hbound; omega)
    rw [written23] at o'
    have b2 : (step E (.bb2360 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t) (w32 v)
        (w32 curr))).run m = .ok (.jump (headDown c nB t v (curr - 1)), m') := by
      simp only [step, bb2360, run_bind, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
        show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl]
      rw [hrun]
      simp only [bits_simp, run_bind, run_pure, dec32 curr (by omega) hc]
      rfl
    have rest := ih (curr - 1) (by omega) (by omega) (by omega) m' _ _ o' hbound
    exact (Goes.block b1 (Goes.block b2 rest)).mono (by omega)

/-- The symbols of one table (`compress.c:534-538`). -/
private theorem loopV (t : Nat) (ht : t < c.nGroups) :
    ∀ n v, v + n = c.alpha → ∀ curr, 1 ≤ curr → curr ≤ 17 → ∀ (m : Mem) (bits : List Bool)
      (last : Option Nat), Out c m1 bits last m →
      (bits ++ lensBits curr ((List.range' v n).map (lenOf c t))).length ≤ writeBound c →
      Goes E (80 * n + 2) (headV c nB t v curr) m (headT c nB (t + 1)) fun m' =>
        ∃ last', Out c m1 (bits ++ lensBits curr ((List.range' v n).map (lenOf c t))) last' m' := by
  have hg := nGroups_bounds c
  have ha := alpha_bounds h
  intro n
  induction n with
  | zero =>
    intro v hv curr _ _ m bits last o _
    have e : v = c.alpha := by omega
    subst e
    refine Goes.block (l' := .bb2366 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t))
      (m' := m) ?_ (Goes.block (l' := headT c nB (t + 1)) (m' := m) ?_
        (Goes.done ⟨last, by simpa [lensBits] using o⟩))
    · simp only [step, headV, bb2336, run_bind,
        br_slt c.alpha c.alpha (by omega) (by omega), Nat.lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte, run_pure]
    · simp only [step, headT, bb2366, run_bind, run_pure, bits_simp,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn t 1 (by omega)]
  | succ n ih =>
    intro v hv curr hc1 hc m bits last o hbound
    have hvlt : v < c.alpha := by omega
    have hl := lenOf_bounds h ht hvlt
    set len := lenOf c t v with hlen
    have hsplit : lensBits curr ((List.range' v (n + 1)).map (lenOf c t)) =
        ups (len - curr) ++ (downs (max curr len - len) ++ [false]) ++
          lensBits len ((List.range' (v + 1) n).map (lenOf c t)) := by
      rw [List.range'_succ, List.map_cons, lensBits, deltaBits_eq]
      simp [List.append_assoc, hlen]
    rw [hsplit, List.append_assoc (ups _), ← List.append_assoc bits,
      ← List.append_assoc (bits ++ _)] at hbound
    rw [hsplit, List.append_assoc (ups _), ← List.append_assoc bits,
      ← List.append_assoc (bits ++ _)]
    have b1 : (step E (headV c nB t v curr)).run m = .ok (.jump (headUp c nB t v curr), m) := by
      simp only [step, headV, headUp, bb2336, run_bind, bits_simp, Bits.slt_ofBitVec,
        Bits.run_branch, slt_ofNat32 v c.alpha (by omega) (by omega), hvlt, decide_true,
        ↓reduceIte]
      rfl
    have r1 := loopUp E c st m1 hb h nB t v ht hvlt (len - curr) curr (by omega) hc m bits last o
      (by simp only [List.length_append] at hbound ⊢; omega)
    rw [← hlen] at r1
    have r2 := Goes.trans r1 (Q := fun m' => ∃ last',
        Out c m1 ((bits ++ ups (len - curr)) ++ (downs (max curr len - len) ++ [false])) last' m')
      (l2 := headV c nB t (v + 1) len) (K2 := 2 * (max curr len - len) + 2)
      (fun m2 ⟨last2, o2⟩ => by
        have r := loopDown E c st m1 hb h nB t v ht hvlt (max curr len - len) (max curr len)
          (by rw [← hlen]) (by rw [← hlen]; omega) (by omega) m2 _ _ o2
          (by simp only [List.length_append] at hbound ⊢; omega)
        rw [← hlen] at r
        exact r)
    have r3 := Goes.trans r2 (Q := fun m' => ∃ last', Out c m1
        (((bits ++ ups (len - curr)) ++ (downs (max curr len - len) ++ [false])) ++
          lensBits len ((List.range' (v + 1) n).map (lenOf c t))) last' m')
      (l2 := headT c nB (t + 1)) (K2 := 80 * n + 2)
      (fun m3 ⟨last3, o3⟩ => ih (v + 1) (by omega) len hl.1 hl.2 m3 _ _ o3 hbound)
    exact (Goes.block b1 r3).mono (by omega)

/-- The loop over the tables (`compress.c:531-539`). -/
private theorem loopT :
    ∀ n t, t + n = c.nGroups → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m →
      (bits ++ tablesBits ((List.range' t n).map (lensOf c))).length ≤ writeBound c →
      Goes E (20650 * n + 1) (headT c nB t) m
        (.bb2368 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB)) fun m' =>
        ∃ last', Out c m1 (bits ++ tablesBits ((List.range' t n).map (lensOf c))) last' m' := by
  have hg := nGroups_bounds c
  have ha := alpha_bounds h
  intro n
  induction n with
  | zero =>
    intro t ht m bits last o _
    have e : t = c.nGroups := by omega
    subst e
    refine Goes.block (l' := .bb2368 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB)) (m' := m)
      ?_ (Goes.done ⟨last, by simpa [tablesBits] using o⟩)
    simp only [step, headT, bb2327, run_bind,
      br_slt c.nGroups c.nGroups (by omega) (by omega), Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro t ht m bits last o hbound
    have htlt : t < c.nGroups := by omega
    have h0 : 0 < c.alpha := by omega
    have hl := lenOf_bounds h htlt h0
    set first := lenOf c t 0 with hfirst
    have hsplit : tablesBits ((List.range' t (n + 1)).map (lensOf c)) =
        written 5 first ++ lensBits first (lensOf c t) ++
          tablesBits ((List.range' (t + 1) n).map (lensOf c)) := by
      have hh : (lensOf c t).headD 0 = first := by
        obtain ⟨a, ha⟩ : ∃ a, c.alpha = a + 1 := ⟨c.alpha - 1, by omega⟩
        simp [lensOf, ha, List.range'_succ, hfirst]
      rw [List.range'_succ, List.map_cons]
      unfold tablesBits
      rw [List.map_cons, List.flatten_cons, tableBits, hh]
    rw [hsplit, ← List.append_assoc, ← List.append_assoc] at hbound
    rw [hsplit, ← List.append_assoc, ← List.append_assoc]
    have b1 : (step E (headT c nB t)).run m = .ok (.jump
        (.bb2329 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t)), m) := by
      simp only [step, headT, bb2327, run_bind,
        br_slt t c.nGroups (by omega) (by omega), htlt, decide_true, ↓reduceIte, run_pure]
    obtain ⟨g1, g2, -, -⟩ := loadLen E c st m1 h o t 0 htlt h0
    have g0 : (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) []).run m =
        .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) :=
      gep0 o.s_obj _ (by omega) (by omega)
    have l2 : (load 8 (.mem c.sb (c.so + 37708 + 258 * t : Nat)) 2).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 first), m) := by
      have hso := h.1.hyps.s_align
      have hobj := o.s_obj.size
      refine load_enc o.s_obj 8 _ 2 _ (by omega) (by omega) ?_ (decode8 _)
      have hbyte : (bytesOf m c.sb)[c.so + 37708 + 258 * t]! = .val (BitVec.ofNat 8 first) := by
        rw [o.s_byte h (by unfold NotWriter; omega)]
        exact h.2.len_bytes t htlt 0 h0
      rw [show 8 / 8 = 1 from rfl, readBytes_one (by omega), hbyte, bsW.encode8]
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 5 first (by omega) (by omega) (by omega)
      (by simp only [List.length_append] at hbound; omega)
    have b2 : (step E (.bb2329 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 t))).run m =
        .ok (.jump (headV c nB t 0 first), m') := by
      simp only [step, bb2329, run_bind, bits_simp, g1, idx32 t (by omega), g2, g0, l2,
        setWidth32_byte first (by omega), show (5 : BitVec 32) = BitVec.ofNat 32 5 from rfl]
      rw [hrun]
      rfl
    have r1 := loopV E c st m1 hb h nB t htlt c.alpha 0 (by omega) first hl.1 hl.2 m' _ _ o'
      (by
        change (bits ++ written 5 first ++ lensBits first (lensOf c t)).length ≤ writeBound c
        simp only [List.length_append] at hbound ⊢; omega)
    have r2 := Goes.trans r1 (Q := fun m'' => ∃ last', Out c m1
        (((bits ++ written 5 first) ++ lensBits first (lensOf c t)) ++
          tablesBits ((List.range' (t + 1) n).map (lensOf c))) last' m'')
      (l2 := .bb2368 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB)) (K2 := 20650 * n + 1)
      (fun m3 ⟨last3, o3⟩ => ih (t + 1) (by omega) m3 _ _ o3 hbound)
    exact (Goes.block b1 (Goes.block b2 r2)).mono (by omega)

omit nB in
/-- **The code lengths** (`compress.c:529-542`): from `compress.c:529` (`bb2324`) the run writes
`tablesBits` through `bsW.Spec` and reaches `compress.c:546` (`bb2378`). -/
theorem len_goes (m : Mem) (bits : List Bool) (last : Option Nat) (o : Out c m1 bits last m)
    (hbound : (bits ++ tablesBits (c.tables.len.toList.map Array.toList)).length ≤
      writeBound c) :
    Goes E 123903 (.bb2324 (S c) (V c) (A c) (G c) (N c)) m (.bb2378 (S c) (V c) (G c) (N c))
      fun m' => ∃ last',
        Out c m1 (bits ++ tablesBits (c.tables.len.toList.map Array.toList)) last' m' := by
  have hg := nGroups_bounds c
  rw [tables_lens h] at hbound ⊢
  obtain ⟨x, lx⟩ := o.numZ
  have g : (gep (.mem c.sb c.so) [116]).run m = .ok (.mem c.sb (c.so + 116 : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  have b1 : (step E (.bb2324 (S c) (V c) (A c) (G c) (N c))).run m =
      .ok (.jump (headT c x 0), m) := by
    simp only [step, bb2324, headT, run_bind, run_pure, g, lx]
    rfl
  have r1 := loopT E c st m1 hb h x c.nGroups 0 (by omega) m bits last o hbound
  have r2 := Goes.trans r1 (Q := fun m' => ∃ last',
      Out c m1 (bits ++ tablesBits ((List.range' 0 c.nGroups).map (lensOf c))) last' m')
    (l2 := .bb2378 (S c) (V c) (G c) (N c)) (K2 := 1) (fun m4 ⟨last4, o4⟩ => by
      have g6 : (gep (.mem c.sb c.so) [656]).run m4 = .ok (.mem c.sb (c.so + 656 : Nat), m4) :=
        gepn o4.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
      have e : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
        have := h.1.hyps.verbosity_lt
        rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]
        exact decide_eq_false (by omega)
      refine Goes.block (l' := .bb2378 (S c) (V c) (G c) (N c)) (m' := m4) ?_
        (Goes.done ⟨last4, o4⟩)
      simp only [step, bb2368, run_bind, g6, o4.verbosity h, Bits.sle_ofBitVec, e,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure])
  exact (Goes.block b1 r2).mono (by omega)

end

end Bzip2.Bridge.Fn.sendMTFValues

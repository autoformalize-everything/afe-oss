import Bzip2.Spec.Bwt
import Mathlib.Data.Fintype.EquivFin

/-!
# The rows of the inverse transform: `slot` and `next`

The decoder fills its table with a stable counting sort of the last column `L`: index `i` goes
to row `cftab[L[i]]` plus the number of earlier equal bytes (`decompress.c:566-569`), and the
row's upper bits then hold `i` (`decompress.c:568`). The spec calls the row `slot L i` and its
inverse `next L r`. This module proves, about the spec alone, that `slot` places the bytes in
unsigned order and keeps equal bytes in index order (`slot_lt_slot_iff`), that it is a
bijection of the rows `0 .. L.length - 1`, and that `next` is its inverse
(`next_slot`, `slot_next`), so `next` permutes the rows too (`map_next_perm`).

Edge case: `next` is `0` outside the rows, and on an empty column (`next_lt` needs a row).
-/

namespace Bzip2.Proofs.Bwt.Slots

open Bzip2

/-- `next` stays inside a nonempty column. -/
theorem next_lt (L : List UInt8) (hL : 0 < L.length) (i : Nat) :
    Spec.Bwt.next L i < L.length := by
  unfold Spec.Bwt.next
  cases hf : (List.range L.length).find? (fun j => Spec.Bwt.slot L j == i) with
  | none => simpa [hf] using hL
  | some j =>
    have hm : j ∈ List.range L.length := List.mem_of_find?_eq_some hf
    simpa only [hf, Option.getD_some, List.mem_range] using hm

/-- Every last-column index fills a row inside the table. This is the bound needed by the
link update (`decompress.c:568`). -/
theorem slot_lt (L : List UInt8) (i : Nat) (hi : i < L.length) :
    Spec.Bwt.slot L i < L.length := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [Spec.Bwt.slot, Spec.Bwt.cftab, List.getD_cons_zero,
        List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
      have h : ((a :: l).filter (· < a)).length < (a :: l).length := by
        simpa using Nat.lt_succ_of_le
          (List.length_filter_le (fun x : UInt8 => decide (x < a)) l)
      exact h
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have h := ih i hi'
      simp only [Spec.Bwt.slot, Spec.Bwt.cftab] at h ⊢
      simp only [List.getD_cons_succ, List.take_succ_cons, List.filter_cons,
        List.length_cons] at *
      split_ifs with hlt heq
      · have heq' : a = l.getD i 0 := by simpa using heq
        subst a
        simp at hlt
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · omega

private theorem cftab_add_count_le (L : List UInt8) (a b : UInt8) (hab : a < b) :
    Spec.Bwt.cftab L a + L.count a ≤ Spec.Bwt.cftab L b := by
  induction L with
  | nil => simp [Spec.Bwt.cftab]
  | cons x xs ih =>
    have h := ih
    simp only [Spec.Bwt.cftab, List.filter_cons, List.count_cons] at *
    by_cases hxa : x < a
    · have hxb : x < b := UInt8.lt_iff_toNat_lt.mpr
        (Nat.lt_trans (UInt8.lt_iff_toNat_lt.mp hxa) (UInt8.lt_iff_toNat_lt.mp hab))
      have hne : x ≠ a := by
        intro he
        subst x
        simp at hxa
      simp [hxa, hxb, hne] at *
      omega
    · by_cases hxe : x = a
      · subst x
        simp [hab] at *
        omega
      · by_cases hxb : x < b
        · simp [hxa, hxe, hxb] at *
          omega
        · simp [hxa, hxe, hxb] at *
          omega

private theorem slot_lt_of_byte_lt (L : List UInt8) (i j : Nat) (hi : i < L.length)
    (hbyte : L.getD i 0 < L.getD j 0) :
    Spec.Bwt.slot L i < Spec.Bwt.slot L j := by
  have hp : (L.take i).count (L.getD i 0) < L.count (L.getD i 0) := by
    simpa [List.getD, hi] using
      (List.count_getElem_take_lt_count (xs := L) (i := i))
  have hc := cftab_add_count_le L (L.getD i 0) (L.getD j 0) hbyte
  simp only [Spec.Bwt.slot]
  rw [← List.count_eq_length_filter, ← List.count_eq_length_filter]
  omega

private theorem slot_strict_same_byte (L : List UInt8) (i j : Nat) (hi : i < L.length)
    (hij : i < j) (heq : L.getD i 0 = L.getD j 0) :
    Spec.Bwt.slot L i < Spec.Bwt.slot L j := by
  have hcount : (L.take i).count (L.getD i 0) <
      (L.take j).count (L.getD i 0) := by
    have hsucc : (L.take (i + 1)).count (L.getD i 0) =
        (L.take i).count (L.getD i 0) + 1 := by
      simpa [List.getD, hi] using (List.count_getElem_take_succ (xs := L) (i := i))
    have hmono : (L.take (i + 1)).count (L.getD i 0) ≤
        (L.take j).count (L.getD i 0) :=
      (List.take_sublist_take_left (Nat.succ_le_iff.mpr hij)).count_le _
    omega
  unfold Spec.Bwt.slot
  rw [← heq]
  rw [← List.count_eq_length_filter, ← List.count_eq_length_filter]
  omega

/-- Distinct positions in the last column occupy distinct rows. -/
theorem slot_injective (L : List UInt8) (i j : Nat) (hi : i < L.length)
    (hj : j < L.length) (hslot : Spec.Bwt.slot L i = Spec.Bwt.slot L j) : i = j := by
  by_contra hne
  have horder : i < j ∨ j < i := by omega
  rcases lt_trichotomy (L.getD i 0).toNat (L.getD j 0).toNat with hlt | heq | hgt
  · have h := slot_lt_of_byte_lt L i j hi (UInt8.lt_iff_toNat_lt.mpr hlt)
    omega
  · have heq' : L.getD i 0 = L.getD j 0 := UInt8.toNat_inj.mp heq
    rcases horder with hij | hji
    · have h := slot_strict_same_byte L i j hi hij heq'
      omega
    · have h := slot_strict_same_byte L j i hj hji heq'.symm
      omega
  · have h := slot_lt_of_byte_lt L j i hj (UInt8.lt_iff_toNat_lt.mpr hgt)
    omega

/-- Looking up the row filled by a last-column position gives that position back. -/
theorem next_slot (L : List UInt8) (i : Nat) (hi : i < L.length) :
    Spec.Bwt.next L (Spec.Bwt.slot L i) = i := by
  unfold Spec.Bwt.next
  have hf : (List.range L.length).find?
      (fun j => Spec.Bwt.slot L j == Spec.Bwt.slot L i) = some i := by
    apply List.find?_eq_some_iff_getElem.mpr
    constructor
    · simp
    · refine ⟨i, by simpa using hi, ?_, ?_⟩
      · simp
      · intro j hj
        have hj' : j < L.length := by omega
        have hne : Spec.Bwt.slot L j ≠ Spec.Bwt.slot L i := by
          intro heq
          have hji := slot_injective L j i hj' hi heq
          omega
        simp [hne]
  simp [hf]

/-- Every row is filled by one last-column position. -/
theorem slot_surjective (L : List UInt8) (r : Nat) (hr : r < L.length) :
    ∃ i, i < L.length ∧ Spec.Bwt.slot L i = r := by
  let f : Fin L.length → Fin L.length := fun i =>
    ⟨Spec.Bwt.slot L i.val, slot_lt L i.val i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact slot_injective L i.val j.val i.isLt j.isLt (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

/-- `next` and `slot` are inverse on the rows. -/
theorem slot_next (L : List UInt8) (r : Nat) (hr : r < L.length) :
    Spec.Bwt.slot L (Spec.Bwt.next L r) = r := by
  obtain ⟨i, hi, hs⟩ := slot_surjective L r hr
  rw [← hs, next_slot L i hi]

/-- The rows are in unsigned byte order, equal bytes in index order: the stable counting sort
of `decompress.c:566-569`. -/
theorem slot_lt_slot_iff (L : List UInt8) (i j : Nat)
    (hi : i < L.length) (hj : j < L.length) :
    Spec.Bwt.slot L i < Spec.Bwt.slot L j ↔
      L.getD i 0 < L.getD j 0 ∨
        (L.getD i 0 = L.getD j 0 ∧ i < j) := by
  constructor
  · intro h
    rcases lt_trichotomy (L.getD i 0).toNat (L.getD j 0).toNat with hlt | heq | hgt
    · exact Or.inl (UInt8.lt_iff_toNat_lt.mpr hlt)
    · right
      have hbyte : L.getD i 0 = L.getD j 0 := UInt8.toNat_inj.mp heq
      refine ⟨hbyte, ?_⟩
      by_contra hnot
      have hji : j ≤ i := by omega
      rcases eq_or_lt_of_le hji with heqij | hltji
      · subst i
        omega
      · have h' := slot_strict_same_byte L j i hj hltji hbyte.symm
        omega
    · have h' := slot_lt_of_byte_lt L j i hj (UInt8.lt_iff_toNat_lt.mpr hgt)
      omega
  · rintro (hbyte | ⟨hbyte, hij⟩)
    · exact slot_lt_of_byte_lt L i j hi hbyte
    · exact slot_strict_same_byte L i j hi hij hbyte

/-- `next` is injective on the rows. -/
theorem next_injective (L : List UInt8) (r s : Nat)
    (hr : r < L.length) (hs : s < L.length)
    (h : Spec.Bwt.next L r = Spec.Bwt.next L s) : r = s := by
  calc
    r = Spec.Bwt.slot L (Spec.Bwt.next L r) := (slot_next L r hr).symm
    _ = Spec.Bwt.slot L (Spec.Bwt.next L s) := by rw [h]
    _ = s := slot_next L s hs

/-- Every last-column index is the link of some row. -/
theorem next_surjective (L : List UInt8) (i : Nat) (hi : i < L.length) :
    ∃ r, r < L.length ∧ Spec.Bwt.next L r = i :=
  ⟨Spec.Bwt.slot L i, slot_lt L i hi, next_slot L i hi⟩

/-- The links list last-column indices in stable byte order. -/
theorem next_lt_next_iff (L : List UInt8) (r s : Nat)
    (hr : r < L.length) (hs : s < L.length) :
    r < s ↔
      L.getD (Spec.Bwt.next L r) 0 < L.getD (Spec.Bwt.next L s) 0 ∨
        (L.getD (Spec.Bwt.next L r) 0 = L.getD (Spec.Bwt.next L s) 0 ∧
          Spec.Bwt.next L r < Spec.Bwt.next L s) := by
  have hir := next_lt L (by omega) r
  have his := next_lt L (by omega) s
  simpa only [slot_next L r hr, slot_next L s hs] using
    slot_lt_slot_iff L (Spec.Bwt.next L r) (Spec.Bwt.next L s) hir his

/-- `next` permutes the rows. -/
theorem map_next_perm (L : List UInt8) :
    ((List.range L.length).map (Spec.Bwt.next L)).Perm (List.range L.length) := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · simp [h0]
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).2
  · intro a
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨r, -, rfl⟩
      exact next_lt L hpos r
    · intro ha
      exact next_surjective L a ha
  · apply List.Nodup.map_on _ List.nodup_range
    intro r hr s hs h
    exact next_injective L r s (List.mem_range.1 hr) (List.mem_range.1 hs) h

end Bzip2.Proofs.Bwt.Slots

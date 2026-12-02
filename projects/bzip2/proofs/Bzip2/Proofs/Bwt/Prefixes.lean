import Mathlib.Data.List.Lex

/-!
# Cyclic prefixes of the rotations of a block

`pre w K a` is the first `K` bytes (as numbers) of the rotation of `w` that starts at `a`,
read cyclically, so `K` may exceed the size of `w`. The oracle's forward transform
(`Bzip2.Oracle.Compress.Bwt.sortRotations`) sorts the rotations by these prefixes for
`K = 2, 4, 8, ...`; this module has the facts it needs about them: a prefix of length `K + K'`
is the one of length `K` followed by the one of length `K'` further on (`pre_add`), the order of
longer prefixes refines that of shorter ones (`pre_le_of_le`, `pre_lt_of_lt`), and prefixes of
the full length decide all others (`pre_eq_of_full`, `pre_le_of_full`).

Choices: the bytes are `Nat`s so that the order is the lexicographic order of `List ℕ`, the
order the spec compares rotations by (`Spec.Bwt.key`); the index is taken modulo the size, so
that a start index needs no range check.
-/

namespace Bzip2.Proofs.Bwt.Prefixes

/-- The first `K` bytes of the rotation of `w` that starts at `a`, cyclically. -/
def pre (w : ByteArray) (K a : Nat) : List Nat :=
  (List.range K).map fun t => (w.get! ((a + t) % w.size)).toNat

theorem length_pre (w : ByteArray) (K a : Nat) : (pre w K a).length = K := by simp [pre]

theorem pre_add (w : ByteArray) (K K' a : Nat) :
    pre w (K + K') a = pre w K a ++ pre w K' (a + K) := by
  simp only [pre, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Function.comp, Nat.add_assoc]

theorem pre_mod (w : ByteArray) (K a : Nat) : pre w K (a % w.size) = pre w K a := by
  simp only [pre]
  apply List.map_congr_left
  intro t _
  rw [Nat.add_mod (a % w.size), Nat.mod_mod, ← Nat.add_mod]

theorem pre_two (w : ByteArray) (a : Nat) :
    pre w 2 a = [(w.get! (a % w.size)).toNat, (w.get! ((a + 1) % w.size)).toNat] := by
  simp [pre, List.range_succ]

theorem lt_append_of_lt {x y x' y' : List Nat} (h : x.length = y.length)
    (hlt : x < y) : x ++ x' < y ++ y' :=
  (List.append_lt_append_iff_of_length_eq h).2 (Or.inl hlt)

theorem le_of_append_le {x y x' y' : List Nat} (h : x.length = y.length)
    (hle : x ++ x' ≤ y ++ y') : x ≤ y := by
  apply not_lt.1
  intro hlt
  exact absurd hle (not_le.2 (lt_append_of_lt h.symm hlt))

theorem append_le_append {x y x' y' : List Nat} (h : x.length = y.length)
    (hlt : x < y ∨ (x = y ∧ x' ≤ y')) : x ++ x' ≤ y ++ y' := by
  rcases hlt with hlt | ⟨rfl, hle⟩
  · exact le_of_lt (lt_append_of_lt h hlt)
  · rcases hle.lt_or_eq with hlt | heq
    · exact le_of_lt ((List.append_lt_append_iff_of_length_eq rfl).2 (Or.inr ⟨rfl, hlt⟩))
    · rw [heq]

theorem pre_le_of_le (w : ByteArray) {K K' : Nat} (hK : K ≤ K') (a b : Nat)
    (h : pre w K' a ≤ pre w K' b) : pre w K a ≤ pre w K b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [pre_add, pre_add] at h
  exact le_of_append_le (by simp [length_pre]) h

theorem pre_lt_of_lt (w : ByteArray) {K K' : Nat} (hK : K ≤ K') (a b : Nat)
    (h : pre w K a < pre w K b) : pre w K' a < pre w K' b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [pre_add, pre_add]
  exact lt_append_of_lt (by simp [length_pre]) h

theorem pre_eq_of_eq (w : ByteArray) {K K' : Nat} (hK : K ≤ K') (a b : Nat)
    (h : pre w K' a = pre w K' b) : pre w K a = pre w K b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [pre_add, pre_add] at h
  exact List.append_inj_left h (by simp [length_pre])

/-- Equal prefixes of the full length make all prefixes equal: the rotations are equal. -/
theorem pre_eq_of_full (w : ByteArray) (hw : 0 < w.size) (K a b : Nat)
    (h : pre w w.size a = pre w w.size b) : pre w K a = pre w K b := by
  apply List.ext_getElem (by simp [length_pre])
  intro t h1 h2
  have h' := congrArg (fun l => l.getD (t % w.size) 0) h
  have htm : t % w.size < w.size := Nat.mod_lt _ hw
  simp only [pre, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range htm,
    Option.map_some, Option.getD_some] at h'
  simp only [pre, List.getElem_map, List.getElem_range]
  rw [Nat.add_mod a, Nat.add_mod b] at h'
  rw [Nat.add_mod a t, Nat.add_mod b t]
  simpa [Nat.mod_mod] using h'

/-- The order of full prefixes is that of all longer prefixes. -/
theorem pre_le_of_full (w : ByteArray) (hw : 0 < w.size) {K : Nat} (hK : w.size ≤ K)
    (a b : Nat) (h : pre w w.size a ≤ pre w w.size b) : pre w K a ≤ pre w K b := by
  rcases h.lt_or_eq with hlt | heq
  · exact le_of_lt (pre_lt_of_lt w hK a b hlt)
  · rw [pre_eq_of_full w hw K a b heq]

end Bzip2.Proofs.Bwt.Prefixes

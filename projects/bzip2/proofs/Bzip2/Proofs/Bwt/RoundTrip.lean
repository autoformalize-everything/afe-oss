import Bzip2.Proofs.Bwt.Slots
import Bzip2.Proofs.Bwt.Rotations

/-!
# The spec's inverse undoes the spec's transform

`inverse_correct` proves `Spec.Bwt.InverseCorrect`: for every block `b` and every `p` at which
the sorted rotations hold `b` itself, `decodeBwt (bwt b) p = b`. This is why the decoder's walk
(`decompress.c:566-572`, `BZ_GET_FAST`) reproduces the block the compressor sorted.

The proof is the usual one, with rows compared as strings so that equal rotations of a periodic
block need no care. Let `M` be the sorted rotations and `L = bwt b` their last column. Moving
every row right by one byte (`rotR`: the last byte to the front) gives the rotations again; the
moved row of `next L r` starts with `L[next L r]`, and `next` lists the last column in stable
byte order (`Slots.next_lt_next_iff`), so the moved rows, taken in the order `r ↦ next L r`,
are sorted. A sorted list of the rotations is `M` (`Rotations.eq_sortedRotations`), hence
`M[r] = rotR M[next L r]` (`sortedRotations_next`): row `next L r` is row `r` moved left by one.
From the row `p` that holds `b`, the walk visits the rows holding `b` moved left by `1, 2, ...`,
and the last byte of the row holding `b` moved left by `j + 1` is `b[j]`.
-/

namespace Bzip2.Proofs.Bwt.RoundTrip

open Bzip2 Bzip2.Spec.Bwt Bzip2.Proofs.Bwt.Slots Bzip2.Proofs.Bwt.Rotations

/-- A string moved right by one byte: its last byte first. -/
def rotR (x : List UInt8) : List UInt8 := x.rotate (x.length - 1)

theorem getLastD_eq (x : List UInt8) (hx : 0 < x.length) :
    x.getLastD 0 = x[x.length - 1] := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [List.getElem?_eq_getElem (by omega : x.length - 1 < x.length)]

theorem rotR_eq (x : List UInt8) (hx : 0 < x.length) :
    rotR x = x.getLastD 0 :: x.dropLast := by
  obtain ⟨y, a, rfl⟩ : ∃ y a, x = y ++ [a] := by
    refine ⟨x.dropLast, x.getLastD 0, ?_⟩
    have hne : x ≠ [] := List.ne_nil_of_length_pos hx
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    exact (List.dropLast_append_getLast hne).symm
  simp [rotR, List.rotate_append_length_eq]

/-- Moving `rotR x` left by one gives `x` back. -/
theorem rotate_one_rotR (x : List UInt8) (hx : 0 < x.length) : (rotR x).rotate 1 = x := by
  rw [rotR, List.rotate_rotate, show x.length - 1 + 1 = x.length by omega, List.rotate_length]

theorem map_getD_range (M : List (List UInt8)) :
    (List.range M.length).map (fun i => M.getD i []) = M := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The rotations of `b`, each moved right by one, are the rotations of `b` again. -/
theorem map_rotR_perm (b : List UInt8) :
    (((List.range b.length).map (rotation b)).map rotR).Perm
      ((List.range b.length).map (rotation b)) := by
  set R := (List.range b.length).map (rotation b) with hR
  have h : R.map rotR = R.rotate (b.length - 1) := by
    apply List.ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_rotate, hR, List.getElem_range,
      List.length_map, List.length_range, rotation, rotR, List.length_rotate,
      List.rotate_rotate]
    rw [← List.rotate_mod b (i + (b.length - 1)),
      ← List.rotate_mod b ((i + (b.length - 1)) % b.length), Nat.mod_mod]
  rw [h]
  exact List.rotate_perm _ _

/-- Row `r` of the sorted rotations is row `next r` moved right by one byte. -/
theorem sortedRotations_next (b : List UInt8) (r : Nat) (hr : r < b.length) :
    (sortedRotations b).getD r [] = rotR ((sortedRotations b).getD (next (bwt b) r) []) := by
  set M := sortedRotations b with hM
  set L := bwt b with hL
  set n := b.length with hn
  have hpos : 0 < n := by omega
  have hLn : L.length = n := length_bwt b
  have hMn : M.length = n := length_sortedRotations b
  have hrot : ∀ i, (hi : i < n) →
      rotR (M.getD i []) = L.getD i 0 :: (M.getD i []).dropLast := by
    intro i hi
    rw [rotR_eq _ (by rw [length_getD_sortedRotations b i hi]; exact hpos), bwt_getD b i hi]
  set T := (List.range n).map (fun r => rotR (M.getD (next L r) [])) with hT
  have hTM : M = T := by
    apply eq_sortedRotations
    · have h1 : T = ((List.range n).map (next L)).map (fun i => rotR (M.getD i [])) := by
        simp [hT, List.map_map, Function.comp_def]
      rw [h1]
      have h2 := (map_next_perm L).map (fun i => rotR (M.getD i []))
      rw [hLn] at h2
      refine h2.trans ?_
      have h3 : (List.range n).map (fun i => rotR (M.getD i [])) = M.map rotR := by
        conv_rhs => rw [← map_getD_range M]
        simp [hMn, List.map_map, Function.comp_def]
      rw [h3]
      exact ((sortedRotations_perm b).map rotR).trans (map_rotR_perm b)
    · rw [List.pairwise_iff_getElem]
      intro r s hr hs hrs
      have hr' : r < n := by simpa [hT] using hr
      have hs' : s < n := by simpa [hT] using hs
      simp only [hT, List.getElem_map, List.getElem_range]
      have hi := next_lt L (by omega) r
      have hj := next_lt L (by omega) s
      rw [hLn] at hi hj
      rw [hrot _ hi, hrot _ hj]
      rcases (next_lt_next_iff L r s (by omega) (by omega)).1 hrs with hlt | ⟨heq, hij⟩
      · exact le_cons_of_lt _ _ _ _ hlt
      · rw [← heq]
        apply le_cons
        apply le_dropLast _ _ (by rw [length_getD_sortedRotations b _ hi,
          length_getD_sortedRotations b _ hj])
        rw [getD_sortedRotations b _ hi, getD_sortedRotations b _ hj]
        exact List.pairwise_iff_getElem.1 (sortedRotations_pairwise b) _ _ _ _ hij
  have hTr : T.getD r [] = rotR (M.getD (next L r) []) := by
    simp [hT, List.getD_eq_getElem?_getD, hr]
  rw [← hTr, ← hTM]

/-- Row `next r` is row `r` moved left by one byte. -/
theorem getD_sortedRotations_next (b : List UInt8) (t : Nat) (ht : t < b.length) :
    (sortedRotations b).getD (next (bwt b) t) [] =
      ((sortedRotations b).getD t []).rotate 1 := by
  have hpos : 0 < b.length := by omega
  have hn := next_lt (bwt b) (by rw [length_bwt]; exact hpos) t
  rw [length_bwt] at hn
  rw [sortedRotations_next b t ht,
    rotate_one_rotR _ (by rw [length_getD_sortedRotations b _ hn]; exact hpos)]

theorem rotate_getLastD (b : List UInt8) (j : Nat) (hj : j < b.length) :
    (b.rotate (j + 1)).getLastD 0 = b[j] := by
  rw [getLastD_eq _ (by simp; omega)]
  simp only [List.getElem_rotate, List.length_rotate]
  congr 1
  rw [show b.length - 1 + (j + 1) = j + b.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

/-- The walk from the row holding `b` moved left by `j + 1` yields the bytes of `b` from `j`
on. -/
theorem walk_rows (b : List UInt8) (k j t : Nat) (ht : t < b.length)
    (hrow : (sortedRotations b).getD t [] = b.rotate (j + 1)) (hjk : j + k ≤ b.length) :
    walk (bwt b) k t = (b.drop j).take k := by
  induction k generalizing j t with
  | zero => simp [walk]
  | succ k ih =>
    have hj : j < b.length := by omega
    have hL : (bwt b).getD t 0 = b[j] := by
      rw [bwt_getD b t ht, hrow, rotate_getLastD b j hj]
    have hn := next_lt (bwt b) (by rw [length_bwt]; omega) t
    rw [length_bwt] at hn
    have hrow' : (sortedRotations b).getD (next (bwt b) t) [] = b.rotate (j + 1 + 1) := by
      rw [getD_sortedRotations_next b t ht, hrow, List.rotate_rotate]
    simp only [walk, hL]
    rw [ih (j + 1) _ hn hrow' (by omega), List.drop_eq_getElem_cons hj, List.take_succ_cons]

/-- The decoder's inverse undoes the transform for every `origPtr` that points at the
block. -/
theorem inverse_correct : InverseCorrect := by
  intro b p hp
  have hpos : 0 < b.length := by
    have := hp.1
    omega
  refine ⟨validInput_of_isOrigPtr b p hp, ?_⟩
  have hrow0 : (sortedRotations b).getD p [] = b := by
    simp [List.getD_eq_getElem?_getD, hp.2]
  have hn := next_lt (bwt b) (by rw [length_bwt]; exact hpos) p
  rw [length_bwt] at hn
  have hrow : (sortedRotations b).getD (next (bwt b) p) [] = b.rotate (0 + 1) := by
    rw [getD_sortedRotations_next b p hp.1, hrow0]
  unfold decodeBwt
  rw [length_bwt, walk_rows b b.length 0 _ hn hrow (by omega)]
  simp

/-- A last column and pointer come from at most one block. -/
theorem inverse_unique : InverseUnique := by
  intro L p b b' hb hb'
  obtain ⟨hL, hp⟩ := hb
  obtain ⟨hL', hp'⟩ := hb'
  have h₁ := (inverse_correct b p hp).2
  have h₂ := (inverse_correct b' p hp').2
  rw [hL] at h₁
  rw [hL'] at h₂
  exact h₁.symm.trans h₂

end Bzip2.Proofs.Bwt.RoundTrip

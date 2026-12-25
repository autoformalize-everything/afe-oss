import fn.BZ2_decompress.State

/-!
# The decoding tables of a group meet `TableOk`

`Parser.groupDone` makes a group's tables from its code lengths with `createDecodeTables` and the
least and greatest length (`decompress.c:339-352`). `tableOk_create`: for up to 258 lengths, all
of them in `1..20` (`decompress.c:327`), these tables meet `TableOk`, which `Inv` asks of them.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Decompress.Huffman
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (below below_le below_mono dcnt vecSeq limPre fixPre
  limPre_get fixPre_get base1_get vecSeq_bound createDecodeTables_limit createDecodeTables_base
  createDecodeTables_perm permLoop_eq permRow permStep permRows_size)

/-- `minLen` of a group (`decompress.c:340-345`). -/
def minLenOf (row : Array UInt8) : Nat := row.foldl (fun a l => min a l.toNat) 32

/-- `maxLen` of a group. -/
def maxLenOf (row : Array UInt8) : Nat := row.foldl (fun a l => max a l.toNat) 0

theorem foldl_min_spec : ∀ (l : List UInt8) (a : Nat),
    l.foldl (fun a l => min a l.toNat) a ≤ a ∧
      (∀ x ∈ l, l.foldl (fun a l => min a l.toNat) a ≤ x.toNat) ∧
      (l.foldl (fun a l => min a l.toNat) a = a ∨
        ∃ x ∈ l, x.toNat = l.foldl (fun a l => min a l.toNat) a)
  | [], a => ⟨le_refl _, by simp, Or.inl rfl⟩
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec l (min a y.toNat)
    refine ⟨le_trans h1 (min_le_left _ _), fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans h1 (min_le_right _ _)
      · exact h2 x hx
    · rcases h3 with h3 | ⟨x, hx, e⟩
      · rcases le_total a y.toNat with c | c
        · exact Or.inl (by rw [List.foldl_cons, h3]; exact min_eq_left c)
        · exact Or.inr ⟨y, List.mem_cons_self .., by
            rw [List.foldl_cons, h3]; exact (min_eq_right c).symm⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem foldl_max_spec : ∀ (l : List UInt8) (a : Nat),
    a ≤ l.foldl (fun a l => max a l.toNat) a ∧
      (∀ x ∈ l, x.toNat ≤ l.foldl (fun a l => max a l.toNat) a) ∧
      (l.foldl (fun a l => max a l.toNat) a = a ∨
        ∃ x ∈ l, x.toNat = l.foldl (fun a l => max a l.toNat) a)
  | [], a => ⟨le_refl _, by simp, Or.inl rfl⟩
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec l (max a y.toNat)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx
    · rcases h3 with h3 | ⟨x, hx, e⟩
      · rcases le_total y.toNat a with c | c
        · exact Or.inl (by rw [List.foldl_cons, h3]; exact max_eq_left c)
        · exact Or.inr ⟨y, List.mem_cons_self .., by
            rw [List.foldl_cons, h3]; exact (max_eq_right c).symm⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- What `minLen` and `maxLen` of a group are, for lengths in `1..20`. -/
structure LenRange (row : Array UInt8) : Prop where
  min_pos : 1 ≤ minLenOf row
  min_le_max : minLenOf row ≤ maxLenOf row
  max_le : maxLenOf row ≤ 20
  lo : ∀ k < row.size, minLenOf row ≤ row[k]!.toNat
  hi : ∀ k < row.size, row[k]!.toNat ≤ maxLenOf row
  attain : ∃ k < row.size, row[k]!.toNat = maxLenOf row

theorem lenRange (row : Array UInt8) (h0 : 1 ≤ row.size)
    (hl : ∀ k < row.size, 1 ≤ row[k]!.toNat ∧ row[k]!.toNat ≤ 20) : LenRange row := by
  have mem : ∀ x ∈ row.toList, ∃ k < row.size, row[k]! = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < row.size := by simpa using hk
    exact ⟨k, hk', by rw [getElem!_pos row k hk', Array.getElem_toList]⟩
  have get : ∀ k < row.size, row[k]! ∈ row.toList := by
    intro k hk
    rw [getElem!_pos row k hk, ← Array.getElem_toList (h := hk)]
    exact List.getElem_mem _
  have emin : minLenOf row = row.toList.foldl (fun a l => min a l.toNat) 32 := by
    rw [minLenOf, Array.foldl_toList]
  have emax : maxLenOf row = row.toList.foldl (fun a l => max a l.toNat) 0 := by
    rw [maxLenOf, Array.foldl_toList]
  obtain ⟨_, n2, n3⟩ := foldl_min_spec row.toList 32
  obtain ⟨_, x2, x3⟩ := foldl_max_spec row.toList 0
  have lo : ∀ k < row.size, minLenOf row ≤ row[k]!.toNat := fun k hk =>
    emin ▸ n2 _ (get k hk)
  have hi : ∀ k < row.size, row[k]!.toNat ≤ maxLenOf row := fun k hk =>
    emax ▸ x2 _ (get k hk)
  have r0 := hl 0 (by omega)
  have l0 := lo 0 (by omega)
  have u0 := hi 0 (by omega)
  have att : ∃ k < row.size, row[k]!.toNat = maxLenOf row := by
    rcases x3 with c | ⟨x, hx, e⟩
    · rw [← emax] at c
      omega
    · obtain ⟨k, hk, rfl⟩ := mem x hx
      exact ⟨k, hk, emax ▸ e⟩
  refine ⟨?_, by omega, ?_, lo, hi, att⟩
  · rcases n3 with c | ⟨x, hx, e⟩
    · rw [emin, c]; omega
    · obtain ⟨k, hk, rfl⟩ := mem x hx
      rw [emin, ← e]
      exact (hl k hk).1
  · obtain ⟨k, hk, e⟩ := att
    rw [← e]
    exact (hl k hk).2

/-- `perm` holds symbols. -/
theorem perm_entries (row : Array UInt8) (mn mx : Nat) (h0 : 1 ≤ row.size) :
    (createDecodeTables row mn mx).perm.size = 258 ∧
      ∀ k < 258, (createDecodeTables row mn mx).perm[k]! < row.size := by
  have step : ∀ (i j : Nat) (b : Array Nat × Nat), j < row.size →
      (∀ x ∈ b.1.toList, x < row.size) → ∀ x ∈ (permStep row i b j).1.toList, x < row.size := by
    intro i j b hj hb x hx
    unfold permStep at hx
    split at hx
    · simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hx
      rcases List.mem_or_eq_of_mem_set hx with c | rfl
      · exact hb x c
      · exact hj
    · exact hb x hx
  have inner : ∀ (i : Nat) (js : List Nat) (b : Array Nat × Nat), (∀ j ∈ js, j < row.size) →
      (∀ x ∈ b.1.toList, x < row.size) →
      ∀ x ∈ (js.foldl (permStep row i) b).1.toList, x < row.size := by
    intro i js
    induction js with
    | nil => exact fun _ _ h => h
    | cons j t ih =>
      intro b hj hb
      exact ih _ (fun a c => hj a (List.mem_cons_of_mem _ c))
        (step i j b (hj j (List.mem_cons_self ..)) hb)
  have outer : ∀ (is : List Nat) (b : Array Nat × Nat), (∀ x ∈ b.1.toList, x < row.size) →
      ∀ x ∈ (is.foldl (permRow row) b).1.toList, x < row.size := by
    intro is
    induction is with
    | nil => exact fun _ h => h
    | cons i t ih =>
      intro b hb
      refine ih _ (inner i _ b (fun j c => ?_) hb)
      simp only [List.mem_range'_1] at c
      omega
  rw [createDecodeTables_perm, permLoop_eq]
  have hsz : ((List.range' mn (mx + 1 - mn)).foldl (permRow row)
      (Array.replicate maxAlphaSize 0, 0)).1.size = 258 := by
    rw [permRows_size]; simp [maxAlphaSize]
  refine ⟨hsz, fun k hk => ?_⟩
  rw [getElem!_pos _ k (by rw [hsz]; exact hk),
    ← Array.getElem_toList (h := by rw [Array.length_toList, hsz]; exact hk)]
  refine outer _ _ (fun x hx => ?_) _ (List.getElem_mem _)
  simp only [Array.toList_replicate, List.mem_replicate] at hx
  omega

theorem tableOk_create (row : Array UInt8) (h0 : 1 ≤ row.size) (h258 : row.size ≤ 258)
    (hl : ∀ k < row.size, 1 ≤ row[k]!.toNat ∧ row[k]!.toNat ≤ 20) :
    TableOk (createDecodeTables row (minLenOf row) (maxLenOf row)) row.size := by
  have R := lenRange row h0 hl
  obtain ⟨mn, hmn⟩ : ∃ z, z = minLenOf row := ⟨_, rfl⟩
  obtain ⟨mx, hmx⟩ : ∃ z, z = maxLenOf row := ⟨_, rfl⟩
  rw [← hmn, ← hmx]
  have r1 := R.min_pos
  have r2 := R.min_le_max
  have r3 := R.max_le
  have rlo := R.lo
  have rhi := R.hi
  have ratt := R.attain
  rw [← hmn] at r1 r2 rlo
  rw [← hmx] at r2 r3 rhi ratt
  have h21 : ∀ j < row.size, row[j]!.toNat ≤ 21 := fun j hj => le_trans (hl j hj).2 (by omega)
  obtain ⟨lsz, _, lget⟩ := limPre_get row h21 mn (mx + 1 - mn) (by omega)
  obtain ⟨bsz, bget⟩ := fixPre_get row mn mx (mx + 1 - (mn + 1)) (by omega)
  obtain ⟨psz, pget⟩ := perm_entries row mn mx h0
  -- the symbols shorter than `n`, and those of length `n`
  have d0 : ∀ a, 0 ≤ dcnt row a ∧ dcnt row a ≤ 258 := by
    intro a
    have h1 := below_mono row (show a ≤ a + 1 by omega)
    have h2 := below_le row (a + 1)
    unfold dcnt
    omega
  have bmin : below row mn = 0 := by
    unfold below
    refine List.countP_eq_zero.mpr fun x hx => ?_
    simp only [Bzip2.Proofs.Huffman.DecodeTables.lensOf, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj' : j < row.size := by simpa using hj
    have := rlo j hj'
    rw [getElem!_pos row j hj'] at this
    simp only [Array.getElem_toList, decide_eq_true_eq]
    omega
  have dmax : 1 ≤ dcnt row mx := by
    obtain ⟨k, hk, e⟩ := ratt
    have : below row mx < below row (mx + 1) := by
      unfold below Bzip2.Proofs.Huffman.DecodeTables.lensOf
      rw [List.countP_map, List.countP_map]
      have hsplit : ∀ l : List UInt8, row[k]! ∈ l →
          l.countP ((fun x => decide (x < mx)) ∘ UInt8.toNat) <
            l.countP ((fun x => decide (x < mx + 1)) ∘ UInt8.toNat) := by
        intro l
        induction l with
        | nil => exact fun h => by cases h
        | cons y t ih =>
          intro hmem
          have mono : t.countP ((fun x => decide (x < mx)) ∘ UInt8.toNat) ≤
              t.countP ((fun x => decide (x < mx + 1)) ∘ UInt8.toNat) :=
            List.countP_mono_left fun a _ h => by
              simp only [Function.comp, decide_eq_true_eq] at h ⊢; omega
          simp only [List.countP_cons, Function.comp, decide_eq_true_eq]
          rcases List.mem_cons.mp hmem with c | c
          · rw [← c, e]
            simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
            omega
          · have := ih c
            split <;> split <;> omega
      refine hsplit _ ?_
      rw [getElem!_pos row k hk, ← Array.getElem_toList (h := hk)]
      exact List.getElem_mem _
    unfold dcnt
    omega
  have vb : ∀ j, mn + j ≤ mx → 0 ≤ vecSeq row mn j ∧ vecSeq row mn j ≤ 258 * 2 ^ 19 := by
    intro j hj
    obtain ⟨v0, v1⟩ := vecSeq_bound row mn mx j (by omega)
    have hm := below_mono row (show mn + j ≤ mx + 1 by omega)
    have hp : (2 : Int) ^ j ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hA : (row.size : Int) ≤ 258 := by exact_mod_cast h258
    have : (row.size : Int) * 2 ^ j ≤ 258 * 2 ^ 19 := mul_le_mul hA hp (by positivity) (by norm_num)
    omega
  have lim : ∀ z, (createDecodeTables row mn mx).limit[z]! =
      if mn ≤ z ∧ z ≤ mx then vecSeq row mn (z - mn) + dcnt row z - 1 else 0 := by
    intro z
    rw [createDecodeTables_limit, lget z]
    by_cases c : mn ≤ z ∧ z ≤ mx
    · rw [ite_eq_left (by omega), ite_eq_left c]
    · rw [ite_eq_right (by omega), ite_eq_right c]
  have lb : ∀ z : Nat, (-1 : Int) ≤ (createDecodeTables row mn mx).limit[z]! ∧
      (createDecodeTables row mn mx).limit[z]! ≤ 258 * 2 ^ 19 + 258 := by
    intro z
    rw [lim z]
    split
    · rename_i c
      have := vb (z - mn) (by omega)
      have := d0 z
      omega
    · omega
  have base : ∀ z < 23, (createDecodeTables row mn mx).base[z]! =
      if mn + 1 ≤ z ∧ z ≤ mx then
        ((createDecodeTables row mn mx).limit[z - 1]! + 1) * 2 - below row z
      else (below row z : Int) := by
    intro z hz
    rw [createDecodeTables_base, bget z, createDecodeTables_limit, base1_get row h21 z (by omega)]
    by_cases c : mn + 1 ≤ z ∧ z ≤ mx
    · rw [ite_eq_left (by omega), ite_eq_left c]
    · rw [ite_eq_right (by omega), ite_eq_right c]
  refine
    { minLen_pos := ?_, minLen_le := ?_, limit_size := ?_, base_size := ?_, perm_size := psz,
      limit_bound := fun z _ => ?_, base_bound := fun z hz => ?_,
      perm_lt := fun k hk => pget k (by omega), index := fun z v h1 h2 h3 h4 h5 => ?_ }
  · show 1 ≤ mn
    exact r1
  · show mn ≤ 20
    omega
  · rw [createDecodeTables_limit]; exact lsz
  · rw [createDecodeTables_base]; exact bsz
  · have := lb z
    constructor <;> omega
  · rw [base z hz]
    have := below_le row z
    split
    · have := lb (z - 1)
      constructor <;> omega
    · constructor <;> omega
  · change mn ≤ z at h1
    change z = mn → 0 ≤ v at h3
    change mn < z → _ at h4
    rw [base z (by omega)]
    rw [lim z] at h5
    have bz := below_le row (z + 1)
    have dz : dcnt row z = (below row (z + 1) : Int) - below row z := rfl
    by_cases e : z = mn
    · subst e
      rw [ite_eq_right (by omega), bmin]
      rw [ite_eq_left (by omega), Nat.sub_self] at h5
      have := h3 rfl
      simp only [vecSeq] at h5
      omega
    have h4' := h4 (by omega)
    by_cases c : z ≤ mx
    · rw [ite_eq_left (by omega)]
      rw [ite_eq_left (by omega)] at h5
      have hv : vecSeq row mn (z - mn) = ((createDecodeTables row mn mx).limit[z - 1]! + 1) * 2 := by
        rw [lim (z - 1), ite_eq_left (by omega), show z - mn = (z - 1 - mn) + 1 by omega, vecSeq,
          show mn + (z - 1 - mn) = z - 1 by omega]
        ring
      omega
    · rw [ite_eq_right (by omega)] at h5
      have : 0 ≤ (createDecodeTables row mn mx).limit[z - 1]! := by
        rw [lim (z - 1)]
        split
        · rename_i c'
          have := vb (z - 1 - mn) (by omega)
          have e1 : z - 1 = mx := by omega
          rw [e1] at this ⊢
          omega
        · omega
      omega

end Bzip2.Bridge.Fn.BZ2_decompress

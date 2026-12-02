import Bzip2.Oracle.Compress.Bwt
import Bzip2.Proofs.Bwt.CountingSort
import Bzip2.Proofs.Bwt.Loops
import Bzip2.Proofs.Bwt.Prefixes

/-!
# The oracle sorts the rotations

`Bzip2.Oracle.Compress.Bwt.sortRotations w` sorts the rotations of `w` by prefix doubling. This
module proves what it returns (`sortRotations_spec`, stated as `SortSpec`): an order `p` of the
start indices in which the rotations ascend, and in `c[0]` a row whose rotation equals
rotation 0.

The proof follows the passes. `keyCounts` and the prefix sums are a counting sort by the first
two bytes, and `placeByKey` places by it (`placeByKey_eq`: a `CountingSort.place`);
`keyClasses` gives the classes (`keyClasses_eq`: a `CountingSort.classify`). That is the
invariant `Inv` at `k = 2`: the start indices are sorted by their first `k` bytes and each has
the rank of its prefix as class. A doubling round keeps it with `2 * k` (`inv_double`):
`distribute` is a stable counting sort by the class of the start index `k` back
(`distribute_eq`), whose bucket for a class starts at the class itself, and `doubleClasses`
classifies by the pair of classes (`doubleClasses_eq`). The loop stops with `k ≥ n`, or with
`n` classes, when all prefixes differ (`inv_final`). The C code sorts by other means
(`blocksort.c`), so the comparison is with the spec only, in `Bwt.Forward`.

Choices: the order is that of `Prefixes.pre`, the cyclic prefixes as lists of numbers, and the
statements hold for a nonempty `w`, which is what `sortRotations` requires.
-/

namespace Bzip2.Proofs.Bwt.Sort

open Bzip2.Oracle.Compress.Bwt Bzip2.Proofs.Bwt.CountingSort Bzip2.Proofs.Bwt.Prefixes
open Bzip2.Proofs.Bwt.Loops

/-! ### The passes as counting sorts -/

theorem placeByKey_eq (keys : Array Nat) (n i : Nat) (cnt p : Array Nat) :
    placeByKey keys n i cnt p = place (fun j => keys[j]!) (fun j => j) n i cnt p := by
  induction i, cnt, p using place.induct (fun j => keys[j]!) (fun j => j) n with
  | case1 i next out hi ih =>
    rw [placeByKey, place, ite_eq_left hi, ite_eq_left hi]
    exact ih
  | case2 i next out hi =>
    rw [placeByKey, place, ite_eq_right hi, ite_eq_right hi]

/-- The start index that `distribute` takes from row `i`: `p[i]` moved back by `k`,
cyclically. -/
def back (p : Array Nat) (n k i : Nat) : Nat :=
  if p[i]! ≥ k then p[i]! - k else p[i]! + n - k

theorem distribute_eq (p c : Array Nat) (n k i : Nat) (next p2 : Array Nat) :
    distribute p c n k i next p2 =
      place (fun j => c[back p n k j]!) (back p n k) n i next p2 := by
  induction i, next, p2 using place.induct (fun j => c[back p n k j]!) (back p n k) n with
  | case1 i next out hi ih =>
    rw [distribute, place, ite_eq_left hi, ite_eq_left hi]
    exact ih
  | case2 i next out hi =>
    rw [distribute, place, ite_eq_right hi, ite_eq_right hi]

theorem keyClasses_eq (keys p : Array Nat) (n i st prev cls : Nat) (c : Array Nat) :
    keyClasses keys p n i st prev cls c =
      classify (fun r => keys[p[r]!]!) (fun r => p[r]!) n i st prev cls c := by
  induction i, st, prev, cls, c using
      classify.induct (fun r => keys[p[r]!]!) (fun r => p[r]!) n with
  | case1 i st prev cls c hi hne ih =>
    rw [keyClasses, classify, ite_eq_left hi, ite_eq_left hi, ite_eq_left hne,
      ite_eq_left (bne_iff_ne.2 hne)]
    exact ih
  | case2 i st prev cls c hi hne ih =>
    have hb : ¬ (keys[p[i]!]! != prev) = true := by simpa using hne
    rw [keyClasses, classify, ite_eq_left hi, ite_eq_left hi, ite_eq_right hne,
      ite_eq_right hb]
    exact ih
  | case3 i st prev cls c hi =>
    rw [keyClasses, classify, ite_eq_right hi, ite_eq_right hi]

/-- The start index `k` on from `a`, cyclically, as `doubleClasses` computes it. -/
def ahead (n k a : Nat) : Nat := if a + k ≥ n then a + k - n else a + k

theorem doubleClasses_eq (p c : Array Nat) (n k : Nat) :
    ∀ i st pc pc2 cls (c2 : Array Nat), doubleClasses p c n k i st pc pc2 cls c2 =
      classify (fun r => (c[p[r]!]!, c[ahead n k p[r]!]!)) (fun r => p[r]!) n i st (pc, pc2)
        cls c2 := by
  suffices h : ∀ m i, n - i = m → ∀ st pc pc2 cls (c2 : Array Nat),
      doubleClasses p c n k i st pc pc2 cls c2 =
        classify (fun r => (c[p[r]!]!, c[ahead n k p[r]!]!)) (fun r => p[r]!) n i st (pc, pc2)
          cls c2 from fun i => h _ i rfl
  intro m
  induction m with
  | zero =>
    intro i hi st pc pc2 cls c2
    have hni : ¬ i < n := by omega
    rw [doubleClasses, classify, ite_eq_right hni, ite_eq_right hni]
  | succ m ih =>
    intro i hi st pc pc2 cls c2
    have hni : i < n := by omega
    rw [doubleClasses, classify, ite_eq_left hni, ite_eq_left hni]
    dsimp only
    have key : ((c[p[i]!]! != pc || c[ahead n k p[i]!]! != pc2) = true) ↔
        (c[p[i]!]!, c[ahead n k p[i]!]!) ≠ (pc, pc2) := by
      simp only [ne_eq, Prod.mk.injEq, not_and_or, Bool.or_eq_true, bne_iff_ne]
    by_cases hne : (c[p[i]!]!, c[ahead n k p[i]!]!) ≠ (pc, pc2)
    · have hb : (c[p[i]!]! != pc ||
          c[if p[i]! + k ≥ n then p[i]! + k - n else p[i]! + k]! != pc2) = true := key.2 hne
      rw [ite_eq_left hb, ite_eq_left hne]
      exact ih (i + 1) (by omega) _ _ _ _ _
    · have hb : ¬ (c[p[i]!]! != pc ||
          c[if p[i]! + k ≥ n then p[i]! + k - n else p[i]! + k]! != pc2) = true :=
        fun h => hne (key.1 h)
      rw [ite_eq_right hb, ite_eq_right hne]
      exact ih (i + 1) (by omega) _ _ _ _ _

/-! ### The first two bytes -/

/-- The key `keyCounts` gives the rotation at `j`: its first two bytes as a number. -/
def key2 (w : ByteArray) (j : Nat) : Nat :=
  (w.get! j).toNat * 256 + (w.get! ((j + 1) % w.size)).toNat

theorem key2_lt (w : ByteArray) (j : Nat) : key2 w j < 65536 := by
  have h1 := (w.get! j).toNat_lt
  have h2 := (w.get! ((j + 1) % w.size)).toNat_lt
  unfold key2
  omega

theorem pre_two_of_lt (w : ByteArray) (a : Nat) (ha : a < w.size) :
    pre w 2 a = [(w.get! a).toNat, (w.get! ((a + 1) % w.size)).toNat] := by
  rw [pre_two, Nat.mod_eq_of_lt ha]

theorem key2_lt_key2_iff (w : ByteArray) (a b : Nat) (ha : a < w.size) (hb : b < w.size) :
    key2 w a < key2 w b ↔ pre w 2 a < pre w 2 b := by
  rw [pre_two_of_lt w a ha, pre_two_of_lt w b hb]
  have h1 := (w.get! a).toNat_lt
  have h2 := (w.get! ((a + 1) % w.size)).toNat_lt
  have h3 := (w.get! b).toNat_lt
  have h4 := (w.get! ((b + 1) % w.size)).toNat_lt
  have hnil : ¬ ([] : List Nat) < [] := List.lt_irrefl []
  rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff]
  simp only [hnil, and_false, or_false, key2]
  omega

theorem key2_eq_key2_iff (w : ByteArray) (a b : Nat) (ha : a < w.size) (hb : b < w.size) :
    key2 w a = key2 w b ↔ pre w 2 a = pre w 2 b := by
  rw [pre_two_of_lt w a ha, pre_two_of_lt w b hb]
  have h1 := (w.get! a).toNat_lt
  have h2 := (w.get! ((a + 1) % w.size)).toNat_lt
  have h3 := (w.get! b).toNat_lt
  have h4 := (w.get! ((b + 1) % w.size)).toNat_lt
  simp only [key2, List.cons.injEq, and_true]
  omega

/-- `keyCounts` from `i` on: the keys of all rotations, and how often each occurs. -/
theorem keyCounts_spec (w : ByteArray) :
    ∀ m i cur (keys cnt : Array Nat), w.size - i = m → i ≤ w.size →
    (i < w.size → cur = (w.get! i).toNat) → keys.size = i →
    (∀ j, j < i → keys[j]! = key2 w j) → cnt.size = 65536 →
    (∀ v, v < 65536 → cnt[v]! = (List.range i).countP (fun j => key2 w j = v)) →
    (∀ j, j < w.size → (keyCounts w w.size i cur keys cnt).1[j]! = key2 w j) ∧
      (keyCounts w w.size i cur keys cnt).2.size = 65536 ∧
      ∀ v, v < 65536 → (keyCounts w w.size i cur keys cnt).2[v]! =
        (List.range w.size).countP (fun j => key2 w j = v) := by
  intro m
  induction m with
  | zero =>
    intro i cur keys cnt hm hi _ _ hk hcs hc
    have hin : i = w.size := by omega
    have hni : ¬ i < w.size := by omega
    rw [keyCounts, ite_eq_right hni]
    subst hin
    exact ⟨hk, hcs, hc⟩
  | succ m ih =>
    intro i cur keys cnt hm hi hcur hks hk hcs hc
    have hni : i < w.size := by omega
    rw [keyCounts, ite_eq_left hni]
    dsimp only
    have hnxt : (if i + 1 == w.size then 0 else i + 1) = (i + 1) % w.size := by
      by_cases h : i + 1 = w.size
      · simp [h]
      · have : i + 1 < w.size := by omega
        simp [h, Nat.mod_eq_of_lt this]
    have hkv : cur * 256 + (w.get! (if i + 1 == w.size then 0 else i + 1)).toNat = key2 w i := by
      rw [hnxt, hcur hni, key2]
    rw [hkv]
    apply ih (i + 1) _ _ _ (by omega) (by omega)
    · intro h
      rw [hnxt, Nat.mod_eq_of_lt h]
    · simp [hks]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · rw [getElem!_pos (keys.push (key2 w i)) j (by simp [hks]; omega),
          Array.getElem_push_lt (by omega), ← getElem!_pos keys j (by omega)]
        exact hk j hj'
      · rw [hj', getElem!_pos (keys.push (key2 w i)) i (by simp [hks])]
        simp only [← hks, Array.getElem_push_eq]
    · simp [hcs]
    · intro v hv
      rw [countP_range_succ]
      by_cases hvk : key2 w i = v
      · subst hvk
        rw [Array.getElem!_set!_self _ _ _ (by rw [hcs]; exact key2_lt w i), hc _ hv]
        simp
      · rw [Array.getElem!_set!_ne _ _ _ _ hvk, hc v hv]
        simp [hvk]

/-! ### The prefix sums -/

/-- The prefix sums of the counts of the keys `κ` of `0 .. n - 1`: the number of keys below
each value. -/
def sumsArr (κ : Nat → Nat) (n : Nat) : Array Nat :=
  Array.ofFn (n := 65536) fun v => (List.range n).countP (fun j => κ j < v.val)

theorem sumsArr_get (κ : Nat → Nat) (n v : Nat) (hv : v < 65536) :
    (sumsArr κ n)[v]! = (List.range n).countP (fun j => κ j < v) := by
  rw [getElem!_pos (sumsArr κ n) v (by rw [sumsArr, Array.size_ofFn]; exact hv)]
  simp only [sumsArr, Array.getElem_ofFn]

/-- The state of the prefix-sum loop after the values below `t`. -/
def SumsInv (κ : Nat → Nat) (n t : Nat) (s : Array Nat × Nat) : Prop :=
  s.1.size = 65536 ∧ s.2 = (List.range n).countP (fun j => κ j < t) ∧
    ∀ v, v < t → s.1[v]! = (List.range n).countP (fun j => κ j < v)

/-- The prefix-sum loop of `sortRotations` on the counts of keys below 65536. -/
theorem forIn_sums (κ : Nat → Nat) (n : Nat) (hκ : ∀ j, j < n → κ j < 65536) (cnt : Array Nat)
    (hcs : cnt.size = 65536)
    (hc : ∀ v, v < 65536 → cnt[v]! = (List.range n).countP (fun j => κ j = v))
    (f : Nat → Array Nat × Nat → Id (ForInStep (Array Nat × Nat)))
    (hf : ∀ b s, f b s = .yield (s.1.set! b s.2, s.2 + cnt[b]!)) :
    forIn (List.range' 0 65536) (cnt, 0) f = (sumsArr κ n, n) := by
  have h := forIn_range'_inv f (SumsInv κ n) 0 65536 (by
    rintro i ⟨sums, sum⟩ - hi ⟨hsize, hsum, hv⟩
    simp only at hsize hsum hv
    refine ⟨_, hf i (sums, sum), ?_, ?_, ?_⟩
    · simp [hsize]
    · simp only
      rw [hsum, hc i (by omega), countP_lt_add_countP_eq]
      apply List.countP_congr
      intro j _
      simp only [decide_eq_true_eq]
      omega
    · intro v hv'
      simp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv'' | rfl
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        exact hv v hv''
      · rw [Array.getElem!_set!_self _ _ _ (by rw [hsize]; omega), hsum]) (cnt, 0)
    ⟨hcs, by simp, fun v hv => absurd hv (by omega)⟩
  revert h
  generalize (forIn (List.range' 0 65536) (cnt, 0) f : Id _) = X
  rintro ⟨hsize, hsum, hv⟩
  obtain ⟨sums, sum⟩ := X
  simp only at hsize hsum hv
  have hn : (List.range n).countP (fun j => decide (κ j < 0 + 65536)) = n := by
    rw [List.countP_eq_length.2 (fun j hj => by
      simpa using hκ j (List.mem_range.1 hj))]
    simp
  refine Prod.ext ?_ (by simp only; rw [hsum, hn])
  apply Array.ext
  · simp [sumsArr, hsize]
  · intro v h1 h2
    have := hv v (by simp only at h1; omega)
    rw [getElem!_pos sums v h1] at this
    rw [this]
    simp only [sumsArr, Array.getElem_ofFn]

/-! ### The invariant of the doubling loop -/

/-- The state of the doubling loop once the rotations of `w` are sorted by their first `k`
bytes: `p` lists the start indices in that order, `c` gives each start index the rank of its
prefix among all, and `cls` counts the distinct prefixes. -/
def Inv (w : ByteArray) (k : Nat) (p c : Array Nat) (cls : Nat) : Prop :=
  IsPerm w.size (fun r => p[r]!) ∧ Sorted (fun r => pre w k p[r]!) w.size ∧
    cls = (List.range w.size).countP (fun r => decide (IsStart (fun r => pre w k p[r]!) r)) ∧
    ∀ a, a < w.size → c[a]! = rank (pre w k) w.size a

/-- What `sortRotations w` returns: `p` lists the start indices in the order of their
rotations, and `c[0]` is a row holding a rotation equal to rotation 0. -/
def SortSpec (w : ByteArray) (p c : Array Nat) : Prop :=
  IsPerm w.size (fun r => p[r]!) ∧ Sorted (fun r => pre w w.size p[r]!) w.size ∧
    c[0]! < w.size ∧ pre w w.size p[c[0]!]! = pre w w.size 0

/-- The classes of rows sorted by a key whose order is that of the prefixes, given by their
first rows, are the ranks of the prefixes. -/
theorem classes_eq_rank {α : Type} [DecidableEq α] (w : ByteArray) (k : Nat) (p : Array Nat)
    (key : Nat → α) (hperm : IsPerm w.size (fun r => p[r]!))
    (hs : Sorted (fun r => pre w k p[r]!) w.size)
    (he : ∀ r s, r < w.size → s < w.size → (key r = key s ↔ pre w k p[r]! = pre w k p[s]!))
    (c : Array Nat) (hc : ∀ r, r < w.size → c[p[r]!]! = first key r) :
    ∀ a, a < w.size → c[a]! = rank (pre w k) w.size a := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := hperm.surj a ha
  rw [hc r hr]
  rw [first_congr key (fun s => pre w k p[s]!) r (fun s hs' => he s r (by omega) hr)]
  exact first_eq_rank (pre w k) (fun s => p[s]!) w.size r hperm hs hr

/-- The first pass: `placeByKey` after the prefix sums sorts by the first two bytes, and
`keyClasses` gives their ranks. -/
theorem inv_init (w : ByteArray) (hw : 0 < w.size) (keys : Array Nat)
    (hk : ∀ j, j < w.size → keys[j]! = key2 w j) (p : Array Nat)
    (hp : p = placeByKey keys w.size 0 (sumsArr (key2 w) w.size) (Array.replicate w.size 0))
    (r : Array Nat × Nat)
    (hr : r = keyClasses keys p w.size 1 0 keys[p[0]!]! 1 (Array.replicate w.size 0)) :
    Inv w 2 p r.1 r.2 := by
  set n := w.size with hn
  set κ : Nat → Nat := fun j => keys[j]! with hκ
  have hlt : ∀ a b, a < n → b < n → (κ a < κ b ↔ pre w 2 a < pre w 2 b) := by
    intro a b ha hb
    simp only [hκ, hk a ha, hk b hb]
    exact key2_lt_key2_iff w a b ha hb
  have heq : ∀ a b, a < n → b < n → (κ a = κ b ↔ pre w 2 a = pre w 2 b) := by
    intro a b ha hb
    simp only [hκ, hk a ha, hk b hb]
    exact key2_eq_key2_iff w a b ha hb
  rw [placeByKey_eq] at hp
  have hcur : Cursor κ n 0 (sumsArr (key2 w) n) := by
    intro j hj
    rw [show κ j = key2 w j from hk j hj, sumsArr_get _ _ _ (key2_lt w j)]
    simp only [List.range_zero, List.countP_nil, Nat.add_zero]
    apply List.countP_congr
    intro x hx
    rw [show κ x = key2 w x from hk x (List.mem_range.1 hx)]
  obtain ⟨hplace, -⟩ := place_spec κ (fun j => j) n 0 (sumsArr (key2 w) n)
    (Array.replicate n 0) (by simp) (fun j hj => by
      rw [show κ j = key2 w j from hk j hj]
      simpa [sumsArr] using key2_lt w j) hcur
  rw [← hp] at hplace
  have hpos : ∀ j, j < n → p[pos κ n j]! = j := fun j hj => hplace j (Nat.zero_le j) hj
  have hperm : IsPerm n (fun r => p[r]!) := by
    constructor
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := pos_surjective κ n r hr
      dsimp only
      rw [hpos j hj]
      exact hj
    · intro r s hr hs hrs
      obtain ⟨j, hj, rfl⟩ := pos_surjective κ n r hr
      obtain ⟨j', hj', rfl⟩ := pos_surjective κ n s hs
      simp only [hpos j hj, hpos j' hj'] at hrs
      rw [hrs]
  have hsorted : Sorted (fun r => pre w 2 p[r]!) n := by
    intro r s hrs hs
    obtain ⟨j, hj, rfl⟩ := pos_surjective κ n r (by omega)
    obtain ⟨j', hj', rfl⟩ := pos_surjective κ n s hs
    simp only [hpos j hj, hpos j' hj']
    rcases Nat.eq_or_lt_of_le hrs with h | h
    · rw [pos_injective κ n j j' hj hj' h]
    · rcases (pos_lt_pos_iff κ n j j' hj hj').1 h with h' | ⟨h', -⟩
      · exact le_of_lt ((hlt j j' hj hj').1 h')
      · exact le_of_eq ((heq j j' hj hj').1 h')
  have hkeq : ∀ r s, r < n → s < n →
      (keys[p[r]!]! = keys[p[s]!]! ↔ pre w 2 p[r]! = pre w 2 p[s]!) :=
    fun r s hr hs => heq _ _ (hperm.1 r hr) (hperm.1 s hs)
  rw [keyClasses_eq] at hr
  obtain ⟨hcls, hc⟩ := classify_spec (fun r => keys[p[r]!]!) (fun r => p[r]!) n hperm
    ((hsorted.contiguous).congr (fun r s hr hs => (hkeq r s hr hs).symm)) 1 0 keys[p[0]!]! 1
    (Array.replicate n 0) (Nat.le_refl 1) hw (by simp) rfl
    (by have := first_le (fun r => keys[p[r]!]!) (1 - 1); omega) (by simp [IsStart])
    (by
      intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      have := first_le (fun r => keys[p[r]!]!) 0
      rw [getElem!_pos (Array.replicate n 0) _
        (by simp only [Array.size_replicate]; exact hperm.1 0 hw)]
      simp only [Array.getElem_replicate]
      omega)
  rw [← hr] at hcls hc
  refine ⟨hperm, hsorted, ?_, classes_eq_rank w 2 p _ hperm hsorted hkeq r.1 hc⟩
  rw [hcls]
  exact countP_isStart_congr hkeq

/-- A doubling round keeps the invariant with twice the prefix length. -/
theorem inv_double (w : ByteArray) (k : Nat) (p c : Array Nat) (cls : Nat) (hkn : k ≤ w.size)
    (hw : 0 < w.size) (h : Inv w k p c cls) (p2 : Array Nat)
    (hp2 : p2 = distribute p c w.size k 0 (Array.range w.size) (Array.replicate w.size 0))
    (r : Array Nat × Nat)
    (hr : r = doubleClasses p2 c w.size k 1 0 c[p2[0]!]!
      c[if p2[0]! + k ≥ w.size then p2[0]! + k - w.size else p2[0]! + k]! 1
      (Array.replicate w.size 0)) :
    Inv w (k * 2) p2 r.1 r.2 := by
  obtain ⟨hperm, hsorted, -, hc⟩ := h
  rw [distribute_eq] at hp2
  rw [doubleClasses_eq] at hr
  subst hr
  set n := w.size with hn
  have hB : ∀ j, j < n → back p n k j < n ∧ (back p n k j + k) % n = p[j]! := by
    intro j hj
    have hpj := hperm.1 j hj
    simp only at hpj
    unfold back
    split_ifs with hge
    · refine ⟨by omega, ?_⟩
      rw [show p[j]! - k + k = p[j]! by omega, Nat.mod_eq_of_lt hpj]
    · refine ⟨by omega, ?_⟩
      rw [show p[j]! + n - k + k = p[j]! + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hpj]
  have hBperm : IsPerm n (back p n k) := by
    refine ⟨fun j hj => (hB j hj).1, fun j j' hj hj' hjj => ?_⟩
    apply hperm.2 j j' hj hj'
    simp only
    rw [← (hB j hj).2, ← (hB j' hj').2, hjj]
  set κ : Nat → Nat := fun j => c[back p n k j]! with hκ
  have hκ_eq : ∀ j, j < n → κ j = rank (pre w k) n (back p n k j) :=
    fun j hj => hc _ (hB j hj).1
  have hκ_lt : ∀ j, j < n → κ j < n := fun j hj => by
    rw [hκ_eq j hj]
    exact rank_lt _ _ _ (hB j hj).1
  have hcur : Cursor κ n 0 (Array.range n) := by
    intro j hj
    rw [getElem!_pos (Array.range n) _ (by simp only [Array.size_range]; exact hκ_lt j hj),
      Array.getElem_range]
    simp only [List.range_zero, List.countP_nil, Nat.add_zero]
    rw [hκ_eq j hj]
    refine (hBperm.rank_eq (pre w k) (back p n k j)).symm.trans ?_
    apply List.countP_congr
    intro x hx
    have hx' := List.mem_range.1 hx
    rw [hκ_eq x hx']
    simp only [decide_eq_true_eq]
    exact (rank_lt_rank_iff (pre w k) n _ _ (hB x hx').1).symm
  obtain ⟨hplace, -⟩ := place_spec κ (back p n k) n 0 (Array.range n) (Array.replicate n 0)
    (by simp) (fun j hj => by simp only [Array.size_range]; exact hκ_lt j hj) hcur
  rw [← hp2] at hplace
  have hpos : ∀ j, j < n → p2[pos κ n j]! = back p n k j :=
    fun j hj => hplace j (Nat.zero_le j) hj
  have hperm2 : IsPerm n (fun r => p2[r]!) := by
    constructor
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := pos_surjective κ n r hr
      dsimp only
      rw [hpos j hj]
      exact (hB j hj).1
    · intro r s hr hs hrs
      obtain ⟨j, hj, rfl⟩ := pos_surjective κ n r hr
      obtain ⟨j', hj', rfl⟩ := pos_surjective κ n s hs
      simp only [hpos j hj, hpos j' hj'] at hrs
      rw [hBperm.2 j j' hj hj' hrs]
  have hpre2 : ∀ j, j < n →
      pre w (k * 2) (back p n k j) = pre w k (back p n k j) ++ pre w k p[j]! := by
    intro j hj
    rw [show k * 2 = k + k by omega, pre_add, ← pre_mod w k (back p n k j + k), (hB j hj).2]
  have hsorted2 : Sorted (fun r => pre w (k * 2) p2[r]!) n := by
    intro r s hrs hs
    obtain ⟨j, hj, rfl⟩ := pos_surjective κ n r (by omega)
    obtain ⟨j', hj', rfl⟩ := pos_surjective κ n s hs
    simp only [hpos j hj, hpos j' hj', hpre2 j hj, hpre2 j' hj']
    rcases Nat.eq_or_lt_of_le hrs with h | h
    · rw [pos_injective κ n j j' hj hj' h]
    · apply append_le_append (by simp [length_pre])
      rcases (pos_lt_pos_iff κ n j j' hj hj').1 h with h' | ⟨h', hjj'⟩
      · left
        rw [hκ_eq j hj, hκ_eq j' hj'] at h'
        exact (rank_lt_rank_iff (pre w k) n _ _ (hB j hj).1).1 h'
      · right
        rw [hκ_eq j hj, hκ_eq j' hj'] at h'
        exact ⟨(rank_eq_rank_iff (pre w k) n _ _ (hB j hj).1 (hB j' hj').1).1 h',
          hsorted j j' (le_of_lt hjj') hj'⟩
  have hahead : ∀ u, u < n → ahead n k u = (u + k) % n := by
    intro u hu
    unfold ahead
    split_ifs with hge
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hkey : ∀ r s, r < n → s < n →
      ((c[p2[r]!]!, c[ahead n k p2[r]!]!) = (c[p2[s]!]!, c[ahead n k p2[s]!]!) ↔
        pre w (k * 2) p2[r]! = pre w (k * 2) p2[s]!) := by
    intro r s hr hs
    have hu := hperm2.1 r hr
    have hv := hperm2.1 s hs
    simp only at hu hv
    have hu' : ahead n k p2[r]! < n := by rw [hahead _ hu]; exact Nat.mod_lt _ hw
    have hv' : ahead n k p2[s]! < n := by rw [hahead _ hv]; exact Nat.mod_lt _ hw
    rw [Prod.mk.injEq, hc _ hu, hc _ hv, hc _ hu', hc _ hv', rank_eq_rank_iff _ _ _ _ hu hv,
      rank_eq_rank_iff _ _ _ _ hu' hv', hahead _ hu, hahead _ hv, pre_mod, pre_mod,
      show k * 2 = k + k by omega, pre_add, pre_add]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
    · intro h
      exact List.append_inj h (by simp [length_pre])
  obtain ⟨hcls, hcl⟩ := classify_spec (fun r => (c[p2[r]!]!, c[ahead n k p2[r]!]!))
    (fun r => p2[r]!) n hperm2
    (hsorted2.contiguous.congr (fun r s hr hs => (hkey r s hr hs).symm)) 1 0
    (c[p2[0]!]!, c[if p2[0]! + k ≥ n then p2[0]! + k - n else p2[0]! + k]!) 1
    (Array.replicate n 0) (Nat.le_refl 1) hw (by simp) rfl
    (by have := first_le (fun r => (c[p2[r]!]!, c[ahead n k p2[r]!]!)) (1 - 1); omega)
    (by simp [IsStart])
    (by
      intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      have := first_le (fun r => (c[p2[r]!]!, c[ahead n k p2[r]!]!)) 0
      rw [getElem!_pos (Array.replicate n 0) _
        (by simp only [Array.size_replicate]; exact hperm2.1 0 hw)]
      simp only [Array.getElem_replicate]
      omega)
  refine ⟨hperm2, hsorted2, ?_, classes_eq_rank w (k * 2) p2 _ hperm2 hsorted2 hkey _ hcl⟩
  rw [hcls]
  exact countP_isStart_congr hkey

/-- The loop stops with prefixes as long as the block, or all different: then the order is that
of the rotations, and the class of rotation 0 is a row holding it. -/
theorem inv_final (w : ByteArray) (hw : 0 < w.size) (k : Nat) (p c : Array Nat) (cls : Nat)
    (h : Inv w k p c cls) (hstop : ¬ (k < w.size ∧ cls < w.size)) : SortSpec w p c := by
  obtain ⟨hperm, hsorted, hcls, hc⟩ := h
  set n := w.size with hn
  obtain ⟨r0, hr0, hp0⟩ := hperm.surj 0 hw
  replace hp0 : p[r0]! = 0 := hp0
  have hc0 : c[0]! = first (fun s => pre w k p[s]!) r0 := by
    have h1 : first (fun s => pre w k p[s]!) r0 = rank (pre w k) n p[r0]! :=
      first_eq_rank (pre w k) (fun s => p[s]!) n r0 hperm hsorted hr0
    rw [h1, hp0, hc 0 hw]
  have hf0 : first (fun s => pre w k p[s]!) r0 ≤ r0 := first_le _ _
  have hfk : pre w k p[first (fun s => pre w k p[s]!) r0]! = pre w k p[r0]! :=
    key_first (fun s => pre w k p[s]!) r0
  by_cases hkn : n ≤ k
  · refine ⟨hperm, fun r s hrs hs => pre_le_of_le w hkn _ _ (hsorted r s hrs hs), by omega, ?_⟩
    apply pre_eq_of_eq w hkn
    rw [hc0, hfk, hp0]
  · have hall : (List.range n).countP
        (fun r => decide (IsStart (fun r => pre w k p[r]!) r)) = n := by
      have h2 := List.countP_le_length (l := List.range n)
        (p := fun r => decide (IsStart (fun r => pre w k p[r]!) r))
      simp only [List.length_range] at h2
      omega
    have hstrict := lt_of_all_start hsorted hall
    have hfr : first (fun s => pre w k p[s]!) r0 = r0 := by
      by_contra hne
      have := hstrict (first (fun s => pre w k p[s]!) r0) r0 (by omega) hr0
      rw [hfk] at this
      exact lt_irrefl _ this
    refine ⟨hperm, ?_, by omega, ?_⟩
    · intro r s hrs hs
      rcases Nat.eq_or_lt_of_le hrs with h | h
      · rw [h]
      · exact le_of_lt (pre_lt_of_lt w (by omega) _ _ (hstrict r s h hs))
    · rw [hc0, hfr, hp0]

/-- `sortRotations` on a nonempty block: the rows in the order of the rotations, and a row of
rotation 0 in `c[0]`. -/
theorem sortRotations_spec (w : ByteArray) (hw : 0 < w.size) :
    SortSpec w (sortRotations w).1 (sortRotations w).2 := by
  obtain ⟨hk, hcs, hc⟩ := keyCounts_spec w _ 0 (w.get! 0).toNat
    (Array.emptyWithCapacity w.size) (Array.replicate 65536 0) rfl (Nat.zero_le _)
    (fun _ => rfl) (by simp) (fun j hj => absurd hj (by omega)) (by simp)
    (fun v hv => by simp [hv])
  unfold sortRotations
  simp only [Id.run_bind]
  generalize keyCounts w w.size 0 (w.get! 0).toNat (Array.emptyWithCapacity w.size)
    (Array.replicate 65536 0) = KC at hk hcs hc ⊢
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    show List.range' [:65536].start [:65536].size [:65536].step = List.range' 0 65536 from rfl,
    forIn_sums (key2 w) w.size (fun j _ => key2_lt w j) KC.2 hcs hc]
  swap
  · intro b s
    rfl
  have hinit := inv_init w hw KC.1 hk _ rfl _ rfl
  simp only [Id.run]
  refine while_inv (β := Array Nat × Array Nat × Nat × Nat) _
    (fun s => Inv w s.2.2.2 s.1 s.2.1 s.2.2.1 ∧ 0 < s.2.2.2)
    (fun s => w.size - s.2.2.2) (fun s => SortSpec w s.1 s.2.1) ?step _ ?start
  case start => exact ⟨hinit, Nat.zero_lt_two⟩
  rintro ⟨p, c, cls, k⟩ ⟨hI, hk0⟩
  simp only at hI hk0 ⊢
  by_cases hcond : k < w.size ∧ cls < w.size
  · have hb : (decide (k < w.size) && decide (cls < w.size)) = true := by simp [hcond]
    rw [ite_eq_left hb]
    simp only [Id.run_pure]
    exact ⟨⟨inv_double w k p c cls (le_of_lt hcond.1) hw hI _ rfl _ rfl, by omega⟩, by omega⟩
  · have hb : ¬ (decide (k < w.size) && decide (cls < w.size)) = true := by
      simpa using hcond
    rw [ite_eq_right hb]
    exact inv_final w hw k p c cls hI hcond

end Bzip2.Proofs.Bwt.Sort

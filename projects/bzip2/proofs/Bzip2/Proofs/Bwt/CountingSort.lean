import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Stable counting sort and class assignment

The two passes the oracle's forward transform (`Bzip2.Oracle.Compress.Bwt.sortRotations`) is
made of, on their own: entries `0 .. n - 1`, each with a key, are placed at the rows of a
stable counting sort (`place`, where `pos` is the row of an entry), and sorted rows are given
the first row of their run of equal keys (`classify`, where `first` is that row and `IsStart`
says where a run starts).

`place_spec` and `classify_spec` say what the passes compute; `first_eq_rank` says that the
first row of a run in sorted rows is the number of smaller keys, `rank`, which is how the oracle
can use a class as the next free row of its bucket. The C code sorts by other means
(`blocksort.c`), so there is nothing to cite here.

Choices: rows, entries and start indices are `Nat`, and permutations of `0 .. n - 1` are
functions (`IsPerm`), as the oracle's arrays are read with `[i]!`.
-/

namespace Bzip2.Proofs.Bwt.CountingSort

/-! ### Counting -/

theorem countP_range_succ (p : Nat → Bool) (i : Nat) :
    (List.range (i + 1)).countP p = (List.range i).countP p + if p i then 1 else 0 := by
  rw [List.range_succ, List.countP_append]
  simp [List.countP_cons]

theorem countP_range_mono (p : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    (List.range i).countP p ≤ (List.range j).countP p := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [h']
    · rw [countP_range_succ]
      have := ih (by omega)
      omega

/-- A predicate that holds exactly below `f` counts `f`. -/
theorem countP_range_eq (p : Nat → Bool) (n f : Nat) (hf : f ≤ n)
    (h : ∀ s, s < n → (p s = true ↔ s < f)) : (List.range n).countP p = f := by
  induction n generalizing f with
  | zero => simp; omega
  | succ n ih =>
    rw [countP_range_succ]
    rcases Nat.eq_or_lt_of_le hf with hf' | hf'
    · subst hf'
      have hn : p n = true := (h n (by omega)).2 (by omega)
      rw [ih n (by omega) (fun s hs => by have := h s (by omega); simp only [this]; omega), hn]
      simp
    · have hn : p n = false := by
        have := h n (by omega)
        cases hp : p n
        · rfl
        · rw [hp] at this; have := this.1 rfl; omega
      rw [ih f (by omega) (fun s hs => h s (by omega)), hn]
      simp

theorem countP_lt_add_countP_eq (κ : Nat → Nat) (v : Nat) (l : List Nat) :
    l.countP (fun j => κ j < v) + l.countP (fun j => κ j = v) =
      l.countP (fun j => κ j ≤ v) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> omega

/-- `p` implies `q` on `l`, and `q` holds without `p` somewhere: `q` counts more. -/
theorem countP_lt_of (p q : Nat → Bool) (l : List Nat) (hpq : ∀ x ∈ l, p x → q x)
    (x : Nat) (hx : x ∈ l) (hqx : q x) (hpx : ¬ p x) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.countP_cons]
    have hmono : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun z hz => hpq z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp [hqx, hpx]
      omega
    · have := ih (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) hx'
      by_cases hp : p y
      · simp [hp, hpq y List.mem_cons_self hp]
        omega
      · by_cases hq : q y <;> simp [hp, hq] <;> omega

/-! ### Permutations -/

/-- `f` maps `0 .. n - 1` one-to-one onto `0 .. n - 1`. -/
def IsPerm (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ r, r < n → f r < n) ∧ ∀ r s, r < n → s < n → f r = f s → r = s

theorem IsPerm.surj {n : Nat} {f : Nat → Nat} (h : IsPerm n f) (a : Nat) (ha : a < n) :
    ∃ r, r < n ∧ f r = a := by
  let g : Fin n → Fin n := fun r => ⟨f r.val, h.1 r.val r.isLt⟩
  have hinj : Function.Injective g := by
    intro r s hrs
    exact Fin.ext (h.2 r.val s.val r.isLt s.isLt (congrArg Fin.val hrs))
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hinj ⟨a, ha⟩
  exact ⟨r.val, r.isLt, congrArg Fin.val hr⟩

theorem IsPerm.map_perm {n : Nat} {f : Nat → Nat} (h : IsPerm n f) :
    ((List.range n).map f).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).2
  · intro a
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact h.1 r hr
    · intro ha
      exact h.surj a ha
  · apply List.Nodup.map_on _ List.nodup_range
    intro r hr s hs hrs
    exact h.2 r s (List.mem_range.1 hr) (List.mem_range.1 hs) hrs

theorem IsPerm.countP_eq {n : Nat} {f : Nat → Nat} (h : IsPerm n f) (P : Nat → Bool) :
    (List.range n).countP (fun r => P (f r)) = (List.range n).countP P := by
  have := h.map_perm.countP_eq P
  rw [List.countP_map] at this
  exact this

/-! ### Ranks -/

/-- The number of indices `b < n` whose key is below that of `a`: the row where the run of
`a`'s key starts once `0 .. n - 1` are sorted by key. -/
def rank {α : Type} [LinearOrder α] (key : Nat → α) (n a : Nat) : Nat :=
  (List.range n).countP fun b => key b < key a

theorem rank_lt {α : Type} [LinearOrder α] (key : Nat → α) (n a : Nat) (ha : a < n) :
    rank key n a < n := by
  have h := countP_lt_of (fun b => decide (key b < key a)) (fun _ => true) (List.range n)
    (fun _ _ _ => rfl) a (List.mem_range.2 ha) rfl (by simp)
  simpa [rank] using h

theorem rank_lt_rank_iff {α : Type} [LinearOrder α] (key : Nat → α) (n a a' : Nat)
    (ha : a < n) : rank key n a < rank key n a' ↔ key a < key a' := by
  constructor
  · intro h
    by_contra hn
    have hle : rank key n a' ≤ rank key n a :=
      List.countP_mono_left (fun b _ hb => by
        simp only [decide_eq_true_eq] at hb ⊢
        exact lt_of_lt_of_le hb (not_lt.1 hn))
    omega
  · intro h
    exact countP_lt_of _ _ _ (fun b _ hb => by
        simp only [decide_eq_true_eq] at hb ⊢
        exact lt_trans hb h) a (List.mem_range.2 ha) (by simpa using h) (by simp)

theorem rank_eq_rank_iff {α : Type} [LinearOrder α] (key : Nat → α) (n a a' : Nat)
    (ha : a < n) (ha' : a' < n) : rank key n a = rank key n a' ↔ key a = key a' := by
  constructor
  · intro h
    rcases lt_trichotomy (key a) (key a') with hlt | heq | hgt
    · have := (rank_lt_rank_iff key n a a' ha).2 hlt
      omega
    · exact heq
    · have := (rank_lt_rank_iff key n a' a ha').2 hgt
      omega
  · intro h
    simp only [rank, h]

/-- Counting through a permutation gives the rank. -/
theorem IsPerm.rank_eq {α : Type} [LinearOrder α] (key : Nat → α) {n : Nat} {f : Nat → Nat}
    (h : IsPerm n f) (a : Nat) :
    (List.range n).countP (fun r => decide (key (f r) < key a)) = rank key n a := by
  unfold rank
  exact h.countP_eq (fun b => decide (key b < key a))

/-! ### Stable counting sort -/

/-- The row of entry `i` in a stable counting sort of the entries `0 .. n - 1` by `κ`: the
entries with smaller keys, then the earlier ones with the same key. -/
def pos (κ : Nat → Nat) (n i : Nat) : Nat :=
  (List.range n).countP (fun j => κ j < κ i) + (List.range i).countP (fun j => κ j = κ i)

theorem pos_lt (κ : Nat → Nat) (n i : Nat) (hi : i < n) : pos κ n i < n := by
  unfold pos
  have h1 := countP_lt_add_countP_eq κ (κ i) (List.range n)
  have h2 : (List.range n).countP (fun j => κ j ≤ κ i) ≤ n := by
    simpa using List.countP_le_length (l := List.range n) (p := fun j => decide (κ j ≤ κ i))
  have h3 : (List.range (i + 1)).countP (fun j => κ j = κ i) ≤
      (List.range n).countP (fun j => κ j = κ i) := countP_range_mono _ (by omega)
  rw [countP_range_succ] at h3
  simp at h3
  omega

theorem pos_lt_pos_of_lt (κ : Nat → Nat) (n i j : Nat) (hi : i < n) (h : κ i < κ j) :
    pos κ n i < pos κ n j := by
  unfold pos
  have h1 := countP_lt_add_countP_eq κ (κ i) (List.range n)
  have h3 : (List.range (i + 1)).countP (fun j => κ j = κ i) ≤
      (List.range n).countP (fun j => κ j = κ i) := countP_range_mono _ (by omega)
  rw [countP_range_succ] at h3
  simp at h3
  have h4 : (List.range n).countP (fun x => κ x ≤ κ i) ≤
      (List.range n).countP (fun x => κ x < κ j) :=
    List.countP_mono_left (fun x _ hx => by simp at hx ⊢; omega)
  omega

theorem pos_lt_pos_of_eq (κ : Nat → Nat) (n i j : Nat) (hij : i < j) (h : κ i = κ j) :
    pos κ n i < pos κ n j := by
  unfold pos
  rw [h]
  have h3 : (List.range (i + 1)).countP (fun x => κ x = κ j) ≤
      (List.range j).countP (fun x => κ x = κ j) := countP_range_mono _ (by omega)
  rw [countP_range_succ] at h3
  simp [h] at h3
  omega

theorem pos_lt_pos_iff (κ : Nat → Nat) (n i j : Nat) (hi : i < n) (hj : j < n) :
    pos κ n i < pos κ n j ↔ κ i < κ j ∨ (κ i = κ j ∧ i < j) := by
  constructor
  · intro h
    rcases lt_trichotomy (κ i) (κ j) with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hij
      · subst hij
        omega
      · have := pos_lt_pos_of_eq κ n j i hij heq.symm
        omega
    · have := pos_lt_pos_of_lt κ n j i hj hgt
      omega
  · rintro (h | ⟨h, hij⟩)
    · exact pos_lt_pos_of_lt κ n i j hi h
    · exact pos_lt_pos_of_eq κ n i j hij h

theorem pos_injective (κ : Nat → Nat) (n i j : Nat) (hi : i < n) (hj : j < n)
    (h : pos κ n i = pos κ n j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hij
  · rcases lt_trichotomy (κ i) (κ j) with hlt | heq | hgt
    · have := pos_lt_pos_of_lt κ n i j hi hlt
      omega
    · have := pos_lt_pos_of_eq κ n i j hij heq
      omega
    · have := pos_lt_pos_of_lt κ n j i hj hgt
      omega
  · rcases lt_trichotomy (κ j) (κ i) with hlt | heq | hgt
    · have := pos_lt_pos_of_lt κ n j i hj hlt
      omega
    · have := pos_lt_pos_of_eq κ n j i hij heq
      omega
    · have := pos_lt_pos_of_lt κ n i j hi hgt
      omega

theorem pos_surjective (κ : Nat → Nat) (n r : Nat) (hr : r < n) :
    ∃ i, i < n ∧ pos κ n i = r := by
  let f : Fin n → Fin n := fun i => ⟨pos κ n i.val, pos_lt κ n i.val i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j h
    exact Fin.ext (pos_injective κ n i.val j.val i.isLt j.isLt (congrArg Fin.val h))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

/-- Stable placement of the entries `i .. n - 1`: entry `i` goes to the row `next[κ i]`, the next
free row of its key, which then moves on by one; the row holds `val i`. -/
def place (κ val : Nat → Nat) (n i : Nat) (next out : Array Nat) : Array Nat :=
  if i < n then
    place κ val n (i + 1) (next.set! (κ i) (next[κ i]! + 1)) (out.set! next[κ i]! (val i))
  else out
termination_by n - i

theorem place_size (κ val : Nat → Nat) (n i : Nat) (next out : Array Nat) :
    (place κ val n i next out).size = out.size := by
  induction i, next, out using place.induct κ val n with
  | case1 i next out hi ih =>
    rw [place, ite_eq_left hi, ih]
    simp
  | case2 i next out hi =>
    rw [place, ite_eq_right hi]

/-- After the entries before `i`, the next free row of each key is where `pos` puts the next
entry with that key. -/
def Cursor (κ : Nat → Nat) (n i : Nat) (next : Array Nat) : Prop :=
  ∀ j, j < n → next[κ j]! = (List.range n).countP (fun x => κ x < κ j) +
    (List.range i).countP (fun x => κ x = κ j)

/-- `place` puts every entry `j ≥ i` at its row `pos κ n j`, and leaves the other rows alone. -/
theorem place_spec (κ val : Nat → Nat) (n : Nat) (i : Nat) (next out : Array Nat)
    (hsize : out.size = n) (hkey : ∀ j, j < n → κ j < next.size)
    (hcur : Cursor κ n i next) :
    (∀ j, i ≤ j → j < n → (place κ val n i next out)[pos κ n j]! = val j) ∧
    (∀ r, (∀ j, i ≤ j → j < n → pos κ n j ≠ r) → (place κ val n i next out)[r]! = out[r]!) := by
  induction i, next, out using place.induct κ val n with
  | case1 i next out hi ih =>
    rw [place, ite_eq_left hi]
    have hpi : next[κ i]! = pos κ n i := by rw [hcur i hi]; rfl
    have hsize' : (out.set! next[κ i]! (val i)).size = n := by simp [hsize]
    have hkey' : ∀ j, j < n → κ j < (next.set! (κ i) (next[κ i]! + 1)).size := by
      intro j hj
      simp [hkey j hj]
    have hcur' : Cursor κ n (i + 1) (next.set! (κ i) (next[κ i]! + 1)) := by
      intro j hj
      rw [countP_range_succ]
      by_cases hk : κ i = κ j
      · rw [← hk, Array.getElem!_set!_self _ _ _ (hkey i hi), hcur i hi]
        simp
        omega
      · rw [Array.getElem!_set!_ne _ _ _ _ hk, hcur j hj]
        simp [hk]
    obtain ⟨h1, h2⟩ := ih hsize' hkey' hcur'
    constructor
    · intro j hij hj
      rcases Nat.eq_or_lt_of_le hij with he | hlt
      · rw [← he, h2]
        · rw [hpi, Array.getElem!_set!_self _ _ _ (by rw [hsize]; exact pos_lt κ n i hi)]
        · intro j' hj' hj'n heq
          exact absurd (pos_injective κ n j' i hj'n hi heq) (by omega)
      · exact h1 j hlt hj
    · intro r hr
      rw [h2 r (fun j hj hjn => hr j (by omega) hjn), hpi]
      exact Array.getElem!_set!_ne _ _ _ _ (hr i (Nat.le_refl i) hi)
  | case2 i next out hi =>
    rw [place, ite_eq_right hi]
    exact ⟨fun j hij hj => absurd hj (by omega), fun r _ => rfl⟩

/-! ### Runs of equal keys -/

/-- Rows `0 .. n - 1` are in ascending order of `key`. -/
def Sorted {α : Type} [Preorder α] (key : Nat → α) (n : Nat) : Prop :=
  ∀ r s, r ≤ s → s < n → key r ≤ key s

/-- Equal keys are contiguous among the rows `0 .. n - 1`. -/
def Contiguous {α : Type} (key : Nat → α) (n : Nat) : Prop :=
  ∀ r t s, r ≤ t → t ≤ s → s < n → key r = key s → key t = key r

theorem Sorted.contiguous {α : Type} [PartialOrder α] {key : Nat → α} {n : Nat}
    (h : Sorted key n) : Contiguous key n := by
  intro r t s hrt hts hs heq
  apply le_antisymm
  · rw [heq]
    exact h t s hts hs
  · exact h r t hrt (by omega)

/-- Keys with the same equalities among the rows have the same runs. -/
theorem Contiguous.congr {α β : Type} {key : Nat → α} {key' : Nat → β} {n : Nat}
    (h : Contiguous key n) (he : ∀ r s, r < n → s < n → (key r = key s ↔ key' r = key' s)) :
    Contiguous key' n := by
  intro r t s hrt hts hs heq
  have := h r t s hrt hts hs ((he r s (by omega) hs).2 heq)
  exact ((he t r (by omega) (by omega)).1 this)

/-- Row `r` starts a run of equal keys: it is row 0, or the key changes there. -/
def IsStart {α : Type} (key : Nat → α) (r : Nat) : Prop := r = 0 ∨ key (r - 1) ≠ key r

instance {α : Type} [DecidableEq α] (key : Nat → α) (r : Nat) : Decidable (IsStart key r) := by
  unfold IsStart
  infer_instance

/-- The first row whose key is that of row `r`. -/
def first {α : Type} [DecidableEq α] (key : Nat → α) (r : Nat) : Nat :=
  Nat.find (⟨r, rfl⟩ : ∃ s, key s = key r)

theorem first_le {α : Type} [DecidableEq α] (key : Nat → α) (r : Nat) : first key r ≤ r :=
  Nat.find_min' _ rfl

theorem key_first {α : Type} [DecidableEq α] (key : Nat → α) (r : Nat) :
    key (first key r) = key r :=
  Nat.find_spec (⟨r, rfl⟩ : ∃ s, key s = key r)

theorem key_ne_of_lt_first {α : Type} [DecidableEq α] (key : Nat → α) (r s : Nat)
    (h : s < first key r) : key s ≠ key r :=
  Nat.find_min (⟨r, rfl⟩ : ∃ s, key s = key r) h

/-- `first` only depends on which rows up to `r` have the key of row `r`. -/
theorem first_congr {α β : Type} [DecidableEq α] [DecidableEq β] (key : Nat → α)
    (key' : Nat → β) (r : Nat) (h : ∀ s, s ≤ r → (key s = key r ↔ key' s = key' r)) :
    first key r = first key' r := by
  apply le_antisymm
  · exact Nat.find_min' _ ((h _ (first_le key' r)).2 (key_first key' r))
  · exact Nat.find_min' _ ((h _ (first_le key r)).1 (key_first key r))

/-- In sorted rows, the run of row `r` starts after the rows with smaller keys. -/
theorem first_eq_countP {α : Type} [LinearOrder α] [DecidableEq α] (key : Nat → α) (n r : Nat)
    (hs : Sorted key n) (hr : r < n) :
    first key r = (List.range n).countP (fun s => key s < key r) := by
  symm
  apply countP_range_eq _ n _ (by have := first_le key r; omega)
  intro s hs'
  simp only [decide_eq_true_eq]
  constructor
  · intro hlt
    by_contra hge
    have h1 := hs (first key r) s (by omega) hs'
    rw [key_first key r] at h1
    exact absurd hlt (not_lt.2 h1)
  · intro hlt
    exact lt_of_le_of_ne (hs s r (by have := first_le key r; omega) hr)
      (key_ne_of_lt_first key r s hlt)

/-- In rows sorted by `key ∘ f`, for a permutation `f`, the run of row `r` starts at the rank of
its key. -/
theorem first_eq_rank {α : Type} [LinearOrder α] [DecidableEq α] (key : Nat → α)
    (f : Nat → Nat) (n r : Nat)
    (hf : IsPerm n f) (hs : Sorted (fun s => key (f s)) n) (hr : r < n) :
    first (fun s => key (f s)) r = rank key n (f r) := by
  rw [first_eq_countP _ n r hs hr, rank]
  exact hf.countP_eq (fun b => decide (key b < key (f r)))

/-- Class assignment over the sorted rows `i .. n - 1`: the row `row i` of the classes gets the
first row of the run of equal keys that row `i` is in, `st` is the first row of the current
run, whose key is `prev`, and `cls` counts the runs. -/
def classify {α : Type} [DecidableEq α] (key : Nat → α) (row : Nat → Nat) (n i st : Nat)
    (prev : α) (cls : Nat) (c : Array Nat) : Array Nat × Nat :=
  if i < n then
    if key i ≠ prev then classify key row n (i + 1) i (key i) (cls + 1) (c.set! (row i) i)
    else classify key row n (i + 1) st prev cls (c.set! (row i) st)
  else (c, cls)
termination_by n - i

theorem classify_size {α : Type} [DecidableEq α] (key : Nat → α) (row : Nat → Nat)
    (n i st : Nat) (prev : α) (cls : Nat) (c : Array Nat) :
    (classify key row n i st prev cls c).1.size = c.size := by
  induction i, st, prev, cls, c using classify.induct key row n with
  | case1 i st prev cls c hlt hne ih =>
    rw [classify, ite_eq_left hlt, ite_eq_left hne, ih]
    simp
  | case2 i st prev cls c hlt hne ih =>
    rw [classify, ite_eq_left hlt, ite_eq_right hne, ih]
    simp
  | case3 i st prev cls c hlt =>
    rw [classify, ite_eq_right hlt]

/-- `classify` from row `i` on gives every row the first row of its run, and counts the runs. -/
theorem classify_spec {α : Type} [DecidableEq α] (key : Nat → α) (row : Nat → Nat) (n : Nat)
    (hrow : IsPerm n row) (hcont : Contiguous key n) (i st : Nat) (prev : α) (cls : Nat)
    (c : Array Nat) (hi : 1 ≤ i) (hin : i ≤ n) (hcs : c.size = n)
    (hprev : prev = key (i - 1)) (hst : st = first key (i - 1))
    (hcls : cls = (List.range i).countP (fun r => decide (IsStart key r)))
    (hc : ∀ r, r < i → c[row r]! = first key r) :
    (classify key row n i st prev cls c).2 =
        (List.range n).countP (fun r => decide (IsStart key r)) ∧
      ∀ r, r < n → (classify key row n i st prev cls c).1[row r]! = first key r := by
  induction i, st, prev, cls, c using classify.induct key row n with
  | case1 i st prev cls c hlt hne ih =>
    rw [classify, ite_eq_left hlt, ite_eq_left hne]
    have hfirst : first key i = i := by
      apply le_antisymm (first_le key i)
      by_contra hlt'
      have h1 := key_first key i
      have h2 := hcont (first key i) (i - 1) i (by omega) (by omega) hlt h1
      rw [h1, ← hprev] at h2
      exact hne h2.symm
    apply ih (by omega) (by omega) (by simp [hcs]) (by simp) (by simp [hfirst])
    · rw [hcls, List.range_succ, List.countP_append]
      have : IsStart key i := Or.inr (fun h => hne (by rw [hprev]; exact h.symm))
      simp [this]
    · intro r hr
      have hri : row i < n := hrow.1 i hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | rfl
      · rw [Array.getElem!_set!_ne _ _ _ _ (fun h => by
          have := hrow.2 i r hlt (by omega) h
          omega)]
        exact hc r hr'
      · rw [Array.getElem!_set!_self _ _ _ (by rw [hcs]; exact hri), hfirst]
  | case2 i st prev cls c hlt hne ih =>
    rw [classify, ite_eq_left hlt, ite_eq_right hne]
    have hkey : key i = key (i - 1) := by rw [← hprev]; exact not_not.1 hne
    have hfirst : first key i = first key (i - 1) := by
      apply le_antisymm
      · exact Nat.find_min' _ (by rw [key_first key (i - 1), hkey])
      · exact Nat.find_min' _ (by rw [key_first key i, hkey])
    apply ih (by omega) (by omega) (by simp [hcs]) (by simp [hprev, hkey])
      (by simp [hst, hfirst])
    · rw [hcls, List.range_succ, List.countP_append]
      have : ¬ IsStart key i := by
        rintro (h | h)
        · omega
        · exact h hkey.symm
      simp [this]
    · intro r hr
      have hri : row i < n := hrow.1 i hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | rfl
      · rw [Array.getElem!_set!_ne _ _ _ _ (fun h => by
          have := hrow.2 i r hlt (by omega) h
          omega)]
        exact hc r hr'
      · rw [Array.getElem!_set!_self _ _ _ (by rw [hcs]; exact hri), hst, hfirst]
  | case3 i st prev cls c hlt =>
    rw [classify, ite_eq_right hlt]
    have hin' : i = n := by omega
    subst hin'
    exact ⟨hcls, hc⟩

/-- Keys with the same equalities among the rows `0 .. n - 1` start runs at the same rows. -/
theorem countP_isStart_congr {α β : Type} [DecidableEq α] [DecidableEq β] {key : Nat → α}
    {key' : Nat → β} {n : Nat}
    (he : ∀ r s, r < n → s < n → (key r = key s ↔ key' r = key' s)) :
    (List.range n).countP (fun r => decide (IsStart key r)) =
      (List.range n).countP (fun r => decide (IsStart key' r)) := by
  apply List.countP_congr
  intro r hr
  have hr' : r < n := List.mem_range.1 hr
  simp only [decide_eq_true_eq, IsStart]
  exact or_congr Iff.rfl (not_congr (he (r - 1) r (by omega) hr'))

/-- When every row starts a run, sorted keys strictly increase. -/
theorem lt_of_all_start {α : Type} [LinearOrder α] [DecidableEq α] {key : Nat → α} {n : Nat}
    (hs : Sorted key n)
    (hall : (List.range n).countP (fun r => decide (IsStart key r)) = n) :
    ∀ r s, r < s → s < n → key r < key s := by
  have hst : ∀ r, r < n → IsStart key r := by
    intro r hr
    have h := (List.countP_eq_length (l := List.range n)).1 (by simpa using hall) r
      (List.mem_range.2 hr)
    simpa using h
  intro r s hrs hs'
  induction s with
  | zero => omega
  | succ s ih =>
    have hstep : key s < key (s + 1) := by
      rcases hst (s + 1) hs' with h | h
      · omega
      · exact lt_of_le_of_ne (hs s (s + 1) (by omega) hs') h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hrs with h | h
    · exact lt_trans (ih h (by omega)) hstep
    · rw [h]
      exact hstep

end Bzip2.Proofs.Bwt.CountingSort

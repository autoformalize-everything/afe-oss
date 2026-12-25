import Bzip2.Proofs.Bwt.Links
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# `BZ2_decompress`, small mode: the links, as the C computes them

The loops of `decompress.c:532-551` and `BZ2_indexIntoF` (`bzlib.c:687-698`) on natural numbers,
and what they compute. Nothing here is about lifted code or memory.

`ll` is what `GET_LL` gives at each entry: the pair `ll16[i]`, `ll4[i]` read as one number
(`bzlib_private.h:464-473`; every link is below `nblock`, so it fits in the 20 bits). Before the
first loop `ll16[i]` holds the block's byte `i`.

* `indexIntoF`, `indexIntoF_spec`: the binary search gives the bucket of `cftab` that holds the
  index.
* `tPass`, `tPasses`, `tVector`: the loop that builds `T` (`decompress.c:536-540`);
  `tVector_get`: `T[i]` is the spec's `slot L i`, so `T` is a permutation of the entries.
* `revStart`, `revPass`, `revPasses`, `revLoop`: the pointer reversal (`decompress.c:543-551`);
  `reversal_ends`: it stops, after at most `nblock` passes.
* `smallLinks`, `smallLinks_get`: the links it leaves: `T`'s inverse (`next L`) on the cycle of
  `origPtr` (`OnCycle`), `T` itself (`slot L`) on the other cycles, which stay as they were.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Proofs.Bwt.Links Bzip2.Proofs.Bwt.Slots

/-! ### `BZ2_indexIntoF` -/

/-- The `do ... while` of `BZ2_indexIntoF` (`bzlib.c:692-696`) from `nb` and `na`, with at most
`fuel` passes. -/
def searchLoop (cftab : Array Nat) (indx : Nat) : Nat → Nat → Nat → Nat
  | 0, nb, _ => nb
  | fuel + 1, nb, na =>
    let mid := (nb + na) / 2
    let nb' := if cftab[mid]! ≤ indx then mid else nb
    let na' := if cftab[mid]! ≤ indx then na else mid
    if na' - nb' = 1 then nb' else searchLoop cftab indx fuel nb' na'

/-- `BZ2_indexIntoF (indx, cftab)` (`bzlib.c:687-698`). -/
def indexIntoF (cftab : Array Nat) (indx : Nat) : Nat := searchLoop cftab indx 256 0 256

theorem searchLoop_spec (cftab : Array Nat) (indx : Nat) (fuel : Nat) :
    ∀ nb na, nb < na → na - nb ≤ fuel → cftab[nb]! ≤ indx → indx < cftab[na]! →
      let r := searchLoop cftab indx fuel nb na
      nb ≤ r ∧ r < na ∧ cftab[r]! ≤ indx ∧ indx < cftab[r + 1]! := by
  induction fuel with
  | zero => intro nb na h1 h2; omega
  | succ fuel ih =>
    intro nb na h1 h2 h3 h4
    simp only [searchLoop]
    by_cases h2' : na - nb = 1
    · have hmid : (nb + na) / 2 = nb := by omega
      have hna : na = nb + 1 := by omega
      simp only [hmid, h3, ↓reduceIte, h2']
      exact ⟨Nat.le_refl _, h1, trivial, hna ▸ h4⟩
    · have hm1 : nb < (nb + na) / 2 := by omega
      have hm2 : (nb + na) / 2 < na := by omega
      by_cases hc : cftab[(nb + na) / 2]! ≤ indx
      · simp only [hc, ↓reduceIte]
        split
        · next he =>
          have : na = (nb + na) / 2 + 1 := by omega
          exact ⟨by omega, hm2, hc, this ▸ h4⟩
        · have := ih ((nb + na) / 2) na hm2 (by omega) hc h4
          exact ⟨by omega, this.2.1, this.2.2⟩
      · simp only [hc, ↓reduceIte]
        split
        · next he =>
          have : (nb + na) / 2 = nb + 1 := by omega
          exact ⟨Nat.le_refl _, h1, h3, this ▸ Nat.lt_of_not_le hc⟩
        · have := ih nb ((nb + na) / 2) hm1 (by omega) h3 (Nat.lt_of_not_le hc)
          exact ⟨this.1, by omega, this.2.2⟩

/-- On a table with `cftab[0] ≤ indx < cftab[256]`, `BZ2_indexIntoF` returns a bucket below 256
that holds `indx`. -/
theorem indexIntoF_spec (cftab : Array Nat) (indx : Nat) (h0 : cftab[0]! ≤ indx)
    (h1 : indx < cftab[256]!) :
    indexIntoF cftab indx < 256 ∧ cftab[indexIntoF cftab indx]! ≤ indx ∧
      indx < cftab[indexIntoF cftab indx + 1]! := by
  have := searchLoop_spec cftab indx 256 0 256 (by omega) (by omega) h0 h1
  exact this.2

/-! ### `cftab` of a block's bytes -/

theorem cum_zero (L : List UInt8) : cum L 0 = 0 := by simp [cum]

theorem cum_256 (L : List UInt8) : cum L 256 = L.length := by
  have : L.filter (fun x => x.toNat < 256) = L := by
    rw [List.filter_eq_self]
    intro x _
    simpa using x.toNat_lt
  simp [cum, this]

theorem cum_mono (L : List UInt8) {a b : Nat} (h : a ≤ b) : cum L a ≤ cum L b := by
  have : L.filter (fun x => x.toNat < a) =
      (L.filter (fun x => x.toNat < b)).filter (fun x => x.toNat < a) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x.toNat < a
    · have : x.toNat < b := by omega
      simp [hx, this]
    · simp [hx]
  unfold cum
  rw [this]
  exact List.length_filter_le _ _

theorem cumArr_get_nat (L : List UInt8) (j : Nat) (hj : j ≤ 256) : (cumArr L)[j]! = cum L j := by
  rw [getElem!_pos (cumArr L) j (by rw [cumArr_size]; omega)]
  simp [cumArr]

/-- A bucket of `cftab` that holds `i` is the only one. -/
theorem cum_bucket_unique (L : List UInt8) {a b i : Nat} (ha : cum L a ≤ i)
    (ha' : i < cum L (a + 1)) (hb : cum L b ≤ i) (hb' : i < cum L (b + 1)) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := cum_mono L (show a + 1 ≤ b by omega)
    omega
  · exact h
  · have := cum_mono L (show b + 1 ≤ a by omega)
    omega

/-- The row that the byte at `x` fills is in that byte's bucket. -/
theorem slot_bucket (L : List UInt8) (x : Nat) (hx : x < L.length) :
    cum L (L.getD x 0).toNat ≤ Spec.Bwt.slot L x ∧
      Spec.Bwt.slot L x < cum L ((L.getD x 0).toNat + 1) := by
  have hget : L.getD x 0 = L[x] := by simp [hx]
  have hslot : Spec.Bwt.slot L x = cum L (L.getD x 0).toNat + (L.take x).count (L.getD x 0) := by
    rw [← countAt_current, countAt, cftab_eq_cum]
  have hlt : (L.take x).count (L.getD x 0) < L.count (L.getD x 0) := by
    have h1 : (L.take (x + 1)).count (L.getD x 0) = (L.take x).count (L.getD x 0) + 1 := by
      rw [hget, List.take_add_one, List.getElem?_eq_getElem hx, Option.toList_some,
        List.count_append, List.count_singleton_self]
    have h2 := (List.take_sublist (x + 1) L).count_le (L.getD x 0)
    omega
  have hsucc : cum L ((L.getD x 0).toNat + 1) =
      cum L (L.getD x 0).toNat + L.count (L.getD x 0) := by
    rw [cum_succ L _ (L.getD x 0).toNat_lt, UInt8.ofNat_toNat]
  omega

/-- Row `i`'s bucket of `cftab` is the byte at `next L i`: the first column of the sorted
rotations. -/
theorem indexIntoF_cumArr (L : List UInt8) (i : Nat) (hi : i < L.length) :
    indexIntoF (cumArr L) i = (L.getD (Spec.Bwt.next L i) 0).toNat := by
  have h0 : (cumArr L)[0]! ≤ i := by
    rw [cumArr_get_nat L 0 (by omega), cum_zero]
    omega
  have h1 : i < (cumArr L)[256]! := by
    rw [cumArr_get_nat L 256 (by omega), cum_256]
    exact hi
  obtain ⟨hr, hlo, hhi⟩ := indexIntoF_spec (cumArr L) i h0 h1
  rw [cumArr_get_nat L _ (by omega)] at hlo
  rw [cumArr_get_nat L _ (by omega)] at hhi
  have hb := slot_bucket L (Spec.Bwt.next L i) (next_lt L (by omega) i)
  rw [slot_next L i hi] at hb
  exact cum_bucket_unique L hlo hhi hb.1 hb.2

/-! ### The `T` vector -/

/-- One pass of the loop that builds `T` (`decompress.c:537-539`): `uc = (UChar)(ll16[i])`,
`SET_LL(i, cftabCopy[uc])`, `cftabCopy[uc]++`, on `(ll, cftabCopy)`. -/
def tPass (i : Nat) (s : Array Nat × Array Nat) : Array Nat × Array Nat :=
  let uc := s.1[i]! % 256
  (s.1.set! i s.2[uc]!, s.2.modify uc (· + 1))

/-- The first `k` passes, `i = 0 .. k - 1`. -/
def tPasses (s : Array Nat × Array Nat) : Nat → Array Nat × Array Nat
  | 0 => s
  | k + 1 => tPass k (tPasses s k)

/-- `T`: the loop over the whole block, from the bytes in `ll16` and the copy of `cftab`
(`decompress.c:533-540`). -/
def tVector (L : List UInt8) (cftab : Array Nat) : Array Nat :=
  (tPasses (L.toArray.map UInt8.toNat, cftab) L.length).1

/-- After `k` passes: the first `k` entries hold their rows, the others still their bytes, and
`cftabCopy[b]` is the next row of byte `b`. -/
theorem tPasses_inv (L : List UInt8) (k : Nat) (hk : k ≤ L.length) :
    let s := tPasses (L.toArray.map UInt8.toNat, cumArr L) k
    s.1.size = L.length ∧ s.2.size = 257 ∧
      (∀ i < L.length, s.1[i]! = if i < k then Spec.Bwt.slot L i else (L.getD i 0).toNat) ∧
      (∀ b : UInt8, s.2[b.toNat]! = countAt L k b) := by
  induction k with
  | zero =>
    refine ⟨by simp [tPasses], by simp [tPasses, cumArr_size], ?_, ?_⟩
    · intro i hi
      simp [tPasses, hi]
    · intro b
      simp only [tPasses, countAt, List.take_zero, List.count_nil, Nat.add_zero]
      exact cumArr_get L b
  | succ k ih =>
    obtain ⟨hs1, hs2, hll, hc⟩ := ih (by omega)
    have hkL : k < L.length := by omega
    simp only [tPasses, tPass]
    generalize tPasses (L.toArray.map UInt8.toNat, cumArr L) k = s at hs1 hs2 hll hc ⊢
    have huc : s.1[k]! % 256 = (L.getD k 0).toNat := by
      rw [hll k hkL, ite_eq_right (Nat.lt_irrefl k)]
      exact Nat.mod_eq_of_lt (L.getD k 0).toNat_lt
    have hrow : s.2[(L.getD k 0).toNat]! = Spec.Bwt.slot L k := by
      rw [hc, countAt_current]
    rw [huc, hrow]
    refine ⟨by simpa using hs1, by simpa using hs2, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik
        rw [Array.getElem!_set!_self _ _ _ (by omega), ite_eq_left (Nat.lt_succ_self i)]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hik), hll i hi]
        by_cases h : i < k
        · rw [ite_eq_left h, ite_eq_left (show i < k + 1 by omega)]
        · rw [ite_eq_right h, ite_eq_right (show ¬ i < k + 1 by omega)]
    · intro b
      have hb : b.toNat < s.2.size := by
        have := b.toNat_lt
        omega
      have hm : (s.2.modify (L.getD k 0).toNat (· + 1))[b.toNat]! =
          if (L.getD k 0).toNat = b.toNat then s.2[b.toNat]! + 1 else s.2[b.toNat]! := by
        simp [getElem!_pos, hb, Array.getElem_modify]
      rw [hm, hc b, countAt_succ L k hkL b]
      by_cases h : L.getD k 0 = b
      · rw [ite_eq_left (congrArg UInt8.toNat h), ite_eq_left (beq_iff_eq.mpr h)]
      · rw [ite_eq_right (fun e => h (UInt8.toNat_inj.mp e)),
          ite_eq_right (fun e => h (beq_iff_eq.mp e)), Nat.add_zero]

theorem tVector_size (L : List UInt8) : (tVector L (cumArr L)).size = L.length :=
  (tPasses_inv L L.length (Nat.le_refl _)).1

/-- `T[i]` is the row that byte `i` fills. -/
theorem tVector_get (L : List UInt8) (i : Nat) (hi : i < L.length) :
    (tVector L (cumArr L))[i]! = Spec.Bwt.slot L i := by
  have := (tPasses_inv L L.length (Nat.le_refl _)).2.2.1 i hi
  rwa [ite_eq_left hi] at this

/-! ### The cycle of `origPtr` -/

/-- `x` is on the cycle of `T` through `p`. -/
def OnCycle (L : List UInt8) (p x : Nat) : Prop := ∃ m, (Spec.Bwt.slot L)^[m] p = x

theorem iterate_slot_lt (L : List UInt8) (p : Nat) (hp : p < L.length) (m : Nat) :
    (Spec.Bwt.slot L)^[m] p < L.length := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact slot_lt L _ ih

/-- The cycle through `p` has a length `k`, at most `nblock`: `T^k p = p`, and the `k` points
before it are distinct. -/
theorem cycle_exists (L : List UInt8) (p : Nat) (hp : p < L.length) :
    ∃ k, 0 < k ∧ k ≤ L.length ∧ (Spec.Bwt.slot L)^[k] p = p ∧
      ∀ a < k, ∀ b < k, (Spec.Bwt.slot L)^[a] p = (Spec.Bwt.slot L)^[b] p → a = b := by
  let f : Fin L.length → Fin L.length := fun i =>
    ⟨Spec.Bwt.slot L i.val, slot_lt L i.val i.isLt⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact slot_injective L i.val j.val i.isLt j.isLt (congrArg Fin.val h)
  have hval : ∀ m, (f^[m] ⟨p, hp⟩).val = (Spec.Bwt.slot L)^[m] p := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hper : (⟨p, hp⟩ : Fin L.length) ∈ Function.periodicPts f := hf.mem_periodicPts _
  refine ⟨Function.minimalPeriod f ⟨p, hp⟩,
    Function.minimalPeriod_pos_of_mem_periodicPts hper, ?_, ?_, ?_⟩
  · have h := Finset.card_le_card_of_injOn
      (s := Finset.range (Function.minimalPeriod f ⟨p, hp⟩)) (t := Finset.univ)
      (fun m => f^[m] ⟨p, hp⟩) (fun _ _ => Finset.mem_univ _) (by
        intro a ha b hb hab
        rw [Finset.coe_range] at ha hb
        exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab)
    simpa using h
  · rw [← hval, Function.iterate_minimalPeriod]
  · intro a ha b hb hab
    refine Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := ⟨p, hp⟩) ha hb ?_
    apply Fin.ext
    rw [hval, hval]
    exact hab

theorem onCycle_self (L : List UInt8) (p : Nat) : OnCycle L p p := ⟨0, rfl⟩

theorem onCycle_lt {L : List UInt8} {p x : Nat} (hp : p < L.length) (h : OnCycle L p x) :
    x < L.length := by
  obtain ⟨m, rfl⟩ := h
  exact iterate_slot_lt L p hp m

/-- The inverse of `T` keeps the cycle. -/
theorem onCycle_next {L : List UInt8} {p x : Nat} (hp : p < L.length) (h : OnCycle L p x) :
    OnCycle L p (Spec.Bwt.next L x) := by
  obtain ⟨k, hk0, -, hk, -⟩ := cycle_exists L p hp
  have key : ∀ m, OnCycle L p (Spec.Bwt.next L ((Spec.Bwt.slot L)^[m + 1] p)) := by
    intro m
    refine ⟨m, ?_⟩
    rw [Function.iterate_succ_apply', next_slot L _ (iterate_slot_lt L p hp m)]
  obtain ⟨m, rfl⟩ := h
  cases m with
  | zero =>
    have := key (k - 1)
    rwa [show k - 1 + 1 = k by omega, hk] at this
  | succ m => exact key m

/-! ### The pointer reversal -/

/-- The variables of the pointer reversal: `ll16`/`ll4`, `i` and `j`. -/
structure Rev where
  /-- `GET_LL` of each entry. -/
  ll : Array Nat
  /-- `i`. -/
  i : Nat
  /-- `j`. -/
  j : Nat

/-- `i = origPtr; j = GET_LL(i);` (`decompress.c:543-544`). -/
def revStart (ll : Array Nat) (origPtr : Nat) : Rev := { ll, i := origPtr, j := ll[origPtr]! }

/-- One pass of the body (`decompress.c:546-549`): `tmp = GET_LL(j); SET_LL(j, i); i = j;
j = tmp;`. -/
def revPass (r : Rev) : Rev :=
  let tmp := r.ll[r.j]!
  { ll := r.ll.set! r.j r.i, i := r.j, j := tmp }

/-- `k` passes of the body. -/
def revPasses (r : Rev) : Nat → Rev
  | 0 => r
  | k + 1 => revPass (revPasses r k)

/-- The `do ... while (i != s->origPtr)` (`decompress.c:545-551`), with at most `fuel` passes. -/
def revLoop (origPtr : Nat) : Nat → Rev → Rev
  | 0, r => r
  | fuel + 1, r =>
    let r' := revPass r
    if r'.i = origPtr then r' else revLoop origPtr fuel r'

/-- The links small mode walks: `T` with the cycle of `origPtr` reversed in place
(`decompress.c:532-551`). `reversal_ends` shows that `nblock` passes of fuel are enough. -/
def smallLinks (L : List UInt8) (origPtr : Nat) (cftab : Array Nat) : Array Nat :=
  (revLoop origPtr L.length (revStart (tVector L cftab) origPtr)).ll

/-- The reversal after `m` passes, `m` at most the cycle's length `k`: `i` and `j` are `m` and
`m + 1` steps of `T` from `origPtr`, and the points `1 .. m` steps from it link backwards. -/
theorem revPasses_inv (L : List UInt8) (p : Nat) (hp : p < L.length) (k : Nat) (hk0 : 0 < k)
    (hk : (Spec.Bwt.slot L)^[k] p = p)
    (hinj : ∀ a < k, ∀ b < k, (Spec.Bwt.slot L)^[a] p = (Spec.Bwt.slot L)^[b] p → a = b)
    (m : Nat) (hm : m ≤ k) :
    let r := revPasses (revStart (tVector L (cumArr L)) p) m
    r.i = (Spec.Bwt.slot L)^[m] p ∧ r.j = (Spec.Bwt.slot L)^[m + 1] p ∧
      r.ll.size = L.length ∧
      (∀ x < L.length, (∃ l, 1 ≤ l ∧ l ≤ m ∧ (Spec.Bwt.slot L)^[l] p = x) →
        r.ll[x]! = Spec.Bwt.next L x) ∧
      (∀ x < L.length, (¬ ∃ l, 1 ≤ l ∧ l ≤ m ∧ (Spec.Bwt.slot L)^[l] p = x) →
        r.ll[x]! = Spec.Bwt.slot L x) := by
  induction m with
  | zero =>
    refine ⟨rfl, ?_, tVector_size L, ?_, ?_⟩
    · exact tVector_get L p hp
    · rintro x - ⟨l, h1, h2, -⟩
      omega
    · intro x hx _
      exact tVector_get L x hx
  | succ m ih =>
    obtain ⟨hi, hj, hsize, hon, hoff⟩ := ih (by omega)
    simp only [revPasses, revPass]
    generalize revPasses (revStart (tVector L (cumArr L)) p) m = r at hi hj hsize hon hoff ⊢
    have hjlt : r.j < L.length := by
      rw [hj]
      exact iterate_slot_lt L p hp _
    -- `j` has not been written yet
    have hfresh : ¬ ∃ l, 1 ≤ l ∧ l ≤ m ∧ (Spec.Bwt.slot L)^[l] p = r.j := by
      rintro ⟨l, h1, h2, h⟩
      rw [hj] at h
      by_cases hmk : m + 1 < k
      · have := hinj l (by omega) (m + 1) hmk h
        omega
      · rw [show m + 1 = k by omega, hk] at h
        have := hinj l (by omega) 0 hk0 h
        omega
    refine ⟨hj, ?_, by simpa using hsize, ?_, ?_⟩
    · rw [hoff r.j hjlt hfresh, hj, ← Function.iterate_succ_apply' (Spec.Bwt.slot L)]
    · intro x hx hl
      by_cases hxj : x = r.j
      · subst hxj
        rw [Array.getElem!_set!_self _ _ _ (by omega), hi, hj, Function.iterate_succ_apply',
          next_slot L _ (iterate_slot_lt L p hp m)]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hxj)]
        obtain ⟨l, h1, h2, h⟩ := hl
        refine hon x hx ⟨l, h1, ?_, h⟩
        by_contra hc
        rw [show l = m + 1 by omega] at h
        exact hxj (by rw [hj, h])
    · intro x hx hl
      have hxj : x ≠ r.j := by
        intro h
        exact hl ⟨m + 1, by omega, Nat.le_refl _, by rw [h, hj]⟩
      rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hxj)]
      refine hoff x hx fun ⟨l, h1, h2, h⟩ => hl ⟨l, h1, by omega, h⟩

/-- **The reversal loop ends, after at most `nblock` passes** (`decompress.c:545-551`): there is
a pass count `k`, `1 ≤ k ≤ nblock`, after which `i == origPtr` for the first time, and `revLoop`
with `nblock` passes of fuel stops there. It is the length of `origPtr`'s cycle:
`T^k origPtr = origPtr`. -/
theorem reversal_ends (L : List UInt8) (p : Nat) (hp : p < L.length) :
    let start := revStart (tVector L (cumArr L)) p
    ∃ k, 0 < k ∧ k ≤ L.length ∧ (Spec.Bwt.slot L)^[k] p = p ∧
      (revPasses start k).i = p ∧ (∀ m, 0 < m → m < k → (revPasses start m).i ≠ p) ∧
      revLoop p L.length start = revPasses start k := by
  intro start
  obtain ⟨k, hk0, hkn, hk, hinj⟩ := cycle_exists L p hp
  have hi : ∀ m ≤ k, (revPasses start m).i = (Spec.Bwt.slot L)^[m] p :=
    fun m hm => (revPasses_inv L p hp k hk0 hk hinj m hm).1
  have hne : ∀ m, 0 < m → m < k → (revPasses start m).i ≠ p := by
    intro m hm0 hmk h
    rw [hi m (by omega)] at h
    have := hinj m hmk 0 hk0 h
    omega
  have hlast : (revPasses start k).i = p := by rw [hi k (Nat.le_refl _), hk]
  have hloop : ∀ d m fuel, m + (d + 1) = k → d + 1 ≤ fuel →
      revLoop p fuel (revPasses start m) = revPasses start k := by
    intro d
    induction d with
    | zero =>
      intro m fuel hm hf
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have e : revPass (revPasses start m) = revPasses start k := by
        rw [← hm]
        rfl
      simp only [revLoop, e, hlast, ↓reduceIte]
    | succ d ih =>
      intro m fuel hm hf
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have e : revPass (revPasses start m) = revPasses start (m + 1) := rfl
      have h := hne (m + 1) (by omega) (by omega)
      simp only [revLoop, e, h, ↓reduceIte]
      exact ih (m + 1) fuel (by omega) (by omega)
  refine ⟨k, hk0, hkn, hk, hlast, hne, ?_⟩
  exact hloop (k - 1) 0 L.length (by omega) (by omega)

/-- **The links small mode leaves**: on `origPtr`'s cycle the inverse of `T`, elsewhere `T`. -/
theorem smallLinks_get (L : List UInt8) (p : Nat) (hp : p < L.length) (x : Nat)
    (hx : x < L.length) :
    (OnCycle L p x → (smallLinks L p (cumArr L))[x]! = Spec.Bwt.next L x) ∧
    (¬ OnCycle L p x → (smallLinks L p (cumArr L))[x]! = Spec.Bwt.slot L x) := by
  obtain ⟨k, hk0, -, hk, hinj⟩ := cycle_exists L p hp
  obtain ⟨k', hk0', -, hk', -, hne, hloop⟩ := reversal_ends L p hp
  -- the two cycle lengths agree
  have hkk : k' = k := by
    have hinv := fun m hm => (revPasses_inv L p hp k hk0 hk hinj m hm).1
    rcases Nat.lt_trichotomy k' k with h | h | h
    · have := hinj k' h 0 hk0 hk'
      omega
    · exact h
    · exact absurd (by rw [hinv k (Nat.le_refl _), hk]) (hne k hk0 h)
  subst hkk
  obtain ⟨-, -, -, hon, hoff⟩ := revPasses_inv L p hp k' hk0 hk hinj k' (Nat.le_refl _)
  unfold smallLinks
  rw [hloop]
  constructor
  · rintro ⟨m, hm⟩
    refine hon x hx ?_
    have hmod : (Spec.Bwt.slot L)^[m % k'] p = x := by
      rw [← hm]
      exact Function.IsPeriodicPt.iterate_mod_apply hk m
    by_cases h0 : m % k' = 0
    · refine ⟨k', hk0, Nat.le_refl _, ?_⟩
      rw [h0] at hmod
      rw [hk]
      exact hmod
    · exact ⟨m % k', by omega, Nat.le_of_lt (Nat.mod_lt _ hk0), hmod⟩
  · intro h
    exact hoff x hx fun ⟨l, _, _, hl⟩ => h ⟨l, hl⟩

theorem smallLinks_size (L : List UInt8) (p : Nat) (hp : p < L.length) :
    (smallLinks L p (cumArr L)).size = L.length := by
  obtain ⟨k, hk0, -, hk, hinj⟩ := cycle_exists L p hp
  obtain ⟨k', -, -, -, -, hne, hloop⟩ := reversal_ends L p hp
  have hkk : k' ≤ k := by
    have hinv := (revPasses_inv L p hp k hk0 hk hinj k (Nat.le_refl _)).1
    by_contra h
    exact hne k hk0 (by omega) (by rw [hinv, hk])
  unfold smallLinks
  rw [hloop]
  exact (revPasses_inv L p hp k hk0 hk hinj k' hkk).2.2.1

/-- Every link is below `nblock`, on `origPtr`'s cycle or off it. -/
theorem smallLinks_lt (L : List UInt8) (p : Nat) (hp : p < L.length) (x : Nat)
    (hx : x < L.length) : (smallLinks L p (cumArr L))[x]! < L.length := by
  have h := smallLinks_get L p hp x hx
  by_cases hc : OnCycle L p x
  · rw [h.1 hc]
    exact next_lt L (by omega) x
  · rw [h.2 hc]
    exact slot_lt L x hx

end Bzip2.Bridge.Fn.BZ2_decompress

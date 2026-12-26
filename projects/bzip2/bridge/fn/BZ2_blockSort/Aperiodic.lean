import Bzip2.Proofs.Bwt
import Bzip2.Proofs.Bwt.Forward
import Bzip2.Proofs.Compress.Exact
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# A block that is its own root has distinct rotations

`Bwt.rootSize b` tries the periods `n / p` for the prime factors `p` of the size `n` of `b`. If it
returns `n`, none of them is a period (`no_period_of_rootSize`). A block that is its own rotation by
some `k`, `0 < k < n`, is its own rotation by `gcd k n`, hence by a multiple of it of the form
`n / p`. So the rotations of `b` are distinct (`rotation_injective`), and only one row of the sorted
rotations holds `b` (`isOrigPtr_unique`): every valid `origPtr` is the Oracle's.

This is about the Oracle and the Spec only, and belongs in `proofs/Bzip2/Proofs/Bwt/`.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Oracle.Compress.Bwt
open Bzip2.Proofs.Bwt.Loops
open Bzip2.Spec.Bwt (rotation sortedRotations IsOrigPtr)

/-- What the loops of `rootSize` keep beside a root `d` and the rest `m` of the size: as long as
`d` is the whole size, each prime factor of the size is still in `m`, or was tried and the block
does not have its period. The prime factors of `m` are `q` or more. -/
structure Tried (b : ByteArray) (d m q : Nat) : Prop where
  d_pos : 0 < d
  d_le : d ≤ b.size
  m_pos : 0 < m
  m_dvd : m ∣ b.size
  tried : d = b.size → ∀ p, p.Prime → p ∣ b.size → p ∣ m ∨ hasPeriod b (b.size / p) = false
  least : ∀ p, p.Prime → p ∣ m → q ≤ p

/-- The candidate `q` is prime when it divides the rest. -/
theorem Tried.prime {b : ByteArray} {d m q : Nat} (h : Tried b d m q) (hq : 2 ≤ q)
    (hqm : q ∣ m) : q.Prime := by
  have h1 := h.least q.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd q).trans hqm)
  have h2 : q.minFac = q := le_antisymm (Nat.minFac_le (by omega)) h1
  exact h2 ▸ Nat.minFac_prime (by omega)

/-- One division of the rest by `q`. -/
theorem Tried.step {b : ByteArray} {d m q : Nat} (h : Tried b d m q) (hq : 2 ≤ q) (hqm : q ∣ m)
    {d' : Nat} (hd : 0 < d') (hd' : d' = d ∧ (d = b.size → hasPeriod b (b.size / q) = false) ∨
      d' < d) : Tried b d' (m / q) q := by
  have hp := h.prime hq hqm
  have hle := h.d_le
  refine ⟨hd, by omega, Nat.div_pos (Nat.le_of_dvd h.m_pos hqm) (by omega),
    (Nat.div_dvd_of_dvd hqm).trans h.m_dvd, fun e p pp hpn => ?_, fun p pp hpm =>
      h.least p pp (hpm.trans (Nat.div_dvd_of_dvd hqm))⟩
  obtain ⟨rfl, hno⟩ : d' = d ∧ (d = b.size → hasPeriod b (b.size / q) = false) := by
    rcases hd' with h1 | h1
    · exact h1
    · omega
  rcases h.tried e p pp hpn with h1 | h1
  · rw [← Nat.div_mul_cancel hqm] at h1
    rcases pp.dvd_mul.1 h1 with h2 | h2
    · exact .inl h2
    · rw [(Nat.prime_dvd_prime_iff_eq pp hp).1 h2]
      exact .inr (hno e)
  · exact .inr h1

/-- **A block that is its own root has no period `n / p`** for a prime factor `p` of its size. -/
theorem no_period_of_rootSize (b : ByteArray) (hn : 0 < b.size) (hr : rootSize b = b.size)
    (p : Nat) (pp : p.Prime) (hpn : p ∣ b.size) : hasPeriod b (b.size / p) = false := by
  unfold rootSize at hr
  simp only [Id.run_bind] at hr
  generalize hX : (forIn (m := Id) Lean.Loop.mk (b.size, b.size, 2) _) = X at hr
  have hXinv : ∃ q, Tried b X.run.1 X.run.2.1 q ∧ X.run.2.1 < q * q := by
    rw [← hX]
    refine while_inv (β := Nat × Nat × Nat) _ (fun s => Tried b s.1 s.2.1 s.2.2 ∧ 2 ≤ s.2.2)
      (fun s => b.size + 1 - s.2.2) (fun s => ∃ q, Tried b s.1 s.2.1 q ∧ s.2.1 < q * q)
      ?step _ ?start
    case start =>
      exact ⟨⟨hn, le_refl _, hn, dvd_refl _, fun _ p _ h => .inl h, fun p pp _ => pp.two_le⟩,
        le_refl 2⟩
    rintro ⟨d, m, q⟩ ⟨hI, hq⟩
    simp only at hI hq ⊢
    have hmn : m ≤ b.size := Nat.le_of_dvd hn hI.m_dvd
    by_cases hqm : q * q ≤ m
    · rw [ite_eq_left hqm]
      have hqq : q ≤ q * q := Nat.le_mul_self q
      -- once `q` no longer divides the rest, its prime factors are above `q`
      have next : ∀ {d m : Nat}, Tried b d m q → ¬ q ∣ m → Tried b d m (q + 1) := by
        intro d m h hnd
        refine ⟨h.d_pos, h.d_le, h.m_pos, h.m_dvd, h.tried, fun p pp hpm => ?_⟩
        have := h.least p pp hpm
        rcases Nat.lt_or_ge q p with h1 | h1
        · exact h1
        · obtain rfl : p = q := by omega
          exact absurd hpm hnd
      by_cases hmq : (m % q == 0) = true
      · rw [ite_eq_left hmq]
        generalize hY : (forIn (m := Id) Lean.Loop.mk (d, m) _) = Y
        have hYinv : Tried b Y.run.1 Y.run.2 (q + 1) := by
          rw [← hY]
          refine while_inv (β := Nat × Nat) _ (fun s => Tried b s.1 s.2 q) (fun s => s.2)
            (fun s => Tried b s.1 s.2 (q + 1)) ?_ _ hI
          rintro ⟨d', m'⟩ hI'
          simp only at hI' ⊢
          by_cases hmq' : (m' % q == 0) = true
          · rw [ite_eq_left hmq']
            have hqm' : q ∣ m' := Nat.dvd_of_mod_eq_zero (by simpa using hmq')
            have hlt : m' / q < m' := Nat.div_lt_self hI'.m_pos (by omega)
            by_cases hb : (d' % q == 0 && hasPeriod b (d' / q)) = true
            · rw [ite_eq_left hb]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              have hqd : q ∣ d' := Nat.dvd_of_mod_eq_zero hb.1
              exact ⟨hI'.step hq hqm' (Nat.div_pos (Nat.le_of_dvd hI'.d_pos hqd) (by omega))
                (.inr (Nat.div_lt_self hI'.d_pos (by omega))), hlt⟩
            · rw [ite_eq_right hb]
              refine ⟨hI'.step hq hqm' hI'.d_pos (.inl ⟨rfl, fun e => ?_⟩), hlt⟩
              have h0 : d' % q = 0 := by
                rw [e]; exact Nat.mod_eq_zero_of_dvd (hqm'.trans hI'.m_dvd)
              rw [h0] at hb
              rw [← e]
              simpa using hb
          · rw [ite_eq_right hmq']
            exact next hI' (fun h => hmq' (by simpa using Nat.mod_eq_zero_of_dvd h))
        simp only [Id.run_bind, Id.run_pure]
        exact ⟨⟨hYinv, by omega⟩, by omega⟩
      · rw [ite_eq_right hmq]
        simp only [Id.run_pure]
        exact ⟨⟨next hI (fun h => hmq (by simpa using Nat.mod_eq_zero_of_dvd h)), by omega⟩,
          by omega⟩
    · rw [ite_eq_right hqm]
      exact ⟨q, hI, by simpa using hqm⟩
  obtain ⟨q, hI, hlt⟩ := hXinv
  have hdp := hI.d_pos
  have hdl := hI.d_le
  generalize X.run.1 = d at *
  generalize X.run.2.1 = m at *
  by_cases hb : (decide (m > 1) && hasPeriod b (d / m)) = true
  · rw [ite_eq_left hb] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have : d / m < d := Nat.div_lt_self hdp hb.1
    have hr' : d / m = b.size := hr
    omega
  · rw [ite_eq_right hb] at hr
    obtain rfl : d = b.size := hr
    rcases hI.tried rfl p pp hpn with h1 | h1
    · -- the rest is below `q * q` and has no factor below `q`, so it is `p`
      have hmp : m = p := by
        obtain ⟨c, hc⟩ := h1
        by_contra hne
        have hc1 : c ≠ 1 := by rintro rfl; omega
        have h2 := hI.least p pp ⟨c, hc⟩
        have h3 := hI.least c.minFac (Nat.minFac_prime hc1)
          ((Nat.minFac_dvd c).trans ⟨p, by rw [hc, Nat.mul_comm]⟩)
        have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; have := hI.m_pos; omega)
        have h4 := Nat.minFac_le hc0
        have := Nat.mul_le_mul h2 (h3.trans h4)
        omega
      subst hmp
      simpa [pp.one_lt] using hb
    · exact h1

/-- A list that is its own rotation by `k` is its own rotation by every multiple of `k`. -/
theorem rotate_mul {l : List UInt8} {k : Nat} (h : l.rotate k = l) (t : Nat) :
    l.rotate (t * k) = l := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← List.rotate_rotate, ih, h]

/-- A block that is its own rotation by `d` has the period `d`. -/
theorem hasPeriod_of_rotate (b : ByteArray) (d : Nat) (hd : d ≤ b.size)
    (h : b.data.toList.rotate d = b.data.toList) : hasPeriod b d = true := by
  have hl : b.data.toList.length = b.size := by simp
  rw [List.rotate_eq_drop_append_take (by omega)] at h
  have h1 := congrArg (List.take (b.size - d)) h
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h1
  unfold hasPeriod
  rw [beq_iff_eq]
  apply ByteArray.ext
  apply Array.toList_inj.1
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.take_of_length_le (by simp), h1]
  simp

/-- **The rotations of a block that is its own root are distinct.** -/
theorem rotation_injective (b : ByteArray) (hr : rootSize b = b.size) {i j : Nat}
    (hi : i < b.size) (hj : j < b.size)
    (h : rotation b.data.toList i = rotation b.data.toList j) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · exact this hi hj h h1
    · exact h1
    · exact (this hj hi h.symm h1).symm
  exfalso
  have hl : b.data.toList.length = b.size := by simp
  have hk : b.data.toList.rotate (j - i) = b.data.toList := by
    have h1 : (b.data.toList.rotate (j - i)).rotate i = b.data.toList.rotate i := by
      rw [List.rotate_rotate, show j - i + i = j by omega]; exact h.symm
    exact List.rotate_injective i h1
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (j - i) b.size := ⟨_, rfl⟩
  have hgk : g ∣ j - i := hg ▸ Nat.gcd_dvd_left _ _
  have hgn : g ∣ b.size := hg ▸ Nat.gcd_dvd_right _ _
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgk (by omega)
  have hgl : g ≤ j - i := Nat.le_of_dvd (by omega) hgk
  have hrg : b.data.toList.rotate g = b.data.toList := by
    obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_gcd (n := j - i) (k := b.size) (by rw [← hg]; omega)
    rw [← hg] at ht
    rw [← ht, ← hl, List.rotate_mod, Nat.mul_comm]
    exact rotate_mul hk t
  obtain ⟨c, hc⟩ := hgn
  have hc1 : c ≠ 1 := by rintro rfl; omega
  obtain ⟨p, pp, c', hc'⟩ := Nat.exists_prime_and_dvd hc1
  have hdiv : b.size / p = c' * g := by
    rw [hc, hc', show g * (p * c') = c' * g * p by ring]
    exact Nat.mul_div_cancel _ pp.pos
  have := no_period_of_rootSize b (by omega) hr p pp ⟨g * c', by rw [hc, hc']; ring⟩
  rw [hasPeriod_of_rotate b _ (Nat.div_le_self _ _) (by rw [hdiv]; exact rotate_mul hrg c')] at this
  exact absurd this (by decide)

/-- **One row only**: such a block is in one row of its sorted rotations. -/
theorem isOrigPtr_unique (b : ByteArray) (hr : rootSize b = b.size) {t u : Nat}
    (ht : IsOrigPtr b.data.toList t) (hu : IsOrigPtr b.data.toList u) : t = u := by
  have hnd : (sortedRotations b.data.toList).Nodup := by
    rw [(Bzip2.Proofs.Bwt.Rotations.sortedRotations_perm _).nodup_iff]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    exact rotation_injective b hr (by simpa using hi) (by simpa using hj) h
  have hlt : t < (sortedRotations b.data.toList).length := by
    rw [Bzip2.Proofs.Bwt.Rotations.length_sortedRotations]; exact ht.1
  exact (hnd.getElem?_inj hlt).1 (ht.2.trans hu.2.symm)

end Bzip2.Bridge.Fn.BZ2_blockSort

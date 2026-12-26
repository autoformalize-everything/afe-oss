import fn.mainSort.BucketsShell
import fn.mainSort.BucketsSmall
import fn.mainQSort3.Oracle

/-!
# The main bucket loop: the budget `mainQSort3` leaves is an `Int32`

`quick_budget`: from a budget that is not negative, the Oracle's `quickSort` leaves one of at least
`-2 ^ 31`, on every block of at most 900000 bytes and for all quadrant values. `mainQSort3` needs
this for its `(*budget)--` (`blocksort.c:465`); `step1_run` takes it as `QuickBudget`.

A comparison costs at most `(nblock + 8) / 8 + 1`, an insertion at most `reach` comparisons
(`PInv.steps`), together `cost`. The sort looks at the budget after every third insertion of a
pass (`blocksort.c:552`), but not after the one or two insertions a pass may end with. So at most
two insertions of the pass before and three of this one come between two looks, and the budget is
never below `-5 * cost`, which is above `-2 ^ 31`. `mainQSort3` returns after the first Shell sort
that leaves a negative budget (`blocksort.c:652`), so each starts from one that is not negative.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Quick (total total_append total_single)
open Bzip2.Bridge.Fn.mainSimpleSort (InWin insFrom insFrom_eq insFrom_end shifted inserted
  gapFrom gapFrom_eq gaps_pos insFrom_le simpleSort_eq_passFrom simpleSort_small)
open Bzip2.Bridge.Fn.mainQSort3 (RInv ROk Range loopOut loopOut_empty loopOut_leaf loopOut_split
  stack_cases weight_pos next_inv simpleSort_win quickSort_eq sz)
open private simpleSort quickSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-- The most one insertion takes from the budget. -/
def cost (n : Nat) : Int := (reach : Int) * (((n : Int) + 8) / 8 + 1)

theorem cost_le {n : Nat} (hn : n ≤ 900000) : 0 ≤ cost n ∧ 5 * cost n ≤ 2 ^ 31 := by
  unfold cost reach
  omega

section
variable (block : ByteArray) (quadrant : Array Nat) (n d : Nat)

/-- The order of a sort from the depth `d`. -/
abbrev keyD (x : Nat) : List Nat := key block quadrant n (x + d)

/-- One insertion: the pass goes on, and the budget falls by at most `cost`. -/
theorem insert_step {q0 q : Array Nat} {lo hi h i : Nat} (hh : 0 < h) (hi0 : lo + h ≤ i)
    (hi1 : i ≤ hi) (hsz : hi < q0.size) (hN : Near (keyD block quadrant n d) lo hi h q0)
    (hP : PInv (keyD block quadrant n d) q0 lo h i q) (B : Int) :
    PInv (keyD block quadrant n d) q0 lo h (i + 1) (inserted block quadrant n lo h d i q B) ∧
      B - cost n ≤ (shifted block quadrant n lo h d i q B).2.1 := by
  obtain ⟨c, m, h1, h2, rfl⟩ := chain_of hh (show lo ≤ i by omega)
  have hm : 1 ≤ m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    omega
  have hqs : c + m * h < q.size := by rw [hP.size]; omega
  obtain ⟨u, e1, hM, hB⟩ := shift_spec block quadrant n d (v := q[c + m * h]!) h1 h2 m q B hm hqs
  have hs := hP.steps h1 h2 hi1 hN hM
  refine ⟨?_, ?_⟩
  · have := PInv.next h1 h2 hP hqs hM
    rwa [← e1] at this
  · refine Int.le_trans ?_ hB
    unfold cost
    have := Int.mul_le_mul_of_nonneg_right (show ((m - u + 1 : Nat) : Int) ≤ (reach : Int) by
      exact_mod_cast hs) (show 0 ≤ ((n : Int) + 8) / 8 + 1 by omega)
    omega

/-- The insertions of a pass from the place `i`, `g` of them after the last look at the budget. `e`
is 2 if the pass has not looked at it yet and began with a negative one, else 0. -/
theorem insFrom_budget {q0 : Array Nat} {lo hi h : Nat} (hh : 0 < h) (hsz : hi < q0.size)
    (hN : Near (keyD block quadrant n d) lo hi h q0) (hn : n ≤ 900000) :
    ∀ (c i : Nat) (q : Array Nat) (B : Int), hi + 1 - i = c → lo + h ≤ i → i ≤ hi + 1 →
      PInv (keyD block quadrant n d) q0 lo h i q →
      ((-(((i - (lo + h)) % 3 : Nat) : Int) * cost n ≤ B) ∨
        (i < lo + h + 3 ∧ lo + h + 3 ≤ hi + 1 ∧
          -((2 + (i - (lo + h)) % 3 : Nat) : Int) * cost n ≤ B)) →
      ((insFrom block quadrant n lo hi h d i q B).1 = none →
        PInv (keyD block quadrant n d) q0 lo h (hi + 1)
          (insFrom block quadrant n lo hi h d i q B).2.1 ∧
        -(2 * cost n) ≤ (insFrom block quadrant n lo hi h d i q B).2.2) ∧
      -(5 * cost n) ≤ (insFrom block quadrant n lo hi h d i q B).2.2 := by
  obtain ⟨hc0, hc5⟩ := cost_le hn
  intro c
  induction c with
  | zero =>
    intro i q B hc hlo hhi hP hB
    obtain rfl : i = hi + 1 := by omega
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega)]
    have h2 : -(2 * cost n) ≤ B := by
      rcases hB with hB | ⟨h1, h2, -⟩
      · have hg : (hi + 1 - (lo + h)) % 3 < 3 := Nat.mod_lt _ (by omega)
        generalize (hi + 1 - (lo + h)) % 3 = g at *
        interval_cases g <;> push_cast at hB <;> omega
      · omega
    exact ⟨fun _ => ⟨hP, h2⟩, by dsimp only; omega⟩
  | succ c ih =>
    intro i q B hc hlo hhi hP hB
    obtain ⟨hP', hB'⟩ := insert_step block quadrant n d hh hlo (show i ≤ hi by omega) hsz hN hP B
    rw [insFrom_eq _ _ _ _ _ _ _ _ (by omega)]
    generalize (shifted block quadrant n lo h d i q B).2.1 = B' at hB' ⊢
    generalize inserted block quadrant n lo h d i q B = q' at hP' ⊢
    have hmod : (i + 1 - (lo + h)) % 3 =
        if (i - (lo + h)) % 3 = 2 then 0 else (i - (lo + h)) % 3 + 1 := by
      split_ifs <;> omega
    have hg : (i - (lo + h)) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hB5 : -(5 * cost n) ≤ B' := by
      generalize (i - (lo + h)) % 3 = g at *
      rcases hB with hB | ⟨-, -, hB⟩ <;> interval_cases g <;> push_cast at hB <;> omega
    split_ifs with hstop
    · exact ⟨fun h => absurd h (by simp), hB5⟩
    · refine ih (i + 1) q' B' (by omega) (by omega) (by omega) hP' ?_
      rw [hmod]
      by_cases hg2 : (i - (lo + h)) % 3 = 2
      · rw [ite_eq_left hg2]
        have : ¬ B' < 0 := fun h => hstop ⟨hg2, h⟩
        exact Or.inl (by push_cast; omega)
      · rw [ite_eq_right hg2]
        rcases hB with hB | ⟨h1, h2, hB⟩
        · refine Or.inl ?_
          generalize (i - (lo + h)) % 3 = g at *
          interval_cases g <;> push_cast at hB ⊢ <;> omega
        · refine Or.inr ⟨by omega, h2, ?_⟩
          generalize (i - (lo + h)) % 3 = g at *
          interval_cases g <;> push_cast at hB ⊢ <;> omega

theorem gaps_facts : ∀ k, k < 13 → gaps[k]! + 3 ≤ gaps[k + 1]! ∧
    (k ≤ 4 → gaps[k]! ≤ 121 ∧ gaps[k + 1]! = 3 * gaps[k]! + 1 ∧
      gaps[k + 2]! = 9 * gaps[k]! + 4 ∧ gaps[k + 2]! ≤ 1093) ∧
    (5 ≤ k → 364 ≤ gaps[k]!) := by
  decide

/-- The passes: before the pass with the gap `gaps[hp - 1]` the map is sorted with the two gaps
before it, if the sort used them. -/
theorem passFrom_budget {lo hi : Nat} (hn : n ≤ 900000) (hlen : hi + 1 ≤ lo + 900000) :
    ∀ (hp : Nat) (q : Array Nat) (B : Int), hp ≤ 13 → hi < q.size →
      (∀ k, k < hp → gaps[k]! < hi + 1 - lo) →
      (gaps[hp]! < hi + 1 - lo → KSorted (keyD block quadrant n d) lo hi gaps[hp]! q) →
      (hp ≤ 12 → gaps[hp + 1]! < hi + 1 - lo →
        KSorted (keyD block quadrant n d) lo hi gaps[hp + 1]! q) →
      (0 ≤ B ∨ (gaps[hp]! < hi + 1 - lo ∧ -(2 * cost n) ≤ B)) →
      -(5 * cost n) ≤ (mainSimpleSort.passFrom block quadrant n lo hi d hp q B).2 := by
  obtain ⟨hc0, hc5⟩ := cost_le hn
  intro hp
  induction hp with
  | zero =>
    intro q B _ _ _ _ _ hB
    unfold mainSimpleSort.passFrom
    dsimp only
    omega
  | succ hp ih =>
    intro q B hhp hsz hgap hs1 hs2 hB
    obtain ⟨f1, f2, f3⟩ := gaps_facts hp (by omega)
    have hh : 0 < gaps[hp]! := gaps_pos hp (by omega)
    have hgh := hgap hp (by omega)
    have hN : Near (keyD block quadrant n d) lo hi gaps[hp]! q := by
      by_cases h4 : hp ≤ 4
      · obtain ⟨a1, a2, a3, a4⟩ := f2 h4
        by_cases hbig : gaps[hp + 2]! < hi + 1 - lo
        · refine near_of_sorted a1 ?_ ?_
          · rw [← a2]; exact hs1 (by omega)
          · rw [← a3]; exact hs2 (by omega) hbig
        · refine near_of_short ?_
          have := Nat.mul_le_mul_left reach (show 1 ≤ gaps[hp]! from hh)
          unfold reach at *
          omega
      · refine near_of_short ?_
        have := Nat.mul_le_mul_left reach (f3 (by omega))
        unfold reach at *
        omega
    have key := insFrom_budget block quadrant n d hh hsz hN hn _ (lo + gaps[hp]!) q B rfl le_rfl
      (by omega) (PInv.init _ q lo _) (by
        rw [Nat.sub_self]
        rcases hB with hB | ⟨h1, hB⟩
        · exact Or.inl (by simpa using hB)
        · exact Or.inr ⟨by omega, by omega, by simpa using hB⟩)
    have hsome := (insFrom_le block quadrant n lo hi d (gaps_pos hp (by omega)) _
      (lo + gaps[hp]!) q B rfl le_rfl).2
    unfold mainSimpleSort.passFrom
    dsimp only
    generalize insFrom block quadrant n lo hi gaps[hp]! d (lo + gaps[hp]!) q B = r at key hsome ⊢
    obtain ⟨x, q', B'⟩ := r
    dsimp only at key hsome ⊢
    cases x with
    | some v =>
      dsimp only
      rw [hsome v rfl]
      exact key.2
    | none =>
      obtain ⟨hP, hB2⟩ := key.1 rfl
      dsimp only
      exact ih q' B' (by omega) (by rw [hP.size]; exact hsz) (fun k hk => hgap k (by omega))
        (fun _ => hP.done hh) (fun _ h1 => hP.keeps hh (hs1 h1)) (Or.inr ⟨hgh, hB2⟩)

/-- The gaps that the search passes are below the number of places. -/
theorem gapFrom_facts {size : Nat} (hsize : size ≤ 900000) : ∀ (c hp : Nat), 13 - hp = c →
    hp ≤ 13 → (∀ k, k < hp → gaps[k]! < size) →
    gapFrom size hp ≤ 13 ∧ (∀ k, k < gapFrom size hp → gaps[k]! < size) ∧
      ¬ gaps[gapFrom size hp]! < size := by
  intro c
  induction c with
  | zero =>
    intro hp hc hhp hk
    obtain rfl : hp = 13 := by omega
    have h13 : ¬ gaps[13]! < size := by
      rw [Shell.gaps_last]; omega
    rw [gapFrom_eq, ite_eq_right h13]
    exact ⟨hhp, hk, h13⟩
  | succ c ih =>
    intro hp hc hhp hk
    rw [gapFrom_eq]
    split_ifs with h1
    · refine ih (hp + 1) (by omega) (by omega) fun k hk' => ?_
      by_cases he : k = hp
      · rw [he]; exact h1
      · exact hk k (by omega)
    · exact ⟨hhp, hk, h1⟩

/-- **One Shell sort**, from a budget that is not negative. -/
theorem simple_budget (hn : n ≤ 900000) (p : Array Nat) (B lo hi : Int) (h0 : 0 ≤ lo)
    (hs : hi < p.size) (hlen : hi - lo + 1 ≤ 900000) (hB : 0 ≤ B) :
    -(5 * cost n) ≤ (simpleSort p block quadrant n lo hi d B).2 := by
  obtain ⟨hc0, hc5⟩ := cost_le hn
  by_cases hsmall : hi - lo + 1 < 2
  · rw [simpleSort_small _ _ _ _ _ _ _ _ hsmall]
    dsimp only
    omega
  · obtain ⟨lo, rfl⟩ : ∃ a : Nat, lo = a := ⟨lo.toNat, by omega⟩
    obtain ⟨hi, rfl⟩ : ∃ a : Nat, hi = a := ⟨hi.toNat, by omega⟩
    rw [simpleSort_eq_passFrom _ _ _ _ _ _ _ _ (by omega)]
    obtain ⟨g1, g2, g3⟩ := gapFrom_facts (size := hi - lo + 1) (by omega) _ 0 rfl (by omega)
      (fun k hk => absurd hk (Nat.not_lt_zero k))
    have e : hi + 1 - lo = hi - lo + 1 := by omega
    refine passFrom_budget block quadrant n d hn (by omega) _ p B g1 (by omega)
      (fun k hk => by rw [e]; exact g2 k hk) (fun h => absurd h (by rw [e]; exact g3))
      (fun h12 h => ?_) (Or.inl hB)
    have := (gaps_facts _ (show gapFrom (hi - lo + 1) 0 < 13 by omega)).1
    omega

/-- The loop of `mainQSort3`, from a budget that is not negative. -/
theorem loopOut_budget (hn : n ≤ 900000) {p : Array Nat} {loSt hiSt : Nat} (hsz : hiSt < p.size)
    (hp : p.size ≤ 900000) :
    ∀ (t : Nat) (q : Array Nat) (B : Int) (st : Array Range), total st.toList = t →
      RInv p n loSt hiSt q st → 0 ≤ B →
      -(5 * cost n) ≤ (loopOut block quadrant n q B st).2 := by
  obtain ⟨hc0, hc5⟩ := cost_le hn
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro q B st ht h hB
    rcases stack_cases st with rfl | ⟨st, lo, hi, d, rfl⟩
    · rw [loopOut_empty]
      dsimp only
      omega
    · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := h.top
      dsimp only at a1 a2 a3 a4
      have hqs := h.win.size
      by_cases hl : hi - lo < 20 ∨ 14 < d
      · have h1 := simple_budget block quadrant n d hn q B lo hi (by omega) (by omega) (by omega) hB
        rw [loopOut_leaf _ _ _ _ _ _ _ _ _ hl]
        split_ifs with hneg
        · exact h1
        · refine ih _ ?_ _ _ st rfl (h.pop.set
            (simpleSort_win block quadrant n q B lo hi d a1 a3 (by omega) h.win)) (by omega)
          have := weight_pos h.top.1
          rw [← ht, Array.toList_push, total_append, total_single]
          omega
      · rw [loopOut_split _ _ _ _ _ _ _ _ _ hl]
        obtain ⟨n1, n2⟩ := next_inv block h hsz hl
        exact ih _ (by omega) _ _ _ rfl n1 hB

end

/-- **The budget `mainQSort3` leaves is an `Int32`** when it is called with one that is not
negative: `QuickBudget` holds for every block of at most 900000 bytes. -/
theorem quick_budget {w : ByteArray} (hn : w.size ≤ 900000) : QuickBudget w := by
  intro q p lo hi b _ hp hlo hhi hag hb
  obtain ⟨-, hc5⟩ := cost_le hn
  rw [quickSort_eq]
  have hR : RInv p w.size lo hi p #[((lo : Int), (hi : Int), 2)] := by
    have e : (#[((lo : Int), (hi : Int), 2)] : Array Range) =
      (#[] : Array Range).push (lo, hi, 2) := rfl
    rw [e]
    refine RInv.push
      ⟨⟨rfl, fun i h1 h2 => hag.1 i h1 (by omega)⟩, fun j hj => absurd hj (by simp),
        fun j hj => absurd hj (by simp), by simp⟩
      ⟨le_rfl, by dsimp only; omega, le_rfl, by dsimp only; omega⟩ ?_ (by simp)
    simp only [List.size_toArray, List.length_nil, Nat.pow_zero, Nat.mul_one]
    refine Nat.pow_le_pow_left ?_ 2
    unfold sz
    dsimp only
    omega
  have := loopOut_budget (Model.extend w) q w.size hn hhi (by omega) _ p b _ rfl hR hb
  omega

end Bzip2.Bridge.Fn.mainSort

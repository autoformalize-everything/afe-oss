import fn.mainSimpleSort.Oracle
import Mathlib.Data.Nat.Count
import Mathlib.Data.List.Lex

/-!
# The main bucket loop: how far one insertion of the Shell sort goes

`mainSort` hands `mainQSort3` a budget that is not negative, and the budget left must be an
`Int32`. The Shell sort looks at the budget only after three insertions (`blocksort.c:552`), so
this needs a bound on the comparisons of one insertion. This module has it:

* `gt_iff`: `mainGtU` compares, in lexicographic order, two lists that each depend on one of its
  places only (`key`), so it is a linear order whatever the quadrant values are;
* `shift_spec`: what the loop of an insertion does to the places it passes, and what it costs;
* `PInv`: what a pass with the gap `h` keeps: the places done are sorted with the gap `h`, and
  below every value there are as many places of a chain as before the pass;
* `PInv.keeps`: a pass keeps the array sorted with every gap it was sorted with (Knuth, The Art of
  Computer Programming, vol. 3, 5.2.1, theorem K), by the counts (`sorted_of_counts`);
* `near_of_sorted`: so before the pass with the gap `h`, an entry is in order with every entry
  `27 h + 9` or more gaps before it, because each multiple of `h` from `9 h (3 h + 1)` on is a sum
  of the two gaps before, `3 h + 1` and `9 h + 4`;
* `PInv.steps`: one insertion makes at most `reach` comparisons if entries `reach` gaps apart are in
  order.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Proofs.Compress.MainSort.ShellModel
open Bzip2.Proofs.Compress.MainSort.Gt (wrapped verdict)
open Bzip2.Bridge.Fn.mainGtU (pro12 pro12_step pro12_last gt_eq_pro12 rnd rnd_step rnd_last
  verdict_eq_rnd roundsFrom gt_budget)
open Bzip2.Bridge.Fn.mainSimpleSort (shiftLoop_eq)
open private simpleSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-! ## The order of `mainGtU` -/

section
variable (block : ByteArray) (quadrant : Array Nat) (n : Nat)

/-- What a round compares from its `(8 - r)`-th place on, then `tl`. -/
def key8 (i : Nat) : Nat → List Nat → List Nat
  | 0, tl => tl
  | r + 1, tl => (block.get! (i + (7 - r))).toNat :: quadrant[i + (7 - r)]! :: key8 i r tl

/-- What `c` rounds compare from the place `i` on. -/
def keyRounds : Nat → Nat → List Nat
  | 0, _ => []
  | c + 1, i => key8 block quadrant i 8 (keyRounds c (wrapped n (i + 8)))

/-- The first twelve bytes from the `(12 - r)`-th on, then `tl`. -/
def key12 (a : Nat) : Nat → List Nat → List Nat
  | 0, tl => tl
  | r + 1, tl => (block.get! (a + (11 - r))).toNat :: key12 a r tl

/-- All that `mainGtU` compares of the rotation at `a`. -/
def key (a : Nat) : List Nat :=
  key12 block a 12 (keyRounds block quadrant n ((n + 8) / 8 + 1) (a + 12))

theorem rnd_key (c i j : Nat) (k B : Int)
    (hend : (rnd block quadrant n i j k B 8).1 = true ↔
      keyRounds block quadrant n c (wrapped n (j + 8)) <
        keyRounds block quadrant n c (wrapped n (i + 8))) :
    ∀ r, r ≤ 8 → ((rnd block quadrant n i j k B (8 - r)).1 = true ↔
      key8 block quadrant j r (keyRounds block quadrant n c (wrapped n (j + 8))) <
        key8 block quadrant i r (keyRounds block quadrant n c (wrapped n (i + 8)))) := by
  intro r
  induction r with
  | zero => exact fun _ => hend
  | succ r ih =>
    intro hr
    rw [rnd_step block quadrant n i j k B _ (by omega), show 8 - (r + 1) = 7 - r by omega,
      show 7 - r + 1 = 8 - r by omega]
    unfold key8
    rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff]
    have := ih (by omega)
    split_ifs with h1 h2
    · simp only [decide_eq_true_eq]
      omega
    · simp only [decide_eq_true_eq]
      omega
    · rw [this]
      have h1' := not_not.mp h1
      have h2' := not_not.mp h2
      constructor
      · exact fun h => Or.inr ⟨h1'.symm, Or.inr ⟨h2'.symm, h⟩⟩
      · rintro (h | ⟨-, h | ⟨-, h⟩⟩)
        · omega
        · omega
        · exact h

theorem verdict_key : ∀ (c : Nat) (k B : Int) (i j : Nat), 0 ≤ k → k / 8 = c →
    ((verdict (roundsFrom block quadrant n (none, i, j, k, B))).1 = true ↔
      keyRounds block quadrant n (c + 1) j < keyRounds block quadrant n (c + 1) i) := by
  intro c
  induction c with
  | zero =>
    intro k B i j hk0 hk
    rw [verdict_eq_rnd]
    refine rnd_key block quadrant n 0 i j k B ?_ 8 le_rfl
    rw [rnd_last, ite_eq_left (by omega)]
    simp [keyRounds]
  | succ c ih =>
    intro k B i j hk0 hk
    rw [verdict_eq_rnd]
    refine rnd_key block quadrant n (c + 1) i j k B ?_ 8 le_rfl
    rw [rnd_last, ite_eq_right (by omega)]
    exact ih (k - 8) (B - 1) _ _ (by omega) (by omega)

/-- **`mainGtU` compares the keys**, whatever the quadrant values are. -/
theorem gt_iff (a b : Nat) (B : Int) : (gt block quadrant n a b B).1 = true ↔
    key block quadrant n b < key block quadrant n a := by
  rw [gt_eq_pro12]
  suffices ∀ r, r ≤ 12 → ((pro12 block quadrant n a b B (12 - r)).1 = true ↔
      key12 block b r (keyRounds block quadrant n ((n + 8) / 8 + 1) (b + 12)) <
        key12 block a r (keyRounds block quadrant n ((n + 8) / 8 + 1) (a + 12))) from
    this 12 le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    rw [show 12 - 0 = 12 from rfl, pro12_last]
    exact verdict_key block quadrant n _ _ _ _ _ (by omega) (by omega)
  | succ r ih =>
    intro hr
    rw [pro12_step block quadrant n a b B _ (by omega), show 12 - (r + 1) = 11 - r by omega,
      show 11 - r + 1 = 12 - r by omega]
    unfold key12
    rw [List.cons_lt_cons_iff]
    have := ih (by omega)
    split_ifs with h1
    · simp only [decide_eq_true_eq]
      omega
    · rw [this]
      have h1' := not_not.mp h1
      constructor
      · exact fun h => Or.inr ⟨h1'.symm, h⟩
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact h

end

/-! ## Counts -/

section
variable {p p' : Nat → Prop} [DecidablePred p] [DecidablePred p']

theorem count_from {u : Nat} : ∀ m, (∀ t, u ≤ t → t < m → ¬ p t) → Nat.count p m ≤ u := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    by_cases hum : u ≤ m
    · rw [Nat.count_succ, ite_eq_right (h m hum (by omega))]
      exact ih fun t h1 h2 => h t h1 (by omega)
    · exact Nat.le_trans (Nat.count_le _) (by omega)

theorem count_upto {s : Nat} : ∀ m, s ≤ m → (∀ t, t < s → p t) → s ≤ Nat.count p m := by
  intro m
  induction m with
  | zero => intro h _; omega
  | succ m ih =>
    intro hs h
    rw [Nat.count_succ]
    by_cases hsm : s ≤ m
    · exact Nat.le_trans (ih hsm h) (by omega)
    · have hall : m ≤ Nat.count p m := by
        have : ∀ k, k ≤ m → k ≤ Nat.count p k := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ k ihk =>
            intro hk
            rw [Nat.count_succ, ite_eq_left (h k (by omega))]
            have := ihk (by omega)
            omega
        exact this m le_rfl
      rw [ite_eq_left (h m (by omega))]
      omega

theorem count_congr' : ∀ m, (∀ t, t < m → (p t ↔ p' t)) → Nat.count p m = Nat.count p' m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Nat.count_succ, Nat.count_succ, ih fun t ht => h t (by omega)]
    simp only [h m (by omega)]

/-- Moving an entry down the chain changes no count. -/
theorem count_rot {u : Nat} : ∀ m, u ≤ m → (∀ t, t < u → (p' t ↔ p t)) → (p' u ↔ p m) →
    (∀ t, u ≤ t → t < m → (p' (t + 1) ↔ p t)) → Nat.count p' (m + 1) = Nat.count p (m + 1) := by
  intro m hum h1 h2 h3
  have key : ∀ s, u + s ≤ m →
      Nat.count p' (u + s + 1) = Nat.count p (u + s) + if p m then 1 else 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [Nat.count_succ, Nat.add_zero, count_congr' u h1]
      simp only [h2]
    | succ s ih =>
      intro hs
      rw [show u + (s + 1) + 1 = (u + s + 1) + 1 by omega, Nat.count_succ, ih (by omega),
        show u + (s + 1) = u + s + 1 by omega, Nat.count_succ (p := p)]
      simp only [h3 (u + s) (by omega) (by omega)]
      omega
  have := key (m - u) (by omega)
  rw [show u + (m - u) = m by omega] at this
  rw [this, Nat.count_succ (p := p)]

end

/-- Two chains `f` and `g`, with every `f t` at most `g (t + e)`; sorting both keeps this. -/
theorem sorted_of_counts {α : Type*} [LinearOrder α] {f g f' g' : Nat → α} {m m' e r : Nat}
    (hm : m' ≤ m + e)
    (cf : ∀ z, Nat.count (fun t => f' t ≤ z) m = Nat.count (fun t => f t ≤ z) m)
    (cg : ∀ z, Nat.count (fun t => g' t ≤ z) m' = Nat.count (fun t => g t ≤ z) m')
    (sf : ∀ a b, a ≤ b → b < m → f' a ≤ f' b) (sg : ∀ a b, a ≤ b → b < m' → g' a ≤ g' b)
    (hfg : ∀ t, t + e < m' → f t ≤ g (t + e)) (hr : r + e < m') : f' r ≤ g' (r + e) := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have h1 : r + e + 1 ≤ Nat.count (fun t => g' t ≤ g' (r + e)) m' :=
    count_upto m' (by omega) fun t ht => sg t (r + e) (by omega) hr
  rw [cg] at h1
  have h2 : ∀ M, M ≤ m' → Nat.count (fun t => g t ≤ g' (r + e)) M ≤
      e + Nat.count (fun t => f t ≤ g' (r + e)) (M - e) := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      by_cases he : M < e
      · exact Nat.le_trans (Nat.count_le _) (by omega)
      · obtain ⟨t, rfl⟩ : ∃ t, M = t + e := ⟨M - e, by omega⟩
        have := ih (by omega)
        rw [show t + e + 1 - e = t + 1 by omega, Nat.count_succ, Nat.count_succ]
        rw [show t + e - e = t by omega] at this
        have himp : g (t + e) ≤ g' (r + e) → f t ≤ g' (r + e) := (hfg t (by omega)).trans
        by_cases hg : g (t + e) ≤ g' (r + e)
        · rw [ite_eq_left hg, ite_eq_left (himp hg)]
          omega
        · rw [ite_eq_right hg]
          omega
  have h3 := h2 m' le_rfl
  have h4 := Nat.count_monotone (fun t => f t ≤ g' (r + e)) (show m' - e ≤ m by omega)
  rw [← cf] at h4
  have h5 : Nat.count (fun t => f' t ≤ g' (r + e)) m ≤ r :=
    count_from m fun t h1 h2 => not_le.mpr (lt_of_lt_of_le hlt (sf r t h1 h2))
  omega

/-! ## Chains of places `h` apart -/

theorem chain_inj {lo h c c' t t' : Nat} (h1 : lo ≤ c) (h2 : c < lo + h) (h3 : lo ≤ c')
    (h4 : c' < lo + h) (he : c + t * h = c' + t' * h) : c = c' ∧ t = t' := by
  have hh : 0 < h := by omega
  have e : ((c - lo) + t * h) / h = ((c' - lo) + t' * h) / h := by
    congr 1
    omega
  rw [Nat.add_mul_div_right _ _ hh, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)] at e
  have : t = t' := by omega
  subst this
  exact ⟨by omega, rfl⟩

theorem chain_of {lo h x : Nat} (hh : 0 < h) (hx : lo ≤ x) :
    ∃ c t, lo ≤ c ∧ c < lo + h ∧ x = c + t * h := by
  refine ⟨lo + (x - lo) % h, (x - lo) / h, by omega, by have := Nat.mod_lt (x - lo) hh; omega, ?_⟩
  have := Nat.mod_add_div' (x - lo) h
  omega

/-! ## One insertion -/

section
variable {α : Type*} [LinearOrder α]

/-- What the loop of the insertion of `v` leaves, which started at the place `c + m * h` of the
map `q` and stopped at `c + u * h`: the entries it passed are above `v` and one gap further up,
and the entry before the place is not above `v`. -/
structure Moved (K : Nat → α) (q : Array Nat) (v c h m u : Nat) (q' : Array Nat) : Prop where
  u_le : u ≤ m
  size : q'.size = q.size
  low : ∀ t, t + 1 = u → K q[c + t * h]! ≤ K v
  high : ∀ t, u ≤ t → t < m → K v < K q[c + t * h]!
  moved : ∀ t, u ≤ t → t < m → q'[c + (t + 1) * h]! = q[c + t * h]!
  other : ∀ x, (∀ t, u ≤ t → t < m → x ≠ c + (t + 1) * h) → q'[x]! = q[x]!

theorem shift_spec (block : ByteArray) (quadrant : Array Nat) (n d : Nat) {lo h c v : Nat}
    (hc1 : lo ≤ c) (hc2 : c < lo + h) : ∀ (m : Nat) (q : Array Nat) (B : Int), 1 ≤ m →
      c + m * h < q.size →
      ∃ u, (shiftLoop block quadrant n lo h d v (q, B, c + m * h)).2.2 = c + u * h ∧
        Moved (fun x => key block quadrant n (x + d)) q v c h m u
          (shiftLoop block quadrant n lo h d v (q, B, c + m * h)).1 ∧
        B - ((m - u + 1 : Nat) : Int) * (((n : Int) + 8) / 8 + 1) ≤
          (shiftLoop block quadrant n lo h d v (q, B, c + m * h)).2.1 := by
  intro m
  induction m with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro q B _ hsz
    have hh : 0 < h := by omega
    have e : c + (m + 1) * h - h = c + m * h := by
      rw [Nat.succ_mul]; omega
    have hcost := (gt_budget block quadrant n (q[c + m * h]! + d) (v + d) B).1
    have hiff := gt_iff block quadrant n (q[c + m * h]! + d) (v + d) B
    rw [shiftLoop_eq, e]
    generalize gt block quadrant n (q[c + m * h]! + d) (v + d) B = g at hcost hiff ⊢
    obtain ⟨g1, B1⟩ := g
    dsimp only at hcost hiff ⊢
    generalize hC : ((n : Int) + 8) / 8 + 1 = C at hcost ih ⊢
    have hC0 : 0 ≤ C := by omega
    by_cases hg : g1 = true
    · have hgt := hiff.1 hg
      rw [ite_eq_left hg]
      have hne : ∀ t, t ≤ m → c + (m + 1) * h ≠ c + t * h := by
        intro t ht hee
        have := (chain_inj hc1 hc2 hc1 hc2 hee).2
        omega
      have hget : ∀ x, x ≠ c + (m + 1) * h →
          (q.set! (c + (m + 1) * h) q[c + m * h]!)[x]! = q[x]! := by
        intro x hx
        rw [Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!,
          ite_eq_right (fun hh => hx hh.1.symm)]
      have hget' : (q.set! (c + (m + 1) * h) q[c + m * h]!)[c + (m + 1) * h]! = q[c + m * h]! := by
        rw [Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!, ite_eq_left ⟨rfl, hsz⟩]
      by_cases hm0 : m = 0
      · subst hm0
        rw [ite_eq_left (by simp; omega)]
        refine ⟨0, rfl, ⟨by omega, by simp, fun t ht => by omega, fun t _ ht => ?_,
          fun t _ ht => ?_, fun x hx => hget x (hx 0 (by omega) (by omega))⟩, ?_⟩
        · obtain rfl : t = 0 := by omega
          exact hgt
        · obtain rfl : t = 0 := by omega
          exact hget'
        · dsimp only
          push_cast
          omega
      · rw [ite_eq_right (by
          have : 1 * h ≤ m * h := Nat.mul_le_mul_right h (by omega)
          omega)]
        have hmh : c + m * h < c + (m + 1) * h := by rw [Nat.succ_mul]; omega
        obtain ⟨u, h1, h2, h3⟩ := ih (q.set! (c + (m + 1) * h) q[c + m * h]!) B1 (by omega)
          (by simp; omega)
        have hum := h2.u_le
        refine ⟨u, h1, ⟨by omega, by rw [h2.size]; simp, fun t ht => ?_, fun t ht1 ht2 => ?_,
          fun t ht1 ht2 => ?_, fun x hx => ?_⟩, ?_⟩
        · have := h2.low t ht
          rwa [hget _ (hne t (by omega)).symm] at this
        · by_cases htm : t = m
          · subst htm; exact hgt
          · have := h2.high t ht1 (by omega)
            rwa [hget _ (hne t (by omega)).symm] at this
        · by_cases htm : t = m
          · subst htm
            rw [h2.other _ fun s _ hs => hne (s + 1) (by omega), hget']
          · rw [h2.moved t ht1 (by omega), hget _ (hne t (by omega)).symm]
        · rw [h2.other x fun s hs1 hs2 => hx s hs1 (by omega), hget x (hx m hum (by omega))]
        · refine Int.le_trans ?_ h3
          rw [show m + 1 - u + 1 = (m - u + 1) + 1 by omega]
          generalize m - u + 1 = s
          push_cast
          rw [Int.add_mul]
          omega
    · rw [ite_eq_right hg]
      refine ⟨m + 1, rfl, ⟨le_rfl, rfl, fun t ht => ?_, fun t h1 h2 => by omega,
        fun t h1 h2 => by omega, fun x _ => rfl⟩, ?_⟩
      · obtain rfl : t = m := by omega
        exact not_lt.mp fun hlt => hg (hiff.2 hlt)
      · dsimp only
        rw [Nat.sub_self]
        push_cast
        omega

/-! ## A pass -/

/-- What the pass with the gap `h` over the places from `lo` on keeps at its place `i`: `q0` is
the map before the pass. -/
structure PInv (K : Nat → α) (q0 : Array Nat) (lo h i : Nat) (q : Array Nat) : Prop where
  size : q.size = q0.size
  rest : ∀ x, i ≤ x → q[x]! = q0[x]!
  sorted : ∀ c t, lo ≤ c → c < lo + h → c + (t + 1) * h < i →
    K q[c + t * h]! ≤ K q[c + (t + 1) * h]!
  cnt : ∀ c m z, lo ≤ c → c < lo + h → i ≤ c + m * h →
    Nat.count (fun t => K q[c + t * h]! ≤ z) m = Nat.count (fun t => K q0[c + t * h]! ≤ z) m

theorem PInv.init (K : Nat → α) (q0 : Array Nat) (lo h : Nat) : PInv K q0 lo h (lo + h) q0 := by
  refine ⟨rfl, fun _ _ => rfl, fun c t h1 h2 h3 => ?_, fun _ _ _ _ _ _ => rfl⟩
  rw [Nat.succ_mul] at h3
  omega

/-- One insertion, at the place `c + m * h`. -/
theorem PInv.next {K : Nat → α} {q0 q q' : Array Nat} {lo h c m u : Nat} (hc1 : lo ≤ c)
    (hc2 : c < lo + h) (hP : PInv K q0 lo h (c + m * h) q) (hsz : c + m * h < q.size)
    (hM : Moved K q q[c + m * h]! c h m u q') :
    PInv K q0 lo h (c + m * h + 1) (q'.set! (c + u * h) q[c + m * h]!) := by
  have hum := hM.u_le
  have hh : 0 < h := by omega
  have hmul : ∀ {a b : Nat}, a ≤ b → a * h ≤ b * h := fun h' => Nat.mul_le_mul_right h h'
  have hu : c + u * h < q'.size := by
    have := hmul hum
    rw [hM.size]; omega
  have hinj : ∀ {t t' : Nat}, c + t * h = c + t' * h → t = t' := fun e =>
    (chain_inj hc1 hc2 hc1 hc2 e).2
  -- the entries of the new map
  have g1 : (q'.set! (c + u * h) q[c + m * h]!)[c + u * h]! = q[c + m * h]! := by
    rw [Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!, ite_eq_left ⟨rfl, hu⟩]
  have g2 : ∀ t, u ≤ t → t < m →
      (q'.set! (c + u * h) q[c + m * h]!)[c + (t + 1) * h]! = q[c + t * h]! := by
    intro t h1 h2
    rw [Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!,
      ite_eq_right (fun e => by have := hinj e.1; omega), hM.moved t h1 h2]
  have g3 : ∀ x, (∀ t, u ≤ t → t ≤ m → x ≠ c + t * h) →
      (q'.set! (c + u * h) q[c + m * h]!)[x]! = q[x]! := by
    intro x hx
    rw [Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!,
      ite_eq_right (fun e => hx u le_rfl hum e.1.symm),
      hM.other x fun t h1 h2 => hx (t + 1) (by omega) (by omega)]
  have g4 : ∀ t, t < u → (q'.set! (c + u * h) q[c + m * h]!)[c + t * h]! = q[c + t * h]! :=
    fun t ht => g3 _ fun s h1 _ e => by have := hinj e; omega
  have g5 : ∀ c' t, lo ≤ c' → c' < lo + h → c' ≠ c →
      (q'.set! (c + u * h) q[c + m * h]!)[c' + t * h]! = q[c' + t * h]! :=
    fun c' t h1 h2 hne => g3 _ fun s _ _ e => hne (chain_inj h1 h2 hc1 hc2 e).1
  have g6 : ∀ x, c + m * h < x → (q'.set! (c + u * h) q[c + m * h]!)[x]! = q[x]! :=
    fun x hx => g3 x fun t _ h2 e => by have := hmul h2; omega
  have hrs : (q'.set! (c + u * h) q[c + m * h]!).size = q0.size := by
    rw [← hP.size, ← hM.size]; simp
  have hlow := hM.low
  have hhigh := hM.high
  have hinv : ∀ {a b : Nat}, a * h ≤ b * h → a ≤ b := fun h' => Nat.le_of_mul_le_mul_right h' hh
  clear hM hu
  generalize q'.set! (c + u * h) q[c + m * h]! = r at *
  refine ⟨hrs, fun x hx => ?_, fun c' t h1 h2 h3 => ?_, fun c' M z h1 h2 h3 => ?_⟩
  · rw [g6 x (by omega), hP.rest x (by omega)]
  · by_cases hcc : c' = c
    · subst hcc
      have htm : t + 1 ≤ m := hinv (by omega)
      have hlt : c' + t * h < c' + (t + 1) * h := by rw [Nat.succ_mul]; omega
      by_cases h4 : t + 1 < u
      · rw [g4 t (by omega), g4 (t + 1) h4]
        exact hP.sorted c' t h1 h2 (by
          have : (t + 1 + 1) * h ≤ m * h := hmul (by omega)
          rw [Nat.succ_mul] at this
          omega)
      · by_cases h5 : t + 1 = u
        · subst h5
          rw [g4 t (by omega), g1]
          exact hlow t rfl
        · rw [g2 t (by omega) (by omega)]
          by_cases h6 : t = u
          · subst h6
            rw [g1]
            exact le_of_lt (hhigh t le_rfl (by omega))
          · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            rw [g2 s (by omega) (by omega)]
            exact hP.sorted c' s h1 h2 (by
              have : (s + 1 + 1) * h ≤ m * h := hmul (by omega)
              omega)
    · rw [g5 c' t h1 h2 hcc, g5 c' (t + 1) h1 h2 hcc]
      refine hP.sorted c' t h1 h2 ?_
      have : c' + (t + 1) * h ≠ c + m * h := fun e => hcc (chain_inj h1 h2 hc1 hc2 e).1
      omega
  · by_cases hcc : c' = c
    · subst hcc
      have hMm : m + 1 ≤ M := by
        by_contra hlt
        have := hmul (show M ≤ m by omega)
        omega
      obtain ⟨s, rfl⟩ : ∃ s, M = m + 1 + s := ⟨M - (m + 1), by omega⟩
      clear h3 hMm
      induction s with
      | zero =>
        rw [Nat.add_zero, ← hP.cnt c' (m + 1) z h1 h2 (by rw [Nat.succ_mul]; omega)]
        refine count_rot (u := u) m hum (fun t ht => ?_) ?_ (fun t ht1 ht2 => ?_)
        · rw [g4 t ht]
        · rw [g1]
        · rw [g2 t ht1 ht2]
      | succ s ih =>
        have e : r[c' + (m + 1 + s) * h]! = q0[c' + (m + 1 + s) * h]! := by
          have h7 : (m + 1) * h ≤ (m + 1 + s) * h := hmul (by omega)
          rw [Nat.succ_mul] at h7
          rw [g6 _ (by omega), hP.rest _ (by omega)]
        rw [← Nat.add_assoc, Nat.count_succ, Nat.count_succ, ih, e]
    · rw [← hP.cnt c' M z h1 h2 (by omega)]
      refine count_congr' M fun t _ => ?_
      rw [g5 c' t h1 h2 hcc]

/-- `q` is sorted with the gap `k`: entries `k` apart in `lo .. hi` are in order. -/
def KSorted (K : Nat → α) (lo hi k : Nat) (q : Array Nat) : Prop :=
  ∀ x, lo ≤ x → x + k ≤ hi → K q[x]! ≤ K q[x + k]!

theorem KSorted.mul {K : Nat → α} {lo hi k : Nat} {q : Array Nat} (h : KSorted K lo hi k q) :
    ∀ a x, lo ≤ x → x + a * k ≤ hi → K q[x]! ≤ K q[x + a * k]! := by
  intro a
  induction a with
  | zero => intro x _ _; simp
  | succ a ih =>
    intro x h1 h2
    rw [Nat.succ_mul] at h2 ⊢
    rw [← Nat.add_assoc]
    exact (ih x h1 (by omega)).trans (h (x + a * k) (by omega) (by omega))

theorem PInv.chain {K : Nat → α} {q0 q : Array Nat} {lo h i : Nat} (hP : PInv K q0 lo h i q)
    {c : Nat} (h1 : lo ≤ c) (h2 : c < lo + h) : ∀ b a, a ≤ b → c + b * h < i →
    K q[c + a * h]! ≤ K q[c + b * h]! := by
  intro b
  induction b with
  | zero =>
    intro a ha _
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    intro a ha hb
    by_cases he : a = b + 1
    · rw [he]
    · have : b * h ≤ (b + 1) * h := Nat.mul_le_mul_right h (by omega)
      exact (ih a (by omega) (by omega)).trans (hP.sorted c b h1 h2 hb)

/-- After the pass with the gap `h` the map is sorted with it. -/
theorem PInv.done {K : Nat → α} {q0 q : Array Nat} {lo hi h : Nat} (hh : 0 < h)
    (hP : PInv K q0 lo h (hi + 1) q) : KSorted K lo hi h q := by
  intro x h1 h2
  obtain ⟨c, t, h3, h4, rfl⟩ := chain_of hh h1
  have := hP.sorted c t h3 h4 (by rw [Nat.succ_mul]; omega)
  rwa [Nat.succ_mul, ← Nat.add_assoc] at this

/-- **A pass keeps the map sorted with a gap `k` it was sorted with.** -/
theorem PInv.keeps {K : Nat → α} {q0 q : Array Nat} {lo hi h k : Nat} (hh : 0 < h)
    (hP : PInv K q0 lo h (hi + 1) q) (hk : KSorted K lo hi k q0) : KSorted K lo hi k q := by
  intro x h1 h2
  obtain ⟨c, r, h3, h4, hx⟩ := chain_of hh h1
  obtain ⟨c', s, h5, h6, hy⟩ := chain_of hh (show lo ≤ x + k by omega)
  -- the number of places of a chain
  have hlen : ∀ c, lo ≤ c → c < lo + h → ∃ m, hi + 1 ≤ c + m * h ∧
      ∀ t, t < m → c + t * h ≤ hi := by
    intro c _ _
    refine ⟨(hi + h - c) / h, ?_, fun t ht => ?_⟩
    · have := Nat.lt_div_mul_add (a := hi + h - c) hh
      omega
    · have h7 : (t + 1) * h ≤ (hi + h - c) / h * h := Nat.mul_le_mul_right h ht
      have h8 := Nat.div_mul_le_self (hi + h - c) h
      rw [Nat.succ_mul] at h7
      by_cases hc : c ≤ hi + h
      · omega
      · omega
  obtain ⟨m, m1, m2⟩ := hlen c h3 h4
  obtain ⟨m', m1', m2'⟩ := hlen c' h5 h6
  have hinv : ∀ {a b : Nat}, a * h < b * h → a < b := fun h' => Nat.lt_of_mul_lt_mul_right h'
  have hrs : r ≤ s := by
    by_contra hlt
    have h7 : (s + 1) * h ≤ r * h := Nat.mul_le_mul_right h (by omega)
    rw [Nat.succ_mul] at h7
    omega
  obtain ⟨e, rfl⟩ : ∃ e, s = r + e := ⟨s - r, by omega⟩
  have hce : c + k = c' + e * h := by
    rw [Nat.add_mul] at hy
    omega
  have hshift : ∀ t, c' + (t + e) * h = c + t * h + k := by
    intro t
    rw [Nat.add_mul]
    omega
  have hmm : m' ≤ m + e := by
    by_contra hlt
    have h7 := m2' (m + e) (by omega)
    rw [hshift] at h7
    omega
  have hr : r + e < m' := by
    refine hinv ?_
    omega
  have key := sorted_of_counts (f := fun t => K q0[c + t * h]!) (g := fun t => K q0[c' + t * h]!)
    (f' := fun t => K q[c + t * h]!) (g' := fun t => K q[c' + t * h]!) hmm
    (fun z => hP.cnt c m z h3 h4 m1) (fun z => hP.cnt c' m' z h5 h6 m1')
    (fun a b hab hb => hP.chain h3 h4 b a hab (by have := m2 b hb; omega))
    (fun a b hab hb => hP.chain h5 h6 b a hab (by have := m2' b hb; omega))
    (fun t ht => by
      have h7 := m2' (t + e) ht
      show K q0[c + t * h]! ≤ K q0[c' + (t + e) * h]!
      rw [hshift] at h7 ⊢
      exact hk _ (by omega) h7) hr
  rw [hx]
  rwa [hshift] at key

/-! ## How far an insertion goes -/

/-- The bound on the comparisons of one insertion. -/
def reach : Nat := 3276

/-- Entries of a chain that are `reach` gaps or more apart are in order. -/
def Near (K : Nat → α) (lo hi h : Nat) (q : Array Nat) : Prop :=
  ∀ x s, lo ≤ x → x + s * h ≤ hi → reach ≤ s → K q[x]! ≤ K q[x + s * h]!

/-- A map sorted with the two gaps before `h`. -/
theorem near_of_sorted {K : Nat → α} {lo hi h : Nat} {q : Array Nat} (hh : h ≤ 121)
    (h1 : KSorted K lo hi (3 * h + 1) q) (h2 : KSorted K lo hi (9 * h + 4) q) :
    Near K lo hi h q := by
  intro x s hx hs hr
  unfold reach at hr
  have hM : 9 * h * (3 * h + 1) ≤ s * h := by
    rw [show 9 * h * (3 * h + 1) = (27 * h + 9) * h by ring]
    exact Nat.mul_le_mul_right h (by omega)
  generalize s * h = D at *
  have e := Nat.div_add_mod' D (3 * h + 1)
  have hmod := Nat.mod_lt D (show 0 < 3 * h + 1 by omega)
  have hq : 9 * h ≤ D / (3 * h + 1) := (Nat.le_div_iff_mul_le (by omega)).2 hM
  generalize D / (3 * h + 1) = a at *
  generalize D % (3 * h + 1) = b at *
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 * b := ⟨a - 3 * b, by omega⟩
  have e2 : D = a' * (3 * h + 1) + b * (9 * h + 4) := by rw [← e]; ring
  rw [e2, ← Nat.add_assoc] at hs ⊢
  exact (h1.mul a' x hx (by omega)).trans (h2.mul b _ (by omega) hs)

/-- A chain that is short. -/
theorem near_of_short {K : Nat → α} {lo hi h : Nat} {q : Array Nat} (hs : hi < lo + reach * h) :
    Near K lo hi h q := by
  intro x s hx h1 hr
  have := Nat.mul_le_mul_right h hr
  omega

/-- The insertion stops within `reach` comparisons. -/
theorem PInv.steps {K : Nat → α} {q0 q q' : Array Nat} {lo hi h c m u : Nat} (hc1 : lo ≤ c)
    (hc2 : c < lo + h) (hP : PInv K q0 lo h (c + m * h) q) (hhi : c + m * h ≤ hi)
    (hN : Near K lo hi h q0) (hM : Moved K q q[c + m * h]! c h m u q') : m - u + 1 ≤ reach := by
  have hum := hM.u_le
  by_contra hlt
  have h1 : Nat.count (fun t => K q[c + t * h]! ≤ K q[c + m * h]!) m ≤ u :=
    count_from m fun t h1 h2 => not_le.mpr (hM.high t h1 h2)
  rw [hP.cnt c m _ hc1 hc2 le_rfl, hP.rest _ le_rfl] at h1
  have h2 : u + 1 ≤ Nat.count (fun t => K q0[c + t * h]! ≤ K q0[c + m * h]!) m := by
    refine count_upto m (by unfold reach at hlt; omega) fun t ht => ?_
    have e : c + m * h = c + t * h + (m - t) * h := by
      rw [Nat.add_assoc, ← Nat.add_mul, show t + (m - t) = m by unfold reach at hlt; omega]
    have := hN (c + t * h) (m - t) (by omega) (by omega) (by omega)
    rwa [← e] at this
  omega

end

end Bzip2.Bridge.Fn.mainSort

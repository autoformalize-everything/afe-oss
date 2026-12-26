import Bzip2.Proofs.Compress.Fallback.Sort
import fn.fallbackQSort3.Oracle
import fn.fallbackSort.Phase1

/-!
# `fallbackSort`: the Oracle's loops, one step at a time

The Oracle's `FallbackSort.sort` is `Bzip2.Proofs.Compress.Fallback.Sort.sortM` (`sort_eq`): the
radix pass `radix`, then the rounds `outerStep`, each a fill of the classes `eclassOf` and a loop
over the groups `groups`. Here each of those loops gets the equation that the run of the lifted
code follows:

* `pos_eq_slot`, `radix_fmap`: the radix pass puts index `i` where `fallbackSort` puts it
  (`blocksort.c:236-241`);
* `headsOf_bit`: its bucket heads (`blocksort.c:245`);
* `eclassRun`, `eclassOf_eq_run`: the fill of the classes, place by place (`blocksort.c:266-271`);
* `gloop`, `gloop_step`, `gloop_skip`: the loop over the groups (`blocksort.c:273-306`). The C
  passes over a run of groups of one place in one scan, which `gloop_skip` matches;
* `oloop`, `oloop_step`: the loop over the rounds (`blocksort.c:261-313`).

`first_byte` is what the rebuilding of the block needs of the order (`blocksort.c:322-327`).
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Proofs.Compress.Fallback.Arrays (forIn_range_inv)
open Bzip2.Proofs.Compress.Fallback.Radix (radix headsOf headsOf_spec placeLoop placeLoop_spec
  prefixSums prefixSums_spec histogram histogram_spec keyOf keyOf_lt countLe countLt countEq slot
  countLe_eq countLt_succ countLt_zero)
open Bzip2.Proofs.Compress.Fallback.Eclass (eclassOf eclassStep eclassStep_eq)
open Bzip2.Proofs.Compress.Fallback.Groups (groupNext groupStep groupStep_eq groups)
open Bzip2.Proofs.Compress.Fallback.Marks (groupEnd groupEnd_spec)
open Bzip2.Proofs.Compress.Fallback.Sort (outerStep)
open Bzip2.Proofs.Bwt.Prefixes (pre pre_le_of_le)

/-! ## The radix pass -/

theorem cnt_eq_countEq {blk : Nat → BitVec 8} {w : ByteArray}
    (hb : ∀ j < w.size, blk j = (w.get! j).toBitVec) (c : Nat) :
    ∀ i ≤ w.size, cnt blk i c = countEq w c i := by
  intro i
  induction i with
  | zero => intro _; simp [cnt, countEq]
  | succ i ih =>
    intro hi
    have hk : (blk i).toNat = keyOf w i := by rw [hb i (by omega)]; rfl
    rw [cnt, Bzip2.Proofs.Compress.Fallback.Radix.countEq_succ, ih (by omega), hk]

theorem cum_eq_countLe {blk : Nat → BitVec 8} {w : ByteArray}
    (hb : ∀ j < w.size, blk j = (w.get! j).toBitVec) (c : Nat) :
    cum (cnt blk w.size) c = countLe w c := by
  induction c with
  | zero =>
    rw [cum, cnt_eq_countEq hb 0 _ (le_refl _), countLe_eq, countLt_zero, Nat.zero_add]
  | succ c ih =>
    rw [cum, ih, cnt_eq_countEq hb _ _ (le_refl _), countLe_eq w (c + 1), countLt_succ]

theorem pos_eq_slot {blk : Nat → BitVec 8} {w : ByteArray}
    (hb : ∀ j < w.size, blk j = (w.get! j).toBitVec) {i : Nat} (hi : i < w.size) :
    pos blk w.size i = slot w i := by
  have hk : (blk i).toNat = keyOf w i := by rw [hb i hi]; rfl
  unfold pos slot
  rw [hk, cum_eq_countLe hb, cnt_eq_countEq hb _ (i + 1) (by omega),
    Bzip2.Proofs.Compress.Fallback.Radix.countEq_succ, ite_eq_left rfl]
  omega

/-- The place loop of the radix pass, from the histogram of the block. -/
theorem radix_place (w : ByteArray) :
    (∀ c < 256, (placeLoop w (prefixSums (histogram w))).1[c]! = countLt w c) ∧
      (∀ x < w.size, (radix w).1[slot w x]! = x) ∧
      (radix w).2 = headsOf w.size (placeLoop w (prefixSums (histogram w))).1 := by
  obtain ⟨hh1, hh2⟩ := histogram_spec w
  obtain ⟨hp1, hp2⟩ := prefixSums_spec w _ hh1 hh2
  obtain ⟨-, -, hl3, hl4⟩ := placeLoop_spec w _ hp1 hp2
  exact ⟨hl3, hl4, rfl⟩

/-- `fmap[pos i] = i` for every `i` is the Oracle's rotation map after the radix pass. -/
theorem radix_fmap {blk : Nat → BitVec 8} {w : ByteArray}
    (hb : ∀ j < w.size, blk j = (w.get! j).toBitVec) {x : Nat} (hx : x < w.size) :
    ∃ i < w.size, pos blk w.size i = x ∧ (radix w).1[x]! = i := by
  obtain ⟨i, hi, rfl⟩ := pos_surj blk hx
  refine ⟨i, hi, rfl, ?_⟩
  rw [pos_eq_slot hb hi]
  exact (radix_place w).2.1 i hi

/-- Place `x` is a head after the radix pass when some bucket starts there. -/
theorem headsOf_bit {blk : Nat → BitVec 8} {w : ByteArray}
    (hb : ∀ j < w.size, blk j = (w.get! j).toBitVec) {x : Nat} (hx : x < w.size) :
    (radix w).2[x]! = true ↔
      ∃ c < 256, cum (cnt blk w.size) c - cnt blk w.size c = x := by
  obtain ⟨h1, -, h3⟩ := radix_place w
  have e : ∀ c < 256, cum (cnt blk w.size) c - cnt blk w.size c =
      (placeLoop w (prefixSums (histogram w))).1[c]! := by
    intro c hc
    rw [h1 c hc, cum_eq_countLe hb, cnt_eq_countEq hb _ _ (le_refl _), countLe_eq]
    omega
  rw [h3, (headsOf_spec _ _).2]
  constructor
  · rintro ⟨-, c, hc, h⟩
    exact ⟨c, hc, by rw [e c hc, h]⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨hx, c, hc, by rw [← e c hc, h]⟩

/-! ## The classes -/

/-- The classes and the start of the group after the places `0 .. i - 1`. -/
def eclassRun (N H : Nat) (heads : Array Bool) (p : Array Nat) : Nat → Array Nat × Nat
  | 0 => (Array.replicate N 0, 0)
  | i + 1 =>
    let s := eclassRun N H heads p i
    let start := if heads[i]! = true then i else s.2
    (s.1.set! ((p[i]! + N - H) % N) start, start)

theorem eclassOf_eq_run (N H : Nat) (heads : Array Bool) (p : Array Nat) :
    eclassOf N H heads p = (eclassRun N H heads p N).1 := by
  unfold eclassOf
  simp only [Id.run]
  have key := forIn_range_inv (eclassStep N H heads p) (fun i s => s = eclassRun N H heads p i) N
    (fun i s _ hs => ⟨eclassRun N H heads p (i + 1), by rw [eclassStep_eq, hs]; rfl, rfl⟩)
    (Array.replicate N 0, 0) rfl
  rw [key]

theorem eclassRun_size (N H : Nat) (heads : Array Bool) (p : Array Nat) :
    ∀ i, (eclassRun N H heads p i).1.size = N
  | 0 => by simp [eclassRun]
  | i + 1 => by simp [eclassRun, eclassRun_size N H heads p i]

theorem eclassRun_start (N H : Nat) (heads : Array Bool) (p : Array Nat) :
    ∀ i, (eclassRun N H heads p i).2 ≤ i - 1
  | 0 => le_refl _
  | i + 1 => by
    have := eclassRun_start N H heads p i
    simp only [eclassRun]
    split <;> omega

/-- Every class is a place of the block. -/
theorem eclassRun_lt (N H : Nat) (heads : Array Bool) (p : Array Nat) (hN : 0 < N) :
    ∀ i ≤ N, ∀ x < N, (eclassRun N H heads p i).1[x]! < N := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    simpa [eclassRun, hx] using hN
  | succ i ih =>
    intro hi x hx
    have := eclassRun_start N H heads p i
    simp only [eclassRun]
    rw [Bzip2.Proofs.Huffman.Loops.getElem!_set!]
    split
    · split <;> omega
    · exact ih (by omega) x hx

/-! ## The loop over the groups -/

/-- The loop over the groups from the state `s`: the rotation map, the heads of the next round,
the count of the places in groups of more than one place and the start of the next group. -/
def gloop (N : Nat) (heads : Array Bool) (E : Array Nat)
    (s : Array Nat × Array Bool × Nat × Nat) : Array Nat × Array Bool × Nat × Nat :=
  Id.run (forIn (m := Id) Lean.Loop.mk s fun _ s => groupStep N heads E s)

theorem groups_eq_gloop (N : Nat) (heads : Array Bool) (E p : Array Nat) :
    groups N heads E p = gloop N heads E (p, heads, 0, 0) := rfl

theorem gloop_step (N : Nat) (heads : Array Bool) (E : Array Nat)
    (s : Array Nat × Array Bool × Nat × Nat) :
    gloop N heads E s =
      if s.2.2.2 < N then gloop N heads E (groupNext N heads E s.1 s.2.1 s.2.2.1 s.2.2.2)
      else s := by
  unfold gloop
  rw [fallbackQSort3.loop_step, groupStep_eq]
  by_cases h : s.2.2.2 < N
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The group that starts at `lo` ends at `hi` if no place between is a head and `hi` is one, or
the end of the block. -/
theorem groupEnd_eq {N : Nat} {heads : Array Bool} {lo hi : Nat} (hlo : lo < N) (h1 : lo < hi)
    (h2 : hi ≤ N) (h3 : ∀ x, lo < x → x < hi → heads[x]! = false)
    (h4 : hi < N → heads[hi]! = true) : groupEnd N heads lo = hi := by
  obtain ⟨a1, a2, a3, a4⟩ := groupEnd_spec N heads lo hlo
  rcases Nat.lt_trichotomy (groupEnd N heads lo) hi with h | h | h
  · have := a4 (by omega)
    rw [h3 _ a1 h] at this
    cases this
  · exact h
  · have := a3 hi h1 h
    rw [h4 (by omega)] at this
    cases this

/-- Groups of one place are passed over: from a head at `lo`, with heads at every place to `l`
below `N`, or at every place below `N` for `l = N`. -/
theorem gloop_skip (N : Nat) (heads : Array Bool) (E p : Array Nat) (nh : Array Bool)
    (nd l : Nat) (hl : l ≤ N) :
    ∀ (n lo : Nat), l - lo = n → lo ≤ l → (∀ x, lo < x → x ≤ l → x < N → heads[x]! = true) →
      gloop N heads E (p, nh, nd, lo) = gloop N heads E (p, nh, nd, l) := by
  intro n
  induction n with
  | zero =>
    intro lo hn hlo _
    obtain rfl : lo = l := by omega
    rfl
  | succ n ih =>
    intro lo hn hlo h
    have hlt : lo < N := by omega
    have hg : groupEnd N heads lo = lo + 1 :=
      groupEnd_eq hlt (by omega) (by omega) (fun x h1 h2 => by omega)
        (fun h' => h (lo + 1) (by omega) (by omega) h')
    rw [gloop_step]
    simp only [hlt, ↓reduceIte]
    rw [show groupNext N heads E p nh nd lo = (p, nh, nd, lo + 1) by
      unfold groupNext; rw [hg]; simp]
    exact ih (lo + 1) (by omega) (by omega) (fun x h1 h2 h3 => h x (by omega) h2 h3)

/-! ## The loop over the rounds -/

/-- The loop over the rounds from the state `s`: the rotation map, the heads and `H`. -/
def oloop (N : Nat) (s : Array Nat × Array Bool × Nat) : Array Nat × Array Bool × Nat :=
  Id.run (forIn (m := Id) Lean.Loop.mk s fun _ s => outerStep N s)

theorem oloop_step (N : Nat) (p : Array Nat) (heads : Array Bool) (h : Nat) :
    oloop N (p, heads, h) =
      let r := Bzip2.Proofs.Compress.Fallback.Groups.round N h heads p
      if N < h * 2 ∨ r.2.2 = 0 then (r.1, r.2.1, h * 2) else oloop N (r.1, r.2.1, h * 2) := by
  unfold oloop
  rw [fallbackQSort3.loop_step]
  unfold outerStep
  dsimp only
  by_cases hc : (decide (h * 2 > N) ||
      (Bzip2.Proofs.Compress.Fallback.Groups.round N h heads p).2.2 == 0) = true
  · have hc' : N < h * 2 ∨ (Bzip2.Proofs.Compress.Fallback.Groups.round N h heads p).2.2 = 0 := by
      simpa using hc
    simp only [hc, hc', ↓reduceIte]
    rfl
  · have hc' : ¬ (N < h * 2 ∨
        (Bzip2.Proofs.Compress.Fallback.Groups.round N h heads p).2.2 = 0) := by
      simpa using hc
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The Oracle's sort is the radix pass and then the rounds from `H = 1`. -/
theorem sort_eq_oloop (w : ByteArray) (hw : w.size ≠ 0) :
    Bzip2.Oracle.Compress.FallbackSort.sort w =
      (oloop w.size ((radix w).1, (radix w).2, 1)).1 := by
  rw [Bzip2.Proofs.Compress.Fallback.Sort.sort_eq]
  unfold Bzip2.Proofs.Compress.Fallback.Sort.sortM oloop
  simp [hw]

/-! ## The order by the first byte -/

/-- The Oracle's rotation map is in the order of the rotations, the empty one included. -/
theorem final_sort (w : ByteArray) :
    Bzip2.Proofs.Compress.Fallback.Sort.Final w (Bzip2.Oracle.Compress.FallbackSort.sort w) := by
  rw [Bzip2.Proofs.Compress.Fallback.Sort.sort_eq]
  by_cases h : 0 < w.size
  · exact Bzip2.Proofs.Compress.Fallback.Sort.sortM_spec w h
  · have h0 : w.size = 0 := by omega
    have e : Bzip2.Proofs.Compress.Fallback.Sort.sortM w = #[] := by
      unfold Bzip2.Proofs.Compress.Fallback.Sort.sortM
      simp [h0]
    rw [e]
    exact ⟨h0.symm, ⟨fun r hr => by omega, fun r s hr => by omega⟩, fun r s _ hs => by omega⟩

/-- A rotation map in the order of the rotations lists the first bytes in order. -/
theorem first_byte {w : ByteArray} {p : Array Nat}
    (h : Bzip2.Proofs.Compress.Fallback.Sort.Final w p) {x y : Nat} (hxy : x ≤ y)
    (hy : y < w.size) : keyOf w p[x]! ≤ keyOf w p[y]! := by
  obtain ⟨-, hperm, hsorted⟩ := h
  have h1 := pre_le_of_le w (show 1 ≤ w.size by omega) _ _ (hsorted x y hxy hy)
  have ha : p[x]! < w.size := hperm.1 x (by omega)
  have hb : p[y]! < w.size := hperm.1 y hy
  rw [Bzip2.Proofs.Compress.Fallback.Radix.pre_one w _ ha,
    Bzip2.Proofs.Compress.Fallback.Radix.pre_one w _ hb,
    Bzip2.Proofs.Compress.Fallback.Radix.singleton_le_singleton] at h1
  exact h1

end Bzip2.Bridge.Fn.fallbackSort

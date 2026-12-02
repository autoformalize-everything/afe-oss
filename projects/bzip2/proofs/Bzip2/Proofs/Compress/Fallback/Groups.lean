import Bzip2.Proofs.Compress.Fallback.Marks

/-!
# A round of the fallback sort

A round of `fallbackSort` (`blocksort.c:261-313`) takes the rotation map `p` ordered by the first
`h` bytes of the rotations, with `heads` marking where those prefixes change, and orders it by
the first `h + h` bytes. It fills in the classes (`blocksort.c:266-271`,
`Bzip2.Proofs.Compress.Fallback.Eclass`), then goes through the groups of places with the same
prefix (`blocksort.c:273-306`): a group of one place stays; a longer one is counted in `nNotDone`,
sorted by the class and has the places where the class changes marked as heads of the next round
(`blocksort.c:296-304`). It then doubles `H` and stops when `H` is above `nblock` or no group
had more than one place (`blocksort.c:311-312`).

This module proves what a round does to the state (`round_spec`): `Good w (h + h)` of the new
rotation map and heads, and, when no group had more than one place, that the prefixes of the
first `h` bytes are all different. The rounds join in `Bzip2.Proofs.Compress.Fallback.Sort`.

* `groupNext` is what one iteration of the loop over the groups does (`blocksort.c:278-304`),
  `groupStep` the iteration, `groups` the loop and `round` a round; `Sort` shows by `rfl`
  that the oracle's code is these functions.
* `GroupInv` is the invariant of the loop over the groups: the places before `lo` are ordered by
  the first `h + h` bytes of their rotations, with the heads marked for the next round, and the
  places from `lo` on are as they were. `group_inv_update` carries it over one group: from the
  facts the sort of the group and its marking give, it follows that the places up to the end of
  the group are in order, because the prefixes of the groups before are smaller, and the class
  orders the prefixes of the rotation `h` bytes on (`E_le`, `E_eq_iff`).
-/

namespace Bzip2.Proofs.Compress.Fallback.Groups

open Bzip2.Proofs.Compress.Fallback.Arrays
open Bzip2.Proofs.Compress.Fallback.Radix
open Bzip2.Proofs.Compress.Fallback.Eclass
open Bzip2.Proofs.Compress.Fallback.Marks
open Bzip2.Proofs.Compress.Fallback.Quick (quickSort_spec)
open Bzip2.Proofs.Bwt.CountingSort
open Bzip2.Proofs.Bwt.Prefixes
open private quickSort from Bzip2.Oracle.Compress.FallbackSort

/-! ### The loop over the groups -/

/-- What the iteration of the loop over the groups does for the group that starts at `lo`
(`blocksort.c:278-304`): a group of more than one place is sorted by the class, counted, and has
the places where the class changes marked; the loop goes on after the group. -/
def groupNext (n : Nat) (heads : Array Bool) (E p : Array Nat) (nh : Array Bool) (nd lo : Nat) :
    Array Nat × Array Bool × Nat × Nat :=
  let hi := groupEnd n heads lo
  if hi - lo > 1 then
    let p1 := quickSort p E lo (hi - 1)
    (p1, markGroup E p1 lo hi nh, nd + hi - lo, hi)
  else (p, nh, nd, hi)

/-- One iteration of the loop over the groups, in the form of the oracle: the state is the
rotation map, the heads of the next round, the count of the places in groups of more than one
place and the start of the next group. -/
def groupStep (n : Nat) (heads : Array Bool) (E : Array Nat)
    (s : Array Nat × Array Bool × Nat × Nat) :
    Id (ForInStep (Array Nat × Array Bool × Nat × Nat)) :=
  if s.2.2.2 < n then
    let hi := groupEnd n heads s.2.2.2
    let jp : Unit → Array Nat → Array Bool → Nat →
        Id (ForInStep (Array Nat × Array Bool × Nat × Nat)) :=
      fun _ p newHeads notDone => pure (ForInStep.yield (p, newHeads, notDone, hi))
    if hi - s.2.2.2 > 1 then
      let p := quickSort s.1 E s.2.2.2 (hi - 1)
      jp () p (markGroup E p s.2.2.2 hi s.2.1) (s.2.2.1 + hi - s.2.2.2)
    else jp () s.1 s.2.1 s.2.2.1
  else pure (ForInStep.done (s.1, s.2.1, s.2.2.1, s.2.2.2))

/-- The loop over the groups (`blocksort.c:273-306`), from the rotation map `p` and the heads of
the round. -/
def groups (n : Nat) (heads : Array Bool) (E p : Array Nat) :
    Array Nat × Array Bool × Nat × Nat :=
  Id.run (forIn (m := Id) Lean.Loop.mk (p, heads, 0, 0) fun _ s => groupStep n heads E s)

/-- A round (`blocksort.c:266-306`): the rotation map, the heads and the count of the places in
groups of more than one place after it. -/
def round (n h : Nat) (heads : Array Bool) (p : Array Nat) : Array Nat × Array Bool × Nat :=
  let E := eclassOf n h heads p
  let r := groups n heads E p
  (r.1, r.2.1, r.2.2.1)

theorem groupStep_eq (n : Nat) (heads : Array Bool) (E : Array Nat)
    (s : Array Nat × Array Bool × Nat × Nat) : groupStep n heads E s =
      if decide (s.2.2.2 < n) = true then
        pure (ForInStep.yield (groupNext n heads E s.1 s.2.1 s.2.2.1 s.2.2.2))
      else pure (ForInStep.done s) := by
  unfold groupStep groupNext
  by_cases hlo : s.2.2.2 < n
  · by_cases hbig : groupEnd n heads s.2.2.2 - s.2.2.2 > 1 <;> simp [hlo, hbig]
  · simp [hlo]

/-! ### What the classes say about the order -/

section Order

variable {w : ByteArray} {h : Nat} {E : Array Nat}

theorem E_eq_iff (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size))
    {a b : Nat} (ha : a < w.size) (hb : b < w.size) :
    E[a]! = E[b]! ↔ pre w h (a + h) = pre w h (b + h) := by
  rw [hE a ha, hE b hb, rank_eq_rank_iff (pre w h) w.size _ _ (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)), pre_mod, pre_mod]

theorem E_le (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size))
    {a b : Nat} (ha : a < w.size) (hb : b < w.size) (hle : E[a]! ≤ E[b]!) :
    pre w h (a + h) ≤ pre w h (b + h) := by
  by_contra hlt
  have hlt' : pre w h (b + h) < pre w h (a + h) := not_le.1 hlt
  have := (rank_lt_rank_iff (pre w h) w.size ((b + h) % w.size) ((a + h) % w.size)
    (Nat.mod_lt _ (by omega))).2 (by rw [pre_mod, pre_mod]; exact hlt')
  rw [← hE a ha, ← hE b hb] at this
  omega

/-- Rotations with the same first `h` bytes are ordered by the first `h + h` bytes as the classes
order them. -/
theorem pre2_le (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size))
    {a b : Nat} (ha : a < w.size) (hb : b < w.size) (hpre : pre w h a = pre w h b)
    (hle : E[a]! ≤ E[b]!) : pre w (h + h) a ≤ pre w (h + h) b := by
  rw [pre_add, pre_add]
  exact append_le_append (by simp [length_pre]) (Or.inr ⟨hpre, E_le hE ha hb hle⟩)

/-- Rotations with the same first `h` bytes differ in the first `h + h` bytes when their classes
differ. -/
theorem pre2_ne_iff (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size))
    {a b : Nat} (ha : a < w.size) (hb : b < w.size) (hpre : pre w h a = pre w h b) :
    pre w (h + h) a ≠ pre w (h + h) b ↔ E[a]! ≠ E[b]! := by
  rw [ne_eq, ne_eq, E_eq_iff hE ha hb, pre_add, pre_add, hpre]
  simp

/-- Rotations that differ in the first `h` bytes differ in the first `h + h` bytes. -/
theorem pre2_ne_of_pre_ne {a b : Nat} (hne : pre w h a ≠ pre w h b) :
    pre w (h + h) a ≠ pre w (h + h) b :=
  fun heq => hne (pre_eq_of_eq w (Nat.le_add_right h h) a b heq)

/-- Rotations with a smaller prefix of `h` bytes have a smaller one of `h + h` bytes. -/
theorem pre2_lt {a b : Nat} (hlt : pre w h a < pre w h b) :
    pre w (h + h) a < pre w (h + h) b :=
  pre_lt_of_lt w (Nat.le_add_right h h) a b hlt

end Order

/-! ### The groups of a state -/

section Good

variable {w : ByteArray} {h : Nat} {p0 : Array Nat} {heads : Array Bool}

/-- The places `lo .. hi - 1` of a group, with no head after the first, have rotations with the
same first `h` bytes. -/
theorem group_keys (hg : Good w h p0 heads) {lo hi : Nat} (hhi : hi ≤ w.size)
    (hmid : ∀ x, lo < x → x < hi → heads[x]! = false) :
    ∀ x, lo ≤ x → x < hi → pre w h p0[x]! = pre w h p0[lo]! := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => intro _; rfl
  | succ x hx ih =>
    intro hx1
    have hnh : ¬ IsStart (fun r => pre w h p0[r]!) (x + 1) := fun hs => by
      have := (hg.heads_iff (x + 1) (by omega)).2 hs
      rw [hmid (x + 1) (by omega) hx1] at this
      exact absurd this (by simp)
    have hkey : pre w h p0[x + 1 - 1]! = pre w h p0[x + 1]! := by
      unfold IsStart at hnh
      exact not_not.1 (fun hne => hnh (Or.inr hne))
    rw [← hkey, Nat.add_sub_cancel]
    exact ih (by omega)

/-- The rotations at places before a head have smaller first `h` bytes than the head's. -/
theorem before_keys (hg : Good w h p0 heads) {lo : Nat} (hlo : lo < w.size)
    (hstart : heads[lo]! = true) : ∀ x, x < lo → pre w h p0[x]! < pre w h p0[lo]! := by
  intro x hx
  have hs := (hg.heads_iff lo hlo).1 hstart
  rcases hs with h0 | hne
  · omega
  · have h1 := hg.sorted x (lo - 1) (by omega) (by omega)
    have h2 := hg.sorted (lo - 1) lo (by omega) hlo
    exact lt_of_le_of_lt h1 (lt_of_le_of_ne h2 hne)

end Good

/-! ### The invariant of the loop over the groups -/

/-- The invariant of the loop over the groups of a round that starts from the rotation map `p0`
and heads `heads` (ordered by the first `h` bytes): `p` and `nh` are the rotation map and the
heads of the next round, `nd` the count of places in groups of more than one place so far and
`lo` the start of the next group. The places before `lo` are ordered by the first `h + h` bytes
and the heads `nh` mark where those prefixes change; the places from `lo` on are as they were. -/
structure GroupInv (w : ByteArray) (h : Nat) (p0 : Array Nat) (heads : Array Bool)
    (p : Array Nat) (nh : Array Bool) (nd lo : Nat) : Prop where
  /-- The next group starts inside the block or at its end. -/
  lo_le : lo ≤ w.size
  /-- The next group starts at a head. -/
  start : lo < w.size → heads[lo]! = true
  /-- The rotation map keeps its size. -/
  size_p : p.size = w.size
  /-- The heads keep their size. -/
  size_nh : nh.size = w.size
  /-- The rotation map lists every start index once. -/
  perm : IsPerm w.size (fun r => p[r]!)
  /-- The places from `lo` on are as they were. -/
  frame : ∀ x, lo ≤ x → p[x]! = p0[x]!
  /-- The places before `lo` still have rotations with the same first `h` bytes. -/
  key_eq : ∀ x, x < lo → pre w h p[x]! = pre w h p0[x]!
  /-- The places before `lo` are ordered by the first `h + h` bytes. -/
  sorted : ∀ x y, x ≤ y → y < lo → pre w (h + h) p[x]! ≤ pre w (h + h) p[y]!
  /-- The new heads before `lo` mark where those prefixes change. -/
  heads_before : ∀ x, x < lo → (nh[x]! = true ↔ IsStart (fun r => pre w (h + h) p[r]!) x)
  /-- The new heads from `lo` on are the old ones. -/
  heads_after : ∀ x, lo ≤ x → nh[x]! = heads[x]!
  /-- If no group so far had more than one place, all places before `lo` are heads. -/
  nd_zero : nd = 0 → ∀ x, x < lo → heads[x]! = true

/-- The invariant carries over one group, from the facts that sorting the group by the class and
marking it give. -/
theorem group_inv_update (w : ByteArray) (h : Nat) (p0 : Array Nat) (heads : Array Bool)
    (E : Array Nat) (hg : Good w h p0 heads)
    (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size))
    (p : Array Nat) (nh : Array Bool) (nd lo hi : Nat) (hI : GroupInv w h p0 heads p nh nd lo)
    (hlo : lo < hi) (hhi : hi ≤ w.size) (hmid : ∀ x, lo < x → x < hi → heads[x]! = false)
    (hend : hi < w.size → heads[hi]! = true) (p1 : Array Nat) (nh1 : Array Bool) (nd1 : Nat)
    (hp1sz : p1.size = w.size) (hp1perm : IsPerm w.size (fun r => p1[r]!))
    (hp1out : ∀ x, (x < lo ∨ hi ≤ x) → p1[x]! = p[x]!)
    (hp1in : ∀ x, lo ≤ x → x < hi → ∃ y, lo ≤ y ∧ y < hi ∧ p1[x]! = p[y]!)
    (hp1sorted : ∀ x y, lo ≤ x → x ≤ y → y < hi → E[p1[x]!]! ≤ E[p1[y]!]!)
    (hnh1sz : nh1.size = w.size)
    (hnh1 : ∀ x, nh1[x]! =
      if lo ≤ x ∧ x < hi ∧ (x = lo ∨ E[p1[x - 1]!]! ≠ E[p1[x]!]!) then true else nh[x]!)
    (hnd1 : nd1 = 0 → nd = 0 ∧ hi = lo + 1) : GroupInv w h p0 heads p1 nh1 nd1 hi := by
  have hn : lo < w.size := by omega
  have hstart := hI.start hn
  have hkeys := group_keys hg hhi hmid
  have hbefore := before_keys hg hn hstart
  have hp1key : ∀ x, lo ≤ x → x < hi → pre w h p1[x]! = pre w h p0[lo]! := by
    intro x hx1 hx2
    obtain ⟨y, hy1, hy2, hy⟩ := hp1in x hx1 hx2
    rw [hy, hI.frame y hy1]
    exact hkeys y hy1 hy2
  have hp1lt : ∀ x, x < w.size → p1[x]! < w.size := fun x hx => hp1perm.1 x hx
  refine ⟨hhi, hend, hp1sz, hnh1sz, hp1perm, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp1out x (Or.inr hx), hI.frame x (by omega)]
  · by_cases hxl : x < lo
    · rw [hp1out x (Or.inl hxl)]
      exact hI.key_eq x hxl
    · rw [hp1key x (by omega) hx, hkeys x (by omega) hx]
  · intro x y hxy hy
    by_cases hyl : y < lo
    · rw [hp1out x (Or.inl (by omega)), hp1out y (Or.inl hyl)]
      exact hI.sorted x y hxy hyl
    · by_cases hxl : x < lo
      · apply le_of_lt
        apply pre2_lt
        rw [hp1out x (Or.inl hxl), hI.key_eq x hxl, hp1key y (by omega) hy]
        exact hbefore x hxl
      · refine pre2_le hE (hp1lt x (by omega)) (hp1lt y (by omega)) ?_
          (hp1sorted x y (by omega) hxy hy)
        rw [hp1key x (by omega) (by omega), hp1key y (by omega) hy]
  · intro x hx
    show _ ↔ x = 0 ∨ pre w (h + h) p1[x - 1]! ≠ pre w (h + h) p1[x]!
    rw [hnh1 x]
    by_cases hxl : x < lo
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (fun hc => by omega),
        hI.heads_before x hxl]
      show (x = 0 ∨ _) ↔ _
      rw [hp1out x (Or.inl hxl)]
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [hp1out (x - 1) (Or.inl (by omega))]
    · by_cases hxlo : x = lo
      · subst hxlo
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨Nat.le_refl _, hx, Or.inl rfl⟩]
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        by_cases h0 : x = 0
        · exact Or.inl h0
        · right
          apply pre2_ne_of_pre_ne
          rw [hp1out (x - 1) (Or.inl (by omega)), hI.key_eq (x - 1) (by omega),
            hp1key x (Nat.le_refl _) hx]
          exact ne_of_lt (hbefore (x - 1) (by omega))
      · have hlx : lo < x := by omega
        have hpre : pre w h p1[x - 1]! = pre w h p1[x]! := by
          rw [hp1key (x - 1) (by omega) (by omega), hp1key x (by omega) hx]
        by_cases hC : E[p1[x - 1]!]! ≠ E[p1[x]!]!
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨by omega, hx, Or.inr hC⟩]
          exact ⟨fun _ => Or.inr ((pre2_ne_iff hE (hp1lt _ (by omega)) (hp1lt _ (by omega))
            hpre).2 hC), fun _ => rfl⟩
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (fun hc => by
              rcases hc.2.2 with h0 | h0
              · omega
              · exact hC h0),
            hI.heads_after x (by omega), hmid x hlx hx]
          refine ⟨fun hf => absurd hf (by simp), fun hr => ?_⟩
          rcases hr with h0 | hne
          · omega
          · exact absurd ((pre2_ne_iff hE (hp1lt _ (by omega)) (hp1lt _ (by omega))
              hpre).1 hne) hC
  · intro x hx
    rw [hnh1 x, Bzip2.Proofs.Huffman.Loops.ite_of_false (fun hc => by omega),
      hI.heads_after x (by omega)]
  · intro h0 x hx
    obtain ⟨hnd, hhi1⟩ := hnd1 h0
    by_cases hxl : x < lo
    · exact hI.nd_zero hnd x hxl
    · rw [show x = lo by omega]
      exact hstart

/-- The iteration of the loop over the groups keeps the invariant and moves on. -/
theorem groupNext_inv (w : ByteArray) (h : Nat) (p0 : Array Nat) (heads : Array Bool)
    (E : Array Nat) (hg : Good w h p0 heads)
    (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size))
    (p : Array Nat) (nh : Array Bool) (nd lo : Nat) (hI : GroupInv w h p0 heads p nh nd lo)
    (hlo : lo < w.size) :
    GroupInv w h p0 heads (groupNext w.size heads E p nh nd lo).1
      (groupNext w.size heads E p nh nd lo).2.1 (groupNext w.size heads E p nh nd lo).2.2.1
      (groupNext w.size heads E p nh nd lo).2.2.2 ∧
      lo < (groupNext w.size heads E p nh nd lo).2.2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := groupEnd_spec w.size heads lo hlo
  unfold groupNext
  dsimp only
  generalize groupEnd w.size heads lo = hi at h1 h2 h3 h4 ⊢
  by_cases hbig : hi - lo > 1
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hbig]
    obtain ⟨q1, q2, q3, q4, q5⟩ := quickSort_spec p E lo (hi - 1) (by omega)
      (by rw [hI.size_p]; omega)
    have hmk := markGroup_spec E (quickSort p E lo (hi - 1)) nh lo hi (by omega)
      (by rw [hI.size_nh]; omega)
    have hnd : nd + hi - lo = 0 → nd = 0 ∧ hi = lo + 1 := fun h0 => absurd h0 (by omega)
    refine ⟨group_inv_update w h p0 heads E hg hE p nh nd lo hi hI h1 h2 h3 h4
      (quickSort p E lo (hi - 1)) (markGroup E (quickSort p E lo (hi - 1)) lo hi nh)
      (nd + hi - lo) (q1.trans hI.size_p) (isPerm_of_perm hI.perm hI.size_p q2)
      (fun x hx => q4 x (by omega)) (fun x hx1 hx2 => ?_)
      (fun x y hx hxy hy => q5 x y hx hxy (by omega))
      (hmk.1.trans hI.size_nh) hmk.2 hnd, h1⟩
    obtain ⟨y, hy1, hy2, hy⟩ := q3.1 x hx1 (by omega)
    exact ⟨y, hy1, by omega, hy⟩
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hbig]
    have hhi1 : hi = lo + 1 := by omega
    refine ⟨group_inv_update w h p0 heads E hg hE p nh nd lo hi hI h1 h2 h3 h4 p nh nd
      hI.size_p hI.perm (fun _ _ => rfl) (fun x hx1 hx2 => ⟨x, hx1, hx2, rfl⟩) ?_ hI.size_nh
      ?_ (fun h0 => ⟨h0, hhi1⟩), h1⟩
    · intro x y hx hxy hy
      have : x = y := by omega
      subst this
      exact Nat.le_refl _
    · intro x
      by_cases hc : lo ≤ x ∧ x < hi ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!)
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hc, show x = lo by omega,
          hI.heads_after lo (Nat.le_refl _)]
        exact hI.start hlo
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hc]

/-- The loop over the groups, from the state of a round, ends with the invariant at the end of
the block. -/
theorem groups_spec (w : ByteArray) (h : Nat) (p0 : Array Nat) (heads : Array Bool)
    (E : Array Nat) (hg : Good w h p0 heads)
    (hE : ∀ a, a < w.size → E[a]! = rank (pre w h) w.size ((a + h) % w.size)) :
    GroupInv w h p0 heads (groups w.size heads E p0).1 (groups w.size heads E p0).2.1
      (groups w.size heads E p0).2.2.1 (groups w.size heads E p0).2.2.2 ∧
      (groups w.size heads E p0).2.2.2 = w.size := by
  unfold groups
  simp only [Id.run, groupStep_eq]
  exact while_step (fun s : Array Nat × Array Bool × Nat × Nat => decide (s.2.2.2 < w.size))
    (fun s => groupNext w.size heads E s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => GroupInv w h p0 heads s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => w.size - s.2.2.2)
    (fun s => GroupInv w h p0 heads s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.2.2.2 = w.size)
    (fun s hs hc => by
      have hlo : s.2.2.2 < w.size := by simpa using hc
      have := groupNext_inv w h p0 heads E hg hE s.1 s.2.1 s.2.2.1 s.2.2.2 hs hlo
      exact ⟨this.1, by have := this.1.lo_le; omega⟩)
    (fun s hs hc => ⟨hs, by have := hs.lo_le; simp at hc; omega⟩)
    (p0, heads, 0, 0)
    ⟨Nat.zero_le _, fun hlt => (hg.heads_iff 0 hlt).2 (Or.inl rfl), hg.size_p, hg.size_heads,
      hg.perm, fun _ _ => rfl, fun x hx => absurd hx (Nat.not_lt_zero _),
      fun x y _ hy => absurd hy (Nat.not_lt_zero _), fun x hx => absurd hx (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ x hx => absurd hx (Nat.not_lt_zero _)⟩

/-! ### What a round leaves -/

/-- A round takes the state ordered by the first `h` bytes to the one ordered by the first
`h + h` bytes, and when no group has more than one place the first `h` bytes already differ. -/
theorem round_spec (w : ByteArray) (h : Nat) (p : Array Nat) (heads : Array Bool)
    (hg : Good w h p heads) (hh : h ≤ w.size) :
    Good w (h + h) (round w.size h heads p).1 (round w.size h heads p).2.1 ∧
      ((round w.size h heads p).2.2 = 0 → ∀ x y, x < y → y < w.size →
        pre w h (round w.size h heads p).1[x]! < pre w h (round w.size h heads p).1[y]!) := by
  obtain ⟨-, hE⟩ := eclassOf_spec w h p heads hg hh
  obtain ⟨hI, hlo⟩ := groups_spec w h p heads _ hg hE
  unfold round
  dsimp only
  rw [hlo] at hI
  refine ⟨⟨hI.size_p, hI.size_nh, hI.perm, fun x y hxy hy => hI.sorted x y hxy hy,
    fun x hx => hI.heads_before x hx⟩, fun h0 x y hxy hy => ?_⟩
  have hall := hI.nd_zero h0
  have hstrict : ∀ r s, r < s → s < w.size → pre w h p[r]! < pre w h p[s]! := by
    refine lt_of_all_start hg.sorted ?_
    rw [List.countP_eq_length.2]
    · simp
    · intro a ha
      have ha' := List.mem_range.1 ha
      simpa using (hg.heads_iff a ha').1 (hall a ha')
  rw [hI.key_eq x (by omega), hI.key_eq y hy]
  exact hstrict x y hxy hy

end Bzip2.Proofs.Compress.Fallback.Groups

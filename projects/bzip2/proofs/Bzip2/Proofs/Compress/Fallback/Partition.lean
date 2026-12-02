import Bzip2.Proofs.Compress.Fallback.Insertion

/-!
# The fallback sort's three-way partition

The partition step of `fallbackQSort3` (`blocksort.c:92-180`), the part after the choice of the
key `med` of an entry of the places `lo .. hi` of the rotation map (`blocksort.c:126-133`). It
moves the entries around so that, with `E1 = lo .. ltLo - 1`, `L = ltLo .. unLo - 1`,
`G = unLo .. gtHi` and `E2 = gtHi + 1 .. hi`, the keys `eclass[·]!` of `E1` and `E2` are `med`,
those of `L` are below it and those of `G` above it (`blocksort.c:135-160`), and then swaps the
blocks so that `L`, `E1 ∪ E2` and `G` follow one another (`blocksort.c:166-167`).

The oracle's `quickSort` is written as one `do` block. This module copies its inner loops as
functions of their own, `scanLo` (`blocksort.c:136-146`, the first inner loop), `scanHi`
(`blocksort.c:147-157`, the second), `partition` (the loop `blocksort.c:135-160` around them)
and `swapBlock` (`fvswap`, `blocksort.c:66-75`), and `Bzip2.Proofs.Compress.Fallback.Quick`
shows with `rfl` that `quickSort` is the loops of `Quick.quick` put together with them. What is
proved about each loop is that it only rearranges the places `lo .. hi` (`SameIn`,
`Array.Perm`), that it leaves the other places alone, and the classification of the keys it
sets up.

`unHi` and `gtHi` are `Int` as in C (`Int32`): they can be `-1` (`lo = 0` and everything below
`med`).
-/

namespace Bzip2.Proofs.Compress.Fallback.Partition

open Bzip2.Proofs.Compress.Fallback.Arrays
open private swap from Bzip2.Oracle.Compress.FallbackSort

/-- Every entry of `q` at a place of `lo .. hi` is an entry of `p` at a place of `lo .. hi`. -/
def Within (p q : Array Nat) (lo hi : Nat) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∃ y, lo ≤ y ∧ y ≤ hi ∧ q[x]! = p[y]!

/-- `p` and `q` hold the same entries inside `lo .. hi`, in some other order. -/
def SameIn (p q : Array Nat) (lo hi : Nat) : Prop := Within p q lo hi ∧ Within q p lo hi

theorem SameIn.refl (p : Array Nat) (lo hi : Nat) : SameIn p p lo hi :=
  ⟨fun x hx1 hx2 => ⟨x, hx1, hx2, rfl⟩, fun x hx1 hx2 => ⟨x, hx1, hx2, rfl⟩⟩

theorem SameIn.trans {p q r : Array Nat} {lo hi : Nat} (h1 : SameIn p q lo hi)
    (h2 : SameIn q r lo hi) : SameIn p r lo hi := by
  refine ⟨fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · obtain ⟨y, hy1, hy2, hy⟩ := h2.1 x hx1 hx2
    obtain ⟨z, hz1, hz2, hz⟩ := h1.1 y hy1 hy2
    exact ⟨z, hz1, hz2, hy.trans hz⟩
  · obtain ⟨y, hy1, hy2, hy⟩ := h1.2 x hx1 hx2
    obtain ⟨z, hz1, hz2, hz⟩ := h2.2 y hy1 hy2
    exact ⟨z, hz1, hz2, hy.trans hz⟩

/-- A swap of two places of `lo .. hi` rearranges the entries inside `lo .. hi`. -/
theorem sameIn_swap (q : Array Nat) (a b lo hi : Nat) (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hq : hi < q.size) : SameIn q (swap q a b) lo hi := by
  have hsz : a < q.size ∧ b < q.size := ⟨by omega, by omega⟩
  have hget := getElem!_swap q a b
  by_cases hab : a = b
  · subst hab
    have : swap q a a = q := by
      apply ext!
      · exact size_swap q a a
      · intro k
        rw [hget k hsz.1 hsz.2]
        split_ifs <;> simp_all
    rw [this]
    exact SameIn.refl q lo hi
  have hba : ¬ b = a := Ne.symm hab
  refine ⟨fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · rw [hget x hsz.1 hsz.2]
    by_cases h1 : x = a
    · exact ⟨b, hb.1, hb.2, by simp [h1]⟩
    · by_cases h2 : x = b
      · exact ⟨a, ha.1, ha.2, by simp [h2, hba]⟩
      · exact ⟨x, hx1, hx2, by simp [h1, h2]⟩
  · by_cases h1 : x = a
    · exact ⟨b, hb.1, hb.2, by rw [hget b hsz.1 hsz.2]; simp [h1, hba]⟩
    · by_cases h2 : x = b
      · exact ⟨a, ha.1, ha.2, by rw [hget a hsz.1 hsz.2]; simp [h2]⟩
      · exact ⟨x, hx1, hx2, by rw [hget x hsz.1 hsz.2]; simp [h1, h2]⟩

/-- The first inner loop of the partition (`blocksort.c:136-146`): `unLo` moves up over the
entries with a key below `med` (`blocksort.c:145`), entries with the key `med` go to `ltLo`
(`blocksort.c:139-143`), and it stops at an entry with a key above `med` (`blocksort.c:144`) or
once `unLo` has passed `unHi` (`blocksort.c:137`). Returns the array, `unLo` and `ltLo`. -/
def scanLo (p eclass : Array Nat) (med : Nat) (unHi : Int) (unLo ltLo : Nat) :
    Array Nat × Nat × Nat := Id.run do
  let mut p := p
  let mut unLo := unLo
  let mut ltLo := ltLo
  repeat
    if (unLo : Int) > unHi then break
    let ec := eclass[p[unLo]!]!
    if ec == med then
      p := swap p unLo ltLo
      ltLo := ltLo + 1
      unLo := unLo + 1
    else if ec > med then break
    else unLo := unLo + 1
  return (p, unLo, ltLo)

/-- The second inner loop of the partition (`blocksort.c:147-157`): `unHi` moves down over the
entries with a key above `med` (`blocksort.c:156`), entries with the key `med` go to `gtHi`
(`blocksort.c:150-154`), and it stops at an entry with a key below `med` (`blocksort.c:155`) or
once `unLo` has passed `unHi` (`blocksort.c:148`). Returns the array, `unHi` and `gtHi`. -/
def scanHi (p eclass : Array Nat) (med : Nat) (unLo : Nat) (unHi gtHi : Int) :
    Array Nat × Int × Int := Id.run do
  let mut p := p
  let mut unHi := unHi
  let mut gtHi := gtHi
  repeat
    if (unLo : Int) > unHi then break
    let ec := eclass[p[unHi.toNat]!]!
    if ec == med then
      p := swap p unHi.toNat gtHi.toNat
      gtHi := gtHi - 1
      unHi := unHi - 1
    else if ec < med then break
    else unHi := unHi - 1
  return (p, unHi, gtHi)

/-- What `scanLo` does, from `unLo` and `ltLo` with the keys of `lo .. ltLo - 1` equal to `med`
and those of `ltLo .. unLo - 1` below it, while `unLo` stays at most `unHi + 1`: it rearranges the
places `ltLo .. un - 1` of the result, keeps the invariant, and stops at `unHi + 1` or at an entry
with a key above `med`. -/
theorem scanLo_spec (p eclass : Array Nat) (med lo hi : Nat) (unHi : Int) (unLo ltLo : Nat)
    (hhi : hi < p.size) (hlo : lo ≤ ltLo) (hlt : ltLo ≤ unLo) (hun : (unLo : Int) ≤ unHi + 1)
    (hup : unHi ≤ hi) (hE : ∀ x, lo ≤ x → x < ltLo → eclass[p[x]!]! = med)
    (hL : ∀ x, ltLo ≤ x → x < unLo → eclass[p[x]!]! < med) :
    let r := scanLo p eclass med unHi unLo ltLo
    r.1.size = p.size ∧ r.1.Perm p ∧ SameIn p r.1 lo hi ∧
      (∀ x, (x < ltLo ∨ r.2.1 ≤ x) → r.1[x]! = p[x]!) ∧ ltLo ≤ r.2.2 ∧ r.2.2 ≤ r.2.1 ∧
      unLo ≤ r.2.1 ∧ (r.2.1 : Int) ≤ unHi + 1 ∧
      (∀ x, lo ≤ x → x < r.2.2 → eclass[r.1[x]!]! = med) ∧
      (∀ x, r.2.2 ≤ x → x < r.2.1 → eclass[r.1[x]!]! < med) ∧
      ((r.2.1 : Int) > unHi ∨ med < eclass[r.1[r.2.1]!]!) := by
  unfold scanLo
  simp only [Id.run]
  refine Bzip2.Proofs.Bwt.Loops.while_inv _
    (fun s => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x, (x < ltLo ∨ s.2.1 ≤ x) → s.1[x]! = p[x]!) ∧ ltLo ≤ s.2.2 ∧ s.2.2 ≤ s.2.1 ∧
      unLo ≤ s.2.1 ∧ (s.2.1 : Int) ≤ unHi + 1 ∧
      (∀ x, lo ≤ x → x < s.2.2 → eclass[s.1[x]!]! = med) ∧
      (∀ x, s.2.2 ≤ x → x < s.2.1 → eclass[s.1[x]!]! < med))
    (fun s => (unHi + 1 - s.2.1).toNat)
    (fun s => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x, (x < ltLo ∨ s.2.1 ≤ x) → s.1[x]! = p[x]!) ∧ ltLo ≤ s.2.2 ∧ s.2.2 ≤ s.2.1 ∧
      unLo ≤ s.2.1 ∧ (s.2.1 : Int) ≤ unHi + 1 ∧
      (∀ x, lo ≤ x → x < s.2.2 → eclass[s.1[x]!]! = med) ∧
      (∀ x, s.2.2 ≤ x → x < s.2.1 → eclass[s.1[x]!]! < med) ∧
      ((s.2.1 : Int) > unHi ∨ med < eclass[s.1[s.2.1]!]!)) ?_ (p, unLo, ltLo)
    ⟨rfl, Array.Perm.refl p, SameIn.refl p lo hi, fun _ _ => rfl, le_refl _, hlt, le_refl _,
      hun, hE, hL⟩
  rintro ⟨q, un, lt⟩ ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hEq, hLt⟩
  dsimp only at hq hperm hsame hframe h1 h2 h3 h4 hEq hLt ⊢
  by_cases hc : (un : Int) > unHi
  · simp only [hc, ↓reduceIte]
    exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hEq, hLt, Or.inl hc⟩
  · simp only [hc, ↓reduceIte]
    have hun' : un ≤ hi := by omega
    have hqun : un < q.size := by omega
    by_cases hm : eclass[q[un]!]! = med
    · -- an entry with the key `med` goes to `ltLo`
      simp only [hm, beq_self_eq_true, ↓reduceIte, Id.run_pure]
      have hlt' : lt < q.size := by omega
      refine ⟨⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
      · rw [size_swap]; exact hq
      · exact (swap_perm q un lt hqun hlt').trans hperm
      · exact hsame.trans (sameIn_swap q un lt lo hi ⟨by omega, hun'⟩ ⟨by omega, by omega⟩
          (by omega))
      · intro x hx
        rw [getElem!_swap q un lt x hqun hlt']
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
          Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
        exact hframe x (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q un lt x hqun hlt']
        by_cases hxl : x = lt
        · subst hxl
          by_cases hxu : x = un
          · subst hxu; simpa using hm
          · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxu,
              Bzip2.Proofs.Huffman.Loops.ite_of_true rfl]
            exact hm
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
            Bzip2.Proofs.Huffman.Loops.ite_of_false hxl]
          exact hEq x hx1 (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q un lt x hqun hlt']
        by_cases hxu : x = un
        · subst hxu
          rw [Bzip2.Proofs.Huffman.Loops.ite_of_true rfl]
          exact hLt lt (le_refl _) (by omega)
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxu,
            Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
          exact hLt x (by omega) (by omega)
    · by_cases hg : eclass[q[un]!]! > med
      · -- an entry with a key above `med`: the loop stops
        have hm' : (eclass[q[un]!]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte]
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hg]
        exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hEq, hLt, Or.inr hg⟩
      · -- below `med`: `unLo` moves up
        have hm' : (eclass[q[un]!]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte, hg, Id.run_pure]
        refine ⟨⟨hq, hperm, hsame, fun x hx => hframe x (by omega), h1, by omega, by omega,
          by omega, hEq, ?_⟩, by omega⟩
        intro x hx1 hx2
        by_cases hxu : x = un
        · subst hxu; omega
        · exact hLt x hx1 (by omega)

/-- What `scanHi` does, from `unHi` and `gtHi` with the keys of `gtHi + 1 .. hi` equal to `med`
and those of `unHi + 1 .. gtHi` above it, while `unLo` stays at most `unHi + 1`: it rearranges
the places `uh + 1 .. gtHi` of the result, keeps the invariant, and stops at `unLo - 1` or at an
entry with a key below `med`. -/
theorem scanHi_spec (p eclass : Array Nat) (med lo hi unLo : Nat) (unHi gtHi : Int)
    (hhi : hi < p.size) (hlo : lo ≤ unLo) (hun : (unLo : Int) ≤ unHi + 1) (hgt : gtHi ≤ hi)
    (hug : unHi ≤ gtHi) (hC : ∀ x : Nat, unHi < x → x ≤ gtHi → med < eclass[p[x]!]!)
    (hD : ∀ x : Nat, gtHi < x → x ≤ hi → eclass[p[x]!]! = med) :
    let r := scanHi p eclass med unLo unHi gtHi
    r.1.size = p.size ∧ r.1.Perm p ∧ SameIn p r.1 lo hi ∧
      (∀ x : Nat, ((x : Int) ≤ r.2.1 ∨ gtHi < x) → r.1[x]! = p[x]!) ∧ r.2.1 ≤ unHi ∧
      r.2.2 ≤ gtHi ∧ r.2.1 ≤ r.2.2 ∧ (unLo : Int) ≤ r.2.1 + 1 ∧
      (∀ x : Nat, r.2.1 < x → x ≤ r.2.2 → med < eclass[r.1[x]!]!) ∧
      (∀ x : Nat, r.2.2 < x → x ≤ hi → eclass[r.1[x]!]! = med) ∧
      ((unLo : Int) > r.2.1 ∨ eclass[r.1[r.2.1.toNat]!]! < med) := by
  unfold scanHi
  simp only [Id.run]
  refine Bzip2.Proofs.Bwt.Loops.while_inv _
    (fun (s : Array Nat × Int × Int) => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x : Nat, ((x : Int) ≤ s.2.1 ∨ gtHi < x) → s.1[x]! = p[x]!) ∧ s.2.1 ≤ unHi ∧
      s.2.2 ≤ gtHi ∧ s.2.1 ≤ s.2.2 ∧ (unLo : Int) ≤ s.2.1 + 1 ∧
      (∀ x : Nat, s.2.1 < x → x ≤ s.2.2 → med < eclass[s.1[x]!]!) ∧
      (∀ x : Nat, s.2.2 < x → x ≤ hi → eclass[s.1[x]!]! = med))
    (fun (s : Array Nat × Int × Int) => (s.2.1 + 1 - unLo).toNat)
    (fun (s : Array Nat × Int × Int) => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x : Nat, ((x : Int) ≤ s.2.1 ∨ gtHi < x) → s.1[x]! = p[x]!) ∧ s.2.1 ≤ unHi ∧
      s.2.2 ≤ gtHi ∧ s.2.1 ≤ s.2.2 ∧ (unLo : Int) ≤ s.2.1 + 1 ∧
      (∀ x : Nat, s.2.1 < x → x ≤ s.2.2 → med < eclass[s.1[x]!]!) ∧
      (∀ x : Nat, s.2.2 < x → x ≤ hi → eclass[s.1[x]!]! = med) ∧
      ((unLo : Int) > s.2.1 ∨ eclass[s.1[s.2.1.toNat]!]! < med)) ?_ (p, unHi, gtHi)
    ⟨rfl, Array.Perm.refl p, SameIn.refl p lo hi, fun _ _ => rfl, Int.le_refl _, Int.le_refl _,
      hug, hun, hC, hD⟩
  rintro ⟨q, uh, gt⟩ ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hCq, hDq⟩
  dsimp only at hq hperm hsame hframe h1 h2 h3 h4 hCq hDq ⊢
  by_cases hc : (unLo : Int) > uh
  · simp only [hc, ↓reduceIte]
    exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hCq, hDq, Or.inl hc⟩
  · simp only [hc, ↓reduceIte]
    have hu0 : 0 ≤ uh := by omega
    have hqu : uh.toNat < q.size := by omega
    have hqg : gt.toNat < q.size := by omega
    by_cases hm : eclass[q[uh.toNat]!]! = med
    · -- an entry with the key `med` goes to `gtHi`
      simp only [hm, beq_self_eq_true, ↓reduceIte, Id.run_pure]
      refine ⟨⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
      · rw [size_swap]; exact hq
      · exact (swap_perm q uh.toNat gt.toNat hqu hqg).trans hperm
      · exact hsame.trans (sameIn_swap q uh.toNat gt.toNat lo hi ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ (by omega))
      · intro x hx
        rw [getElem!_swap q uh.toNat gt.toNat x hqu hqg]
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
          Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
        exact hframe x (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q uh.toNat gt.toNat x hqu hqg]
        by_cases hxu : x = uh.toNat
        · subst hxu
          rw [Bzip2.Proofs.Huffman.Loops.ite_of_true rfl]
          exact hCq gt.toNat (by omega) (by omega)
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxu]
          by_cases hxg : x = gt.toNat
          · omega
          · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxg]
            exact hCq x (by omega) (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q uh.toNat gt.toNat x hqu hqg]
        by_cases hxu : x = uh.toNat
        · -- `x ≥ gt` forces `uh = gt`: the swap changes nothing
          rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hxu]
          have hgu : gt.toNat = uh.toNat := by omega
          rw [hgu]
          exact hm
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxu]
          by_cases hxg : x = gt.toNat
          · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hxg]
            exact hm
          · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxg]
            exact hDq x (by omega) hx2
    · by_cases hl : eclass[q[uh.toNat]!]! < med
      · -- an entry with a key below `med`: the loop stops
        have hm' : (eclass[q[uh.toNat]!]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte]
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hl]
        exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hCq, hDq, Or.inr hl⟩
      · -- above `med`: `unHi` moves down
        have hm' : (eclass[q[uh.toNat]!]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte, hl, Id.run_pure]
        refine ⟨⟨hq, hperm, hsame, fun x hx => hframe x (by omega), by omega, h2, by omega,
          by omega, ?_, hDq⟩, by omega⟩
        intro x hx1 hx2
        by_cases hxu : (x : Int) = uh
        · have hxu' : x = uh.toNat := by omega
          subst hxu'
          omega
        · exact hCq x (by omega) hx2

/-- The partition loop (`blocksort.c:135-160`): `scanLo` and `scanHi` in turn, then, if `unLo` is
still at most `unHi`, the two entries they stopped at are swapped and the scans go on
(`blocksort.c:158-159`). Returns the array, `unLo`, `ltLo`, `unHi` and `gtHi`. -/
def partition (p eclass : Array Nat) (lo hi med : Nat) :
    Array Nat × Nat × Nat × Int × Int := Id.run do
  let mut p := p
  let mut unLo := lo
  let mut ltLo := lo
  let mut unHi : Int := hi
  let mut gtHi : Int := hi
  repeat
    let r := scanLo p eclass med unHi unLo ltLo
    p := r.1
    unLo := r.2.1
    ltLo := r.2.2
    let r := scanHi p eclass med unLo unHi gtHi
    p := r.1
    unHi := r.2.1
    gtHi := r.2.2
    if (unLo : Int) > unHi then break
    p := swap p unLo unHi.toNat
    unLo := unLo + 1
    unHi := unHi - 1
  return (p, unLo, ltLo, unHi, gtHi)

/-- What the partition keeps true at the top of its loop: `q` is `p` rearranged inside `lo .. hi`,
the keys of `lo .. ltLo - 1` are `med`, those of `ltLo .. unLo - 1` are below it, those of
`unHi + 1 .. gtHi` above it, and those of `gtHi + 1 .. hi` are `med`. -/
def Inv (p eclass : Array Nat) (lo hi med : Nat) (q : Array Nat) (unLo ltLo : Nat)
    (unHi gtHi : Int) : Prop :=
  q.size = p.size ∧ q.Perm p ∧ SameIn p q lo hi ∧ (∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) ∧
    lo ≤ ltLo ∧ ltLo ≤ unLo ∧ (unLo : Int) ≤ unHi + 1 ∧ unHi ≤ gtHi ∧ gtHi ≤ hi ∧
    (∀ x, lo ≤ x → x < ltLo → eclass[q[x]!]! = med) ∧
    (∀ x, ltLo ≤ x → x < unLo → eclass[q[x]!]! < med) ∧
    (∀ x : Nat, unHi < x → x ≤ gtHi → med < eclass[q[x]!]!) ∧
    (∀ x : Nat, gtHi < x → x ≤ hi → eclass[q[x]!]! = med)

/-- The partition loop keeps `Inv` and ends with `unLo = unHi + 1`. -/
theorem partition_inv (p eclass : Array Nat) (lo hi med : Nat) (hlh : lo ≤ hi)
    (hhi : hi < p.size) :
    let r := partition p eclass lo hi med
    Inv p eclass lo hi med r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧
      (r.2.1 : Int) = r.2.2.2.1 + 1 := by
  have hinit : Inv p eclass lo hi med p lo lo hi hi :=
    ⟨rfl, Array.Perm.refl p, SameIn.refl p lo hi, fun _ _ => rfl, le_refl _, le_refl _,
      by omega, Int.le_refl _, Int.le_refl _, fun x hx1 hx2 => by omega, fun x hx1 hx2 => by omega,
      fun x hx1 hx2 => by omega, fun x hx1 hx2 => by omega⟩
  unfold partition
  simp only [Id.run]
  refine Bzip2.Proofs.Bwt.Loops.while_inv _
    (fun (s : Array Nat × Nat × Nat × Int × Int) =>
      Inv p eclass lo hi med s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun (s : Array Nat × Nat × Nat × Int × Int) => (s.2.2.2.1 + 1 - s.2.1).toNat)
    (fun (s : Array Nat × Nat × Nat × Int × Int) =>
      Inv p eclass lo hi med s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
        (s.2.1 : Int) = s.2.2.2.1 + 1) ?_ (p, lo, lo, (hi : Int), (hi : Int)) hinit
  rintro ⟨q, un, lt, uh, gt⟩ ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, h5, hE, hL, hC, hD⟩
  dsimp only at hq hperm hsame hframe h1 h2 h3 h4 h5 hE hL hC hD ⊢
  have hsl := scanLo_spec q eclass med lo hi uh un lt (by omega) h1 h2 h3 (by omega) hE hL
  dsimp only at hsl
  generalize scanLo q eclass med uh un lt = r1 at hsl ⊢
  obtain ⟨q1, un1, lt1⟩ := r1
  dsimp only at hsl ⊢
  obtain ⟨q1sz, q1perm, q1same, q1frame, l1, l2, l3, l4, lE, lL, lexit⟩ := hsl
  have hsh := scanHi_spec q1 eclass med lo hi un1 uh gt (by omega) (by omega) l4 h5 h4
    (fun x hx1 hx2 => by rw [q1frame x (Or.inr (by omega))]; exact hC x hx1 hx2)
    (fun x hx1 hx2 => by rw [q1frame x (Or.inr (by omega))]; exact hD x hx1 hx2)
  dsimp only at hsh
  generalize scanHi q1 eclass med un1 uh gt = r2 at hsh ⊢
  obtain ⟨q2, uh2, gt2⟩ := r2
  dsimp only at hsh ⊢
  obtain ⟨q2sz, q2perm, q2same, q2frame, s1, s2, s3, s4, sC, sD, sexit⟩ := hsh
  by_cases hc : (un1 : Int) > uh2
  · -- the scans met
    simp only [hc, ↓reduceIte, Id.run_pure]
    refine ⟨⟨q2sz.trans (q1sz.trans hq), q2perm.trans (q1perm.trans hperm),
      (hsame.trans q1same).trans q2same, ?_, by omega, l2, s4, s3, by omega, ?_, ?_, sC, sD⟩,
      by omega⟩
    · intro x hx
      rw [q2frame x (by omega), q1frame x (by omega)]
      exact hframe x hx
    · intro x hx1 hx2
      rw [q2frame x (Or.inl (by omega))]
      exact lE x hx1 hx2
    · intro x hx1 hx2
      rw [q2frame x (Or.inl (by omega))]
      exact lL x hx1 hx2
  · -- two entries to swap
    simp only [hc, ↓reduceIte, Id.run_pure]
    have hgt1 : med < eclass[q2[un1]!]! := by
      rw [q2frame un1 (Or.inl (by omega)), ]
      rcases lexit with h | h
      · omega
      · exact h
    have hlt2 : eclass[q2[uh2.toNat]!]! < med := by
      rcases sexit with h | h
      · omega
      · exact h
    have hu0 : 0 ≤ uh2 := by omega
    have hne : un1 < uh2.toNat := by
      rcases Nat.lt_trichotomy un1 uh2.toNat with h | h | h
      · exact h
      · rw [h] at hgt1; omega
      · omega
    have hqu : un1 < q2.size := by omega
    have hqg : uh2.toNat < q2.size := by omega
    have hget := getElem!_swap q2 un1 uh2.toNat
    refine ⟨⟨q2sz.trans (q1sz.trans hq) ▸ (size_swap q2 un1 uh2.toNat ▸ rfl), ?_, ?_, ?_, by omega,
      by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
    · exact ((swap_perm q2 un1 uh2.toNat hqu hqg).trans q2perm).trans (q1perm.trans hperm)
    · exact ((hsame.trans q1same).trans q2same).trans
        (sameIn_swap q2 un1 uh2.toNat lo hi ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
    · intro x hx
      rw [hget x hqu hqg, Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
        Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega), q2frame x (by omega),
        q1frame x (by omega)]
      exact hframe x hx
    · intro x hx1 hx2
      rw [hget x hqu hqg, Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
        Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega), q2frame x (Or.inl (by omega))]
      exact lE x hx1 hx2
    · intro x hx1 hx2
      rw [hget x hqu hqg]
      by_cases hxu : x = un1
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hxu]
        exact hlt2
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hxu,
          Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega), q2frame x (Or.inl (by omega))]
        exact lL x hx1 (by omega)
    · intro x hx1 hx2
      rw [hget x hqu hqg]
      by_cases hxu : x = uh2.toNat
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
          Bzip2.Proofs.Huffman.Loops.ite_of_true hxu]
        exact hgt1
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
          Bzip2.Proofs.Huffman.Loops.ite_of_false hxu]
        exact sC x (by omega) hx2
    · intro x hx1 hx2
      rw [hget x hqu hqg, Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
        Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
      exact sD x hx1 hx2

/-- The partition of the places `lo .. hi`, around the key `med` of one of their entries:
the places are `p` rearranged, and `E1`, `L`, `G`, `E2` (see the module doc) hold keys equal to,
below, above and equal to `med`, with `unLo = unHi + 1`; and `E1 ∪ E2` is not empty. -/
theorem partition_spec (p eclass : Array Nat) (lo hi med : Nat) (hlh : lo ≤ hi)
    (hhi : hi < p.size) (hmed : ∃ x, lo ≤ x ∧ x ≤ hi ∧ eclass[p[x]!]! = med) :
    ∀ q unLo ltLo unHi gtHi, partition p eclass lo hi med = (q, unLo, ltLo, unHi, gtHi) →
      Inv p eclass lo hi med q unLo ltLo unHi gtHi ∧ (unLo : Int) = unHi + 1 ∧
        (lo < ltLo ∨ gtHi < hi) := by
  intro q unLo ltLo unHi gtHi h
  have hinv := partition_inv p eclass lo hi med hlh hhi
  dsimp only at hinv
  rw [h] at hinv
  dsimp only at hinv
  refine ⟨hinv.1, hinv.2, ?_⟩
  obtain ⟨x0, hx1, hx2, hx0⟩ := hmed
  obtain ⟨-, -, hsame, -, h1, h2, h3, h4, h5, hE, hL, hC, hD⟩ := hinv.1
  obtain ⟨y, hy1, hy2, hy⟩ := hsame.2 x0 hx1 hx2
  have hKy : eclass[q[y]!]! = med := by rw [← hy]; exact hx0
  by_contra hcon
  have hlt : ltLo = lo := by omega
  have hgt : gtHi = hi := by omega
  by_cases hy3 : y < unLo
  · have := hL y (by omega) hy3
    omega
  · have := hC y (by omega) (by omega)
    omega

/-- Swapping the blocks `a .. a + n - 1` and `b .. b + n - 1` place by place (`fvswap`,
`blocksort.c:66-75`). -/
def swapBlock (p : Array Nat) (a b n : Nat) : Array Nat := Id.run do
  let mut p := p
  for j in [0:n] do
    p := swap p (a + j) (b + j)
  return p

/-- `swapBlock` exchanges two blocks that do not overlap and leaves all other places alone. -/
theorem swapBlock_spec (p : Array Nat) (a b n : Nat) (hab : a + n ≤ b) (hb : b + n ≤ p.size) :
    (swapBlock p a b n).size = p.size ∧ (swapBlock p a b n).Perm p ∧
      (∀ j, j < n → (swapBlock p a b n)[a + j]! = p[b + j]! ∧
        (swapBlock p a b n)[b + j]! = p[a + j]!) ∧
      (∀ x, (x < a ∨ (a + n ≤ x ∧ x < b) ∨ b + n ≤ x) → (swapBlock p a b n)[x]! = p[x]!) := by
  have key := forIn_range_inv
    (fun j (s : Array Nat) => pure (ForInStep.yield (swap s (a + j) (b + j))))
    (fun i s => s.size = p.size ∧ s.Perm p ∧
      (∀ j, j < i → s[a + j]! = p[b + j]! ∧ s[b + j]! = p[a + j]!) ∧
      (∀ x, (x < a ∨ (a + i ≤ x ∧ x < b) ∨ b + i ≤ x) → s[x]! = p[x]!)) n
    (by
      intro i s hi ⟨hs, hperm, hdone, hrest⟩
      have hqa : a + i < s.size := by omega
      have hqb : b + i < s.size := by omega
      refine ⟨swap s (a + i) (b + i), rfl, ?_, ?_, ?_, ?_⟩
      · rw [size_swap]; exact hs
      · exact (swap_perm s (a + i) (b + i) hqa hqb).trans hperm
      · intro j hj
        rw [getElem!_swap s (a + i) (b + i) _ hqa hqb, getElem!_swap s (a + i) (b + i) _ hqa hqb]
        by_cases hji : j = i
        · subst hji
          rw [Bzip2.Proofs.Huffman.Loops.ite_of_true rfl,
            Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
            Bzip2.Proofs.Huffman.Loops.ite_of_true rfl]
          exact ⟨hrest (b + j) (by omega), hrest (a + j) (by omega)⟩
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
            Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
            Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
            Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
          exact hdone j (by omega)
      · intro x hx
        rw [getElem!_swap s (a + i) (b + i) x hqa hqb,
          Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
          Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
        exact hrest x (by omega))
    p ⟨rfl, Array.Perm.refl p, fun j hj => by omega, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := key
  unfold swapBlock
  simp only [Id.run]
  exact ⟨h1, h2, h3, fun x hx => h4 x (by omega)⟩

/-- An entry after `swapBlock`: the blocks `a .. a + n - 1` and `b .. b + n - 1` exchanged. -/
theorem swapBlock_get (p : Array Nat) (a b n : Nat) (hab : a + n ≤ b) (hb : b + n ≤ p.size)
    (x : Nat) : (swapBlock p a b n)[x]! =
      if a ≤ x ∧ x < a + n then p[x + (b - a)]!
      else if b ≤ x ∧ x < b + n then p[x - (b - a)]! else p[x]! := by
  obtain ⟨-, -, hblocks, hrest⟩ := swapBlock_spec p a b n hab hb
  by_cases h1 : a ≤ x ∧ x < a + n
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h1]
    have := (hblocks (x - a) (by omega)).1
    rw [show a + (x - a) = x by omega, show b + (x - a) = x + (b - a) by omega] at this
    exact this
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h1]
    by_cases h2 : b ≤ x ∧ x < b + n
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h2]
      have := (hblocks (x - b) (by omega)).2
      rw [show b + (x - b) = x by omega, show a + (x - b) = x - (b - a) by omega] at this
      exact this
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h2]
      exact hrest x (by omega)

/-- `swapBlock` rearranges the entries inside `lo .. hi` when both blocks are inside. -/
theorem sameIn_swapBlock (p : Array Nat) (a b n lo hi : Nat) (hab : a + n ≤ b)
    (hb : b + n ≤ p.size) (hlo : lo ≤ a) (hhi : b + n ≤ hi + 1) :
    SameIn p (swapBlock p a b n) lo hi := by
  have hget := swapBlock_get p a b n hab hb
  obtain ⟨-, -, hblocks, hrest⟩ := swapBlock_spec p a b n hab hb
  refine ⟨fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · rw [hget x]
    by_cases h1 : a ≤ x ∧ x < a + n
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h1]
      exact ⟨x + (b - a), by omega, by omega, rfl⟩
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h1]
      by_cases h2 : b ≤ x ∧ x < b + n
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h2]
        exact ⟨x - (b - a), by omega, by omega, rfl⟩
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h2]
        exact ⟨x, hx1, hx2, rfl⟩
  · by_cases h1 : a ≤ x ∧ x < a + n
    · refine ⟨x + (b - a), by omega, by omega, ?_⟩
      rw [hget, Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
        Bzip2.Proofs.Huffman.Loops.ite_of_true (by omega),
        show x + (b - a) - (b - a) = x by omega]
    · by_cases h2 : b ≤ x ∧ x < b + n
      · refine ⟨x - (b - a), by omega, by omega, ?_⟩
        rw [hget, Bzip2.Proofs.Huffman.Loops.ite_of_true (by omega),
          show x - (b - a) + (b - a) = x by omega]
      · refine ⟨x, hx1, hx2, ?_⟩
        rw [hget, Bzip2.Proofs.Huffman.Loops.ite_of_false h1,
          Bzip2.Proofs.Huffman.Loops.ite_of_false h2]

/-- After the partition, the two block swaps (`blocksort.c:166-167`) put the entries of `L`
first, then those with the key `med`, then those of `G`: `lo .. lo + |L| - 1` have keys below
`med`, `hi + 1 - |G| .. hi` have keys above it, and those between have the key `med`. The other
places are as they were, and the places `lo .. hi` are rearranged. -/
theorem layout (q eclass : Array Nat) (lo hi med unLo ltLo : Nat) (unHi gtHi : Int)
    (hhi : hi < q.size) (hlo : lo ≤ ltLo) (hlt : ltLo ≤ unLo) (hu : (unLo : Int) = unHi + 1)
    (hug : unHi ≤ gtHi) (hgl : (ltLo : Int) ≤ gtHi) (hgh : gtHi ≤ hi)
    (hE : ∀ x, lo ≤ x → x < ltLo → eclass[q[x]!]! = med)
    (hL : ∀ x, ltLo ≤ x → x < unLo → eclass[q[x]!]! < med)
    (hC : ∀ x : Nat, unHi < x → x ≤ gtHi → med < eclass[q[x]!]!)
    (hD : ∀ x : Nat, gtHi < x → x ≤ hi → eclass[q[x]!]! = med) :
    let n := min (ltLo - lo) (unLo - ltLo)
    let m := min ((hi : Int) - gtHi).toNat (gtHi - unHi).toNat
    let r := swapBlock (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m
    r.size = q.size ∧ r.Perm q ∧ SameIn q r lo hi ∧ (∀ x, (x < lo ∨ hi < x) → r[x]! = q[x]!) ∧
      (∀ x, lo ≤ x → x < lo + (unLo - ltLo) → eclass[r[x]!]! < med) ∧
      (∀ x : Nat, lo + (unLo - ltLo) ≤ x → x + (gtHi - unHi).toNat < hi + 1 →
        eclass[r[x]!]! = med) ∧
      (∀ x : Nat, hi + 1 ≤ x + (gtHi - unHi).toNat → x ≤ hi → med < eclass[r[x]!]!) := by
  intro n m r
  have hn1 : n ≤ ltLo - lo := Nat.min_le_left _ _
  have hn2 : n ≤ unLo - ltLo := Nat.min_le_right _ _
  have hn3 : n = ltLo - lo ∨ n = unLo - ltLo := by omega
  have hm1 : m ≤ ((hi : Int) - gtHi).toNat := Nat.min_le_left _ _
  have hm2 : m ≤ (gtHi - unHi).toNat := Nat.min_le_right _ _
  have hm3 : m = ((hi : Int) - gtHi).toNat ∨ m = (gtHi - unHi).toNat := by omega
  clear_value n m
  have hs1 := swapBlock_spec q lo (unLo - n) n (by omega) (by omega)
  have hg1 := swapBlock_get q lo (unLo - n) n (by omega) (by omega)
  have hsz1 : (swapBlock q lo (unLo - n) n).size = q.size := hs1.1
  have hs2 := swapBlock_spec (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m (by omega)
    (by omega)
  have hg2 := swapBlock_get (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m (by omega)
    (by omega)
  refine ⟨hs2.1.trans hsz1, hs2.2.1.trans hs1.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sameIn_swapBlock q lo (unLo - n) n lo hi (by omega) (by omega) le_rfl (by omega)).trans
      (sameIn_swapBlock _ unLo (hi - m + 1) m lo hi (by omega) (by omega) (by omega) (by omega))
  · intro x hx
    rw [hs2.2.2.2 x (by omega), hs1.2.2.2 x (by omega)]
  · intro x hx1 hx2
    show eclass[(swapBlock (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m)[x]!]! < med
    rw [hg2 x]
    simp only [hg1]
    split_ifs <;>
    first
      | omega
      | exact hL _ (by omega) (by omega)
  · intro x hx1 hx2
    show eclass[(swapBlock (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m)[x]!]! = med
    rw [hg2 x]
    simp only [hg1]
    split_ifs <;>
    first
      | omega
      | exact hE _ (by omega) (by omega)
      | exact hD _ (by omega) (by omega)
      | (obtain h | h : x < ltLo ∨ gtHi < (x : Int) := by omega
         · exact hE _ (by omega) h
         · exact hD _ h (by omega))
  · intro x hx1 hx2
    show med < eclass[(swapBlock (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m)[x]!]!
    rw [hg2 x]
    simp only [hg1]
    split_ifs <;>
    first
      | omega
      | exact hC _ (by omega) (by omega)

end Bzip2.Proofs.Compress.Fallback.Partition

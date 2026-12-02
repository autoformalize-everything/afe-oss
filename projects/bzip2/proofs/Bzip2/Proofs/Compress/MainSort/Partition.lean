import Bzip2.Proofs.Compress.Fallback.Quick
import Bzip2.Proofs.Compress.MainSort.QuickModel

/-!
# The main sort's three-way partition

The partition step of `mainQSort3` (`blocksort.c:620-717`), after the choice of the pivot `med`
(`blocksort.c:656-659`). `QuickModel.partition` (`blocksort.c:661-687`) moves the entries of the
places `lo .. hi` of the rotation map around so that, with `E1 = lo .. ltLo - 1`,
`L = ltLo .. unLo - 1`, `G = unHi + 1 .. gtHi` and `E2 = gtHi + 1 .. hi`, the keys of `E1` and
`E2` are `med`, those of `L` below it and those of `G` above it, and it ends with
`unLo = unHi + 1` (`blocksort.c:689`). `QuickModel.swaps` then exchanges blocks so that `L`,
`E1 ∪ E2` and `G` follow one another (`blocksort.c:696-697`). The key of an entry `v` is a
function `key` here; the quicksort's is the byte `block[v + d]` (`blocksort.c:667`,
`blocksort.c:677`).

This is the fallback sort's partition (`Bzip2.Proofs.Compress.Fallback.Partition`,
`blocksort.c:135-167`) again, with the main sort's `swap` and with the indices as `Int`, as the
oracle has them (`Int32` in C): `unHi` can end at `lo - 1`, which is `-1` for `lo = 0`. The
proofs follow the fallback's, and `SameIn` is the fallback's.

* `swap_eq`, `size_swap`, `swap_perm`, `getElem!_swap`, `sameIn_swap`: the oracle's `swap`
  (`mswap`, `blocksort.c:567-568`) exchanges two entries.
* `scanLo_spec`, `scanHi_spec`: the two inner loops (`blocksort.c:665-674`,
  `blocksort.c:675-684`).
* `Inv`, `partition_inv`, `partition_spec`: the loop around them (`blocksort.c:664-687`), what it
  keeps true, and that it leaves an entry with the key `med` at one end when `med` is the key of
  an entry.
* `swapBlock_spec`, `swapBlock_get`, `sameIn_swapBlock`, `layout`: `mvswap`
  (`blocksort.c:570-579`) and the order the two block exchanges leave.
-/

namespace Bzip2.Proofs.Compress.MainSort.Partition

open Bzip2.Proofs.Compress.MainSort.QuickModel
open Bzip2.Proofs.Compress.Fallback.Partition (SameIn)
open Bzip2.Proofs.Compress.Fallback.Arrays (ext! getElem!_set!)
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false)
open private swap from Bzip2.Oracle.Compress.MainSort

/-! ### The swap -/

/-- The oracle's `swap` is `Array.swap`. -/
theorem swap_eq (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    swap a i j = a.swap i j hi hj := by
  unfold swap
  apply ext!
  · simp
  · intro k
    simp only [getElem!_set!, Array.size_set!]
    by_cases hk : k < a.size
    · rw [getElem!_pos (a.swap i j hi hj) k (by simpa using hk), Array.getElem_swap]
      rw [getElem!_pos a i hi, getElem!_pos a j hj, getElem!_pos a k hk]
      by_cases h1 : j = k <;> by_cases h2 : i = k
      · simp_all
      · simp_all
      · simp_all
      · have h1' : ¬ k = j := fun h => h1 h.symm
        have h2' : ¬ k = i := fun h => h2 h.symm
        simp [h1, h2, h1', h2']
    · rw [getElem!_neg (a.swap i j hi hj) k (by simpa using hk), getElem!_neg a k hk]
      by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp_all

/-- A swap keeps the size. -/
theorem size_swap (a : Array Nat) (i j : Nat) : (swap a i j).size = a.size := by
  unfold swap; simp

/-- A swap of two places rearranges the array. -/
theorem swap_perm (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swap a i j).Perm a := by
  rw [swap_eq a i j hi hj]
  exact Array.swap_perm hi hj

/-- An entry after a swap. -/
theorem getElem!_swap (a : Array Nat) (i j k : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swap a i j)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  unfold swap
  simp only [getElem!_set!, Array.size_set!]
  by_cases h1 : k = j <;> by_cases h2 : k = i
  · subst h1; subst h2; simp [hj]
  · subst h1; simp [hj, h2]
  · subst h2; simp [hi, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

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
    exact Fallback.Partition.SameIn.refl q lo hi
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

/-! ### The two scans -/

/-- What `scanLo` does (`blocksort.c:665-674`), from `unLo` and `ltLo` with the keys of
`lo .. ltLo - 1` equal to `med` and those of `ltLo .. unLo - 1` below it, while `unLo` stays at
most `unHi + 1`: it rearranges the places from `ltLo` up to the `unLo` it stops at, keeps the
classification, and stops at `unHi + 1` or at an entry with a key above `med`. -/
theorem scanLo_spec (p : Array Nat) (key : Nat → Nat) (med lo hi : Nat) (unHi unLo ltLo : Int)
    (hhi : hi < p.size) (hlo : (lo : Int) ≤ ltLo) (hlt : ltLo ≤ unLo) (hun : unLo ≤ unHi + 1)
    (hup : unHi ≤ hi) (hE : ∀ x : Nat, lo ≤ x → (x : Int) < ltLo → key p[x]! = med)
    (hL : ∀ x : Nat, ltLo ≤ x → (x : Int) < unLo → key p[x]! < med) :
    let r := scanLo p key med unHi unLo ltLo
    r.1.size = p.size ∧ r.1.Perm p ∧ SameIn p r.1 lo hi ∧
      (∀ x : Nat, ((x : Int) < ltLo ∨ r.2.1 ≤ x) → r.1[x]! = p[x]!) ∧ ltLo ≤ r.2.2 ∧
      r.2.2 ≤ r.2.1 ∧ unLo ≤ r.2.1 ∧ r.2.1 ≤ unHi + 1 ∧
      (∀ x : Nat, lo ≤ x → (x : Int) < r.2.2 → key r.1[x]! = med) ∧
      (∀ x : Nat, r.2.2 ≤ x → (x : Int) < r.2.1 → key r.1[x]! < med) ∧
      (r.2.1 > unHi ∨ med < key r.1[r.2.1.toNat]!) := by
  unfold scanLo
  refine Bzip2.Proofs.Bwt.Loops.while_inv _
    (fun (s : Array Nat × Int × Int) => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x : Nat, ((x : Int) < ltLo ∨ s.2.1 ≤ x) → s.1[x]! = p[x]!) ∧ ltLo ≤ s.2.2 ∧
      s.2.2 ≤ s.2.1 ∧ unLo ≤ s.2.1 ∧ s.2.1 ≤ unHi + 1 ∧
      (∀ x : Nat, lo ≤ x → (x : Int) < s.2.2 → key s.1[x]! = med) ∧
      (∀ x : Nat, s.2.2 ≤ x → (x : Int) < s.2.1 → key s.1[x]! < med))
    (fun (s : Array Nat × Int × Int) => (unHi + 1 - s.2.1).toNat)
    (fun (s : Array Nat × Int × Int) => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x : Nat, ((x : Int) < ltLo ∨ s.2.1 ≤ x) → s.1[x]! = p[x]!) ∧ ltLo ≤ s.2.2 ∧
      s.2.2 ≤ s.2.1 ∧ unLo ≤ s.2.1 ∧ s.2.1 ≤ unHi + 1 ∧
      (∀ x : Nat, lo ≤ x → (x : Int) < s.2.2 → key s.1[x]! = med) ∧
      (∀ x : Nat, s.2.2 ≤ x → (x : Int) < s.2.1 → key s.1[x]! < med) ∧
      (s.2.1 > unHi ∨ med < key s.1[s.2.1.toNat]!)) ?_ (p, unLo, ltLo)
    ⟨rfl, Array.Perm.refl p, Fallback.Partition.SameIn.refl p lo hi, fun _ _ => rfl,
      Int.le_refl _, hlt, Int.le_refl _, hun, hE, hL⟩
  rintro ⟨q, un, lt⟩ ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hEq, hLt⟩
  dsimp only at hq hperm hsame hframe h1 h2 h3 h4 hEq hLt ⊢
  by_cases hc : un > unHi
  · simp only [hc, ↓reduceIte]
    exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hEq, hLt, Or.inl hc⟩
  · simp only [hc, ↓reduceIte]
    have hun' : un.toNat ≤ hi := by omega
    have hqun : un.toNat < q.size := by omega
    by_cases hm : key q[un.toNat]! = med
    · -- an entry with the key `med` goes to `ltLo`
      simp only [hm, beq_self_eq_true, ↓reduceIte, Id.run_pure]
      have hlt' : lt.toNat < q.size := by omega
      refine ⟨⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
      · rw [size_swap]; exact hq
      · exact (swap_perm q un.toNat lt.toNat hqun hlt').trans hperm
      · exact hsame.trans (sameIn_swap q un.toNat lt.toNat lo hi ⟨by omega, hun'⟩
          ⟨by omega, by omega⟩ (by omega))
      · intro x hx
        rw [getElem!_swap q un.toNat lt.toNat x hqun hlt', ite_of_false (by omega),
          ite_of_false (by omega)]
        exact hframe x (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q un.toNat lt.toNat x hqun hlt']
        by_cases hxl : x = lt.toNat
        · by_cases hxu : x = un.toNat
          · rw [ite_of_true hxu, ← hxl, hxu]
            exact hm
          · rw [ite_of_false hxu, ite_of_true hxl]
            exact hm
        · rw [ite_of_false (by omega), ite_of_false hxl]
          exact hEq x hx1 (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q un.toNat lt.toNat x hqun hlt']
        by_cases hxu : x = un.toNat
        · rw [ite_of_true hxu]
          exact hLt lt.toNat (by omega) (by omega)
        · rw [ite_of_false hxu, ite_of_false (by omega)]
          exact hLt x (by omega) (by omega)
    · by_cases hg : key q[un.toNat]! > med
      · -- an entry with a key above `med`: the loop stops
        have hm' : (key q[un.toNat]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte]
        rw [ite_of_true hg]
        exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hEq, hLt, Or.inr hg⟩
      · -- below `med`: `unLo` moves up
        have hm' : (key q[un.toNat]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte, hg, Id.run_pure]
        refine ⟨⟨hq, hperm, hsame, fun x hx => hframe x (by omega), h1, by omega, by omega,
          by omega, hEq, ?_⟩, by omega⟩
        intro x hx1 hx2
        by_cases hxu : x = un.toNat
        · rw [hxu]; omega
        · exact hLt x hx1 (by omega)

/-- What `scanHi` does (`blocksort.c:675-684`), from `unHi` and `gtHi` with the keys of
`gtHi + 1 .. hi` equal to `med` and those of `unHi + 1 .. gtHi` above it, while `unLo` stays at
most `unHi + 1`: it rearranges the places after the `unHi` it stops at, up to `gtHi`, keeps the
classification, and stops at `unLo - 1` or at an entry with a key below `med`. -/
theorem scanHi_spec (p : Array Nat) (key : Nat → Nat) (med lo hi : Nat) (unLo unHi gtHi : Int)
    (hhi : hi < p.size) (hlo : (lo : Int) ≤ unLo) (hun : unLo ≤ unHi + 1) (hgt : gtHi ≤ hi)
    (hug : unHi ≤ gtHi) (hC : ∀ x : Nat, unHi < x → x ≤ gtHi → med < key p[x]!)
    (hD : ∀ x : Nat, gtHi < x → x ≤ hi → key p[x]! = med) :
    let r := scanHi p key med unLo unHi gtHi
    r.1.size = p.size ∧ r.1.Perm p ∧ SameIn p r.1 lo hi ∧
      (∀ x : Nat, ((x : Int) ≤ r.2.1 ∨ gtHi < x) → r.1[x]! = p[x]!) ∧ r.2.1 ≤ unHi ∧
      r.2.2 ≤ gtHi ∧ r.2.1 ≤ r.2.2 ∧ unLo ≤ r.2.1 + 1 ∧
      (∀ x : Nat, r.2.1 < x → x ≤ r.2.2 → med < key r.1[x]!) ∧
      (∀ x : Nat, r.2.2 < x → x ≤ hi → key r.1[x]! = med) ∧
      (unLo > r.2.1 ∨ key r.1[r.2.1.toNat]! < med) := by
  unfold scanHi
  refine Bzip2.Proofs.Bwt.Loops.while_inv _
    (fun (s : Array Nat × Int × Int) => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x : Nat, ((x : Int) ≤ s.2.1 ∨ gtHi < x) → s.1[x]! = p[x]!) ∧ s.2.1 ≤ unHi ∧
      s.2.2 ≤ gtHi ∧ s.2.1 ≤ s.2.2 ∧ unLo ≤ s.2.1 + 1 ∧
      (∀ x : Nat, s.2.1 < x → x ≤ s.2.2 → med < key s.1[x]!) ∧
      (∀ x : Nat, s.2.2 < x → x ≤ hi → key s.1[x]! = med))
    (fun (s : Array Nat × Int × Int) => (s.2.1 + 1 - unLo).toNat)
    (fun (s : Array Nat × Int × Int) => s.1.size = p.size ∧ s.1.Perm p ∧ SameIn p s.1 lo hi ∧
      (∀ x : Nat, ((x : Int) ≤ s.2.1 ∨ gtHi < x) → s.1[x]! = p[x]!) ∧ s.2.1 ≤ unHi ∧
      s.2.2 ≤ gtHi ∧ s.2.1 ≤ s.2.2 ∧ unLo ≤ s.2.1 + 1 ∧
      (∀ x : Nat, s.2.1 < x → x ≤ s.2.2 → med < key s.1[x]!) ∧
      (∀ x : Nat, s.2.2 < x → x ≤ hi → key s.1[x]! = med) ∧
      (unLo > s.2.1 ∨ key s.1[s.2.1.toNat]! < med)) ?_ (p, unHi, gtHi)
    ⟨rfl, Array.Perm.refl p, Fallback.Partition.SameIn.refl p lo hi, fun _ _ => rfl,
      Int.le_refl _, Int.le_refl _, hug, hun, hC, hD⟩
  rintro ⟨q, uh, gt⟩ ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hCq, hDq⟩
  dsimp only at hq hperm hsame hframe h1 h2 h3 h4 hCq hDq ⊢
  by_cases hc : unLo > uh
  · simp only [hc, ↓reduceIte]
    exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hCq, hDq, Or.inl hc⟩
  · simp only [hc, ↓reduceIte]
    have hqu : uh.toNat < q.size := by omega
    have hqg : gt.toNat < q.size := by omega
    by_cases hm : key q[uh.toNat]! = med
    · -- an entry with the key `med` goes to `gtHi`
      simp only [hm, beq_self_eq_true, ↓reduceIte, Id.run_pure]
      refine ⟨⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
      · rw [size_swap]; exact hq
      · exact (swap_perm q uh.toNat gt.toNat hqu hqg).trans hperm
      · exact hsame.trans (sameIn_swap q uh.toNat gt.toNat lo hi ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ (by omega))
      · intro x hx
        rw [getElem!_swap q uh.toNat gt.toNat x hqu hqg, ite_of_false (by omega),
          ite_of_false (by omega)]
        exact hframe x (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q uh.toNat gt.toNat x hqu hqg]
        by_cases hxu : x = uh.toNat
        · rw [ite_of_true hxu]
          exact hCq gt.toNat (by omega) (by omega)
        · rw [ite_of_false hxu]
          by_cases hxg : x = gt.toNat
          · omega
          · rw [ite_of_false hxg]
            exact hCq x (by omega) (by omega)
      · intro x hx1 hx2
        rw [getElem!_swap q uh.toNat gt.toNat x hqu hqg]
        by_cases hxu : x = uh.toNat
        · -- `x ≥ gt` forces `uh = gt`: the swap changes nothing
          rw [ite_of_true hxu]
          have hgu : gt.toNat = uh.toNat := by omega
          rw [hgu]
          exact hm
        · rw [ite_of_false hxu]
          by_cases hxg : x = gt.toNat
          · rw [ite_of_true hxg]
            exact hm
          · rw [ite_of_false hxg]
            exact hDq x (by omega) hx2
    · by_cases hl : key q[uh.toNat]! < med
      · -- an entry with a key below `med`: the loop stops
        have hm' : (key q[uh.toNat]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte]
        rw [ite_of_true hl]
        exact ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, hCq, hDq, Or.inr hl⟩
      · -- above `med`: `unHi` moves down
        have hm' : (key q[uh.toNat]! == med) = false := by simpa using hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte, hl, Id.run_pure]
        refine ⟨⟨hq, hperm, hsame, fun x hx => hframe x (by omega), by omega, h2, by omega,
          by omega, ?_, hDq⟩, by omega⟩
        intro x hx1 hx2
        by_cases hxu : (x : Int) = uh
        · have hxu' : x = uh.toNat := by omega
          rw [hxu']
          omega
        · exact hCq x (by omega) hx2

/-! ### The partition -/

/-- What the partition keeps true at the top of its loop: `q` is `p` rearranged inside `lo .. hi`,
the keys of `lo .. ltLo - 1` are `med`, those of `ltLo .. unLo - 1` are below it, those of
`unHi + 1 .. gtHi` above it, and those of `gtHi + 1 .. hi` are `med`. -/
def Inv (p : Array Nat) (key : Nat → Nat) (lo hi med : Nat) (q : Array Nat)
    (unLo ltLo unHi gtHi : Int) : Prop :=
  q.size = p.size ∧ q.Perm p ∧ SameIn p q lo hi ∧ (∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) ∧
    (lo : Int) ≤ ltLo ∧ ltLo ≤ unLo ∧ unLo ≤ unHi + 1 ∧ unHi ≤ gtHi ∧ gtHi ≤ hi ∧
    (∀ x : Nat, lo ≤ x → (x : Int) < ltLo → key q[x]! = med) ∧
    (∀ x : Nat, ltLo ≤ x → (x : Int) < unLo → key q[x]! < med) ∧
    (∀ x : Nat, unHi < x → x ≤ gtHi → med < key q[x]!) ∧
    (∀ x : Nat, gtHi < x → x ≤ hi → key q[x]! = med)

/-- The partition loop (`blocksort.c:664-687`) keeps `Inv` and ends with `unLo = unHi + 1`. -/
theorem partition_inv (p : Array Nat) (key : Nat → Nat) (lo hi med : Nat) (hlh : lo ≤ hi)
    (hhi : hi < p.size) :
    let r := partition p key lo hi med
    Inv p key lo hi med r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧ r.2.1 = r.2.2.2.1 + 1 := by
  have hinit : Inv p key lo hi med p lo lo hi hi :=
    ⟨rfl, Array.Perm.refl p, Fallback.Partition.SameIn.refl p lo hi, fun _ _ => rfl,
      Int.le_refl _, Int.le_refl _, by omega, Int.le_refl _, Int.le_refl _,
      fun x hx1 hx2 => by omega, fun x hx1 hx2 => by omega, fun x hx1 hx2 => by omega,
      fun x hx1 hx2 => by omega⟩
  unfold partition
  refine Bzip2.Proofs.Bwt.Loops.while_inv _
    (fun (s : Array Nat × Int × Int × Int × Int) =>
      Inv p key lo hi med s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun (s : Array Nat × Int × Int × Int × Int) => (s.2.2.2.1 + 1 - s.2.1).toNat)
    (fun (s : Array Nat × Int × Int × Int × Int) =>
      Inv p key lo hi med s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧ s.2.1 = s.2.2.2.1 + 1) ?_
    (p, (lo : Int), (lo : Int), (hi : Int), (hi : Int)) hinit
  rintro ⟨q, un, lt, uh, gt⟩ ⟨hq, hperm, hsame, hframe, h1, h2, h3, h4, h5, hE, hL, hC, hD⟩
  dsimp only at hq hperm hsame hframe h1 h2 h3 h4 h5 hE hL hC hD ⊢
  have hsl := scanLo_spec q key med lo hi uh un lt (by omega) h1 h2 h3 (by omega) hE hL
  dsimp only at hsl
  generalize scanLo q key med uh un lt = r1 at hsl ⊢
  obtain ⟨q1, un1, lt1⟩ := r1
  dsimp only at hsl ⊢
  obtain ⟨q1sz, q1perm, q1same, q1frame, l1, l2, l3, l4, lE, lL, lexit⟩ := hsl
  have hsh := scanHi_spec q1 key med lo hi un1 uh gt (by omega) (by omega) l4 h5 h4
    (fun x hx1 hx2 => by rw [q1frame x (Or.inr (by omega))]; exact hC x hx1 hx2)
    (fun x hx1 hx2 => by rw [q1frame x (Or.inr (by omega))]; exact hD x hx1 hx2)
  dsimp only at hsh
  generalize scanHi q1 key med un1 uh gt = r2 at hsh ⊢
  obtain ⟨q2, uh2, gt2⟩ := r2
  dsimp only at hsh ⊢
  obtain ⟨q2sz, q2perm, q2same, q2frame, s1, s2, s3, s4, sC, sD, sexit⟩ := hsh
  by_cases hc : un1 > uh2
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
    have hgt1 : med < key q2[un1.toNat]! := by
      rw [q2frame un1.toNat (Or.inl (by omega))]
      rcases lexit with h | h
      · omega
      · exact h
    have hlt2 : key q2[uh2.toNat]! < med := by
      rcases sexit with h | h
      · omega
      · exact h
    have hne : un1.toNat < uh2.toNat := by
      rcases Nat.lt_trichotomy un1.toNat uh2.toNat with h | h | h
      · exact h
      · rw [h] at hgt1; omega
      · omega
    have hqu : un1.toNat < q2.size := by omega
    have hqg : uh2.toNat < q2.size := by omega
    have hget := getElem!_swap q2 un1.toNat uh2.toNat
    refine ⟨⟨(size_swap q2 un1.toNat uh2.toNat).trans (q2sz.trans (q1sz.trans hq)), ?_, ?_, ?_,
      by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
    · exact ((swap_perm q2 un1.toNat uh2.toNat hqu hqg).trans q2perm).trans (q1perm.trans hperm)
    · exact ((hsame.trans q1same).trans q2same).trans
        (sameIn_swap q2 un1.toNat uh2.toNat lo hi ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega))
    · intro x hx
      rw [hget x hqu hqg, ite_of_false (by omega), ite_of_false (by omega), q2frame x (by omega),
        q1frame x (by omega)]
      exact hframe x hx
    · intro x hx1 hx2
      rw [hget x hqu hqg, ite_of_false (by omega), ite_of_false (by omega),
        q2frame x (Or.inl (by omega))]
      exact lE x hx1 hx2
    · intro x hx1 hx2
      rw [hget x hqu hqg]
      by_cases hxu : x = un1.toNat
      · rw [ite_of_true hxu]
        exact hlt2
      · rw [ite_of_false hxu, ite_of_false (by omega), q2frame x (Or.inl (by omega))]
        exact lL x hx1 (by omega)
    · intro x hx1 hx2
      rw [hget x hqu hqg]
      by_cases hxu : x = uh2.toNat
      · rw [ite_of_false (by omega), ite_of_true hxu]
        exact hgt1
      · rw [ite_of_false (by omega), ite_of_false hxu]
        exact sC x (by omega) hx2
    · intro x hx1 hx2
      rw [hget x hqu hqg, ite_of_false (by omega), ite_of_false (by omega)]
      exact sD x hx1 hx2

/-- The partition of the places `lo .. hi` around the key `med` of one of their entries: `Inv`
with `unLo = unHi + 1`, and some entry with the key `med` at one of the ends. -/
theorem partition_spec (p : Array Nat) (key : Nat → Nat) (lo hi med : Nat) (hlh : lo ≤ hi)
    (hhi : hi < p.size) (hmed : ∃ x, lo ≤ x ∧ x ≤ hi ∧ key p[x]! = med) :
    let r := partition p key lo hi med
    Inv p key lo hi med r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧ r.2.1 = r.2.2.2.1 + 1 ∧
      ((lo : Int) < r.2.2.1 ∨ r.2.2.2.2 < hi) := by
  have hinv := partition_inv p key lo hi med hlh hhi
  dsimp only at hinv ⊢
  generalize partition p key lo hi med = r at hinv ⊢
  obtain ⟨q, unLo, ltLo, unHi, gtHi⟩ := r
  dsimp only at hinv ⊢
  refine ⟨hinv.1, hinv.2, ?_⟩
  obtain ⟨x0, hx1, hx2, hx0⟩ := hmed
  obtain ⟨-, -, hsame, -, h1, h2, h3, h4, h5, hE, hL, hC, hD⟩ := hinv.1
  obtain ⟨y, hy1, hy2, hy⟩ := hsame.2 x0 hx1 hx2
  have hKy : key q[y]! = med := by rw [← hy]; exact hx0
  by_contra hcon
  have hlt : ltLo = lo := by omega
  have hgt : gtHi = hi := by omega
  by_cases hy3 : (y : Int) < unLo
  · have := hL y (by omega) hy3
    omega
  · have := hC y (by omega) (by omega)
    omega

/-! ### The block swaps -/

/-- `swapBlock` from places given as naturals exchanges two blocks that do not overlap and leaves
all other places alone. -/
theorem swapBlock_spec (p : Array Nat) (a b n : Nat) (hab : a + n ≤ b) (hb : b + n ≤ p.size) :
    (swapBlock p a b n).size = p.size ∧ (swapBlock p a b n).Perm p ∧
      (∀ j, j < n → (swapBlock p a b n)[a + j]! = p[b + j]! ∧
        (swapBlock p a b n)[b + j]! = p[a + j]!) ∧
      (∀ x, (x < a ∨ (a + n ≤ x ∧ x < b) ∨ b + n ≤ x) → (swapBlock p a b n)[x]! = p[x]!) := by
  have key := Fallback.Arrays.forIn_range_inv
    (fun (j : Nat) (s : Array Nat) =>
      pure (ForInStep.yield (swap s ((a : Int) + (j : Int)).toNat ((b : Int) + (j : Int)).toNat)))
    (fun i s => s.size = p.size ∧ s.Perm p ∧
      (∀ j, j < i → s[a + j]! = p[b + j]! ∧ s[b + j]! = p[a + j]!) ∧
      (∀ x, (x < a ∨ (a + i ≤ x ∧ x < b) ∨ b + i ≤ x) → s[x]! = p[x]!)) n
    (by
      intro i s hi ⟨hs, hperm, hdone, hrest⟩
      have hqa : a + i < s.size := by omega
      have hqb : b + i < s.size := by omega
      have e1 : ((a : Int) + (i : Int)).toNat = a + i := by omega
      have e2 : ((b : Int) + (i : Int)).toNat = b + i := by omega
      refine ⟨swap s (a + i) (b + i), by rw [e1, e2]; rfl, ?_, ?_, ?_, ?_⟩
      · rw [size_swap]; exact hs
      · exact (swap_perm s (a + i) (b + i) hqa hqb).trans hperm
      · intro j hj
        rw [getElem!_swap s (a + i) (b + i) _ hqa hqb, getElem!_swap s (a + i) (b + i) _ hqa hqb]
        by_cases hji : j = i
        · subst hji
          rw [ite_of_true rfl, ite_of_false (by omega), ite_of_true rfl]
          exact ⟨hrest (b + j) (by omega), hrest (a + j) (by omega)⟩
        · rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega),
            ite_of_false (by omega)]
          exact hdone j (by omega)
      · intro x hx
        rw [getElem!_swap s (a + i) (b + i) x hqa hqb, ite_of_false (by omega),
          ite_of_false (by omega)]
        exact hrest x (by omega))
    p ⟨rfl, Array.Perm.refl p, fun j hj => by omega, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := key
  unfold swapBlock
  exact ⟨h1, h2, h3, fun x hx => h4 x (by omega)⟩

/-- An entry after `swapBlock`: the blocks `a .. a + n - 1` and `b .. b + n - 1` exchanged. -/
theorem swapBlock_get (p : Array Nat) (a b n : Nat) (hab : a + n ≤ b) (hb : b + n ≤ p.size)
    (x : Nat) : (swapBlock p a b n)[x]! =
      if a ≤ x ∧ x < a + n then p[x + (b - a)]!
      else if b ≤ x ∧ x < b + n then p[x - (b - a)]! else p[x]! := by
  obtain ⟨-, -, hblocks, hrest⟩ := swapBlock_spec p a b n hab hb
  by_cases h1 : a ≤ x ∧ x < a + n
  · rw [ite_of_true h1]
    have := (hblocks (x - a) (by omega)).1
    rw [show a + (x - a) = x by omega, show b + (x - a) = x + (b - a) by omega] at this
    exact this
  · rw [ite_of_false h1]
    by_cases h2 : b ≤ x ∧ x < b + n
    · rw [ite_of_true h2]
      have := (hblocks (x - b) (by omega)).2
      rw [show b + (x - b) = x by omega, show a + (x - b) = x - (b - a) by omega] at this
      exact this
    · rw [ite_of_false h2]
      exact hrest x (by omega)

/-- `swapBlock` rearranges the entries inside `lo .. hi` when both blocks are inside. -/
theorem sameIn_swapBlock (p : Array Nat) (a b n lo hi : Nat) (hab : a + n ≤ b)
    (hb : b + n ≤ p.size) (hlo : lo ≤ a) (hhi : b + n ≤ hi + 1) :
    SameIn p (swapBlock p a b n) lo hi := by
  have hget := swapBlock_get p a b n hab hb
  refine ⟨fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · rw [hget x]
    by_cases h1 : a ≤ x ∧ x < a + n
    · rw [ite_of_true h1]
      exact ⟨x + (b - a), by omega, by omega, rfl⟩
    · rw [ite_of_false h1]
      by_cases h2 : b ≤ x ∧ x < b + n
      · rw [ite_of_true h2]
        exact ⟨x - (b - a), by omega, by omega, rfl⟩
      · rw [ite_of_false h2]
        exact ⟨x, hx1, hx2, rfl⟩
  · by_cases h1 : a ≤ x ∧ x < a + n
    · refine ⟨x + (b - a), by omega, by omega, ?_⟩
      rw [hget, ite_of_false (by omega), ite_of_true (by omega),
        show x + (b - a) - (b - a) = x by omega]
    · by_cases h2 : b ≤ x ∧ x < b + n
      · refine ⟨x - (b - a), by omega, by omega, ?_⟩
        rw [hget, ite_of_true (by omega), show x - (b - a) + (b - a) = x by omega]
      · refine ⟨x, hx1, hx2, ?_⟩
        rw [hget, ite_of_false h1, ite_of_false h2]

/-- After the partition, the two block swaps (`swaps`) put the entries with keys below `med`
first, then those with the key `med`, then those with keys above it: with `nL = unLo - ltLo` and
`nG = gtHi - unHi`, the places `lo .. lo + nL - 1` have keys below `med`, `hi - nG + 1 .. hi`
keys above it, and those between the key `med`. The other places are as they were, and the
places `lo .. hi` are rearranged. -/
theorem layout (q : Array Nat) (key : Nat → Nat) (lo hi med : Nat) (unLo ltLo unHi gtHi : Int)
    (hhi : hi < q.size) (hlo : (lo : Int) ≤ ltLo) (hlt : ltLo ≤ unLo) (hu : unLo = unHi + 1)
    (hug : unHi ≤ gtHi) (hgl : ltLo ≤ gtHi) (hgh : gtHi ≤ hi)
    (hE : ∀ x : Nat, lo ≤ x → (x : Int) < ltLo → key q[x]! = med)
    (hL : ∀ x : Nat, ltLo ≤ x → (x : Int) < unLo → key q[x]! < med)
    (hC : ∀ x : Nat, unHi < x → x ≤ gtHi → med < key q[x]!)
    (hD : ∀ x : Nat, gtHi < x → x ≤ hi → key q[x]! = med) :
    let r := swaps q lo hi unLo ltLo unHi gtHi
    r.size = q.size ∧ r.Perm q ∧ SameIn q r lo hi ∧ (∀ x, (x < lo ∨ hi < x) → r[x]! = q[x]!) ∧
      (∀ x : Nat, lo ≤ x → (x : Int) < lo + (unLo - ltLo) → key r[x]! < med) ∧
      (∀ x : Nat, (lo : Int) + (unLo - ltLo) ≤ x → (x : Int) ≤ hi - (gtHi - unHi) →
        key r[x]! = med) ∧
      (∀ x : Nat, (hi : Int) - (gtHi - unHi) < x → x ≤ hi → med < key r[x]!) := by
  obtain ⟨U, rfl⟩ : ∃ U : Nat, unLo = U := ⟨unLo.toNat, by omega⟩
  obtain ⟨T, rfl⟩ : ∃ T : Nat, ltLo = T := ⟨ltLo.toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = min ((T : Int) - lo) ((U : Int) - T) :=
    ⟨(min ((T : Int) - lo) ((U : Int) - T)).toNat, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) = min ((hi : Int) - gtHi) (gtHi - unHi) :=
    ⟨(min ((hi : Int) - gtHi) (gtHi - unHi)).toNat, by omega⟩
  have hn1 : n ≤ T - lo := by omega
  have hn2 : n ≤ U - T := by omega
  have hn3 : n = T - lo ∨ n = U - T := by omega
  have hm1 : (m : Int) ≤ hi - gtHi := by omega
  have hm2 : (m : Int) ≤ gtHi - unHi := by omega
  have hm3 : (m : Int) = hi - gtHi ∨ (m : Int) = gtHi - unHi := by omega
  have hsw : swaps q lo hi U T unHi gtHi =
      swapBlock (swapBlock q lo (U - n : Nat) n) U (hi + 1 - m : Nat) m := by
    unfold swaps
    dsimp only
    rw [← hn, ← hm, Int.toNat_natCast, Int.toNat_natCast,
      show (U : Int) - (n : Int) = ((U - n : Nat) : Int) by omega,
      show (hi : Int) - (m : Int) + 1 = ((hi + 1 - m : Nat) : Int) by omega]
  show (swaps q lo hi U T unHi gtHi).size = q.size ∧ _
  rw [hsw]
  have hs1 := swapBlock_spec q lo (U - n) n (by omega) (by omega)
  have hg1 := swapBlock_get q lo (U - n) n (by omega) (by omega)
  have hsz1 : (swapBlock q lo ((U - n : Nat) : Int) n).size = q.size := hs1.1
  have hs2 := swapBlock_spec (swapBlock q lo ((U - n : Nat) : Int) n) U (hi + 1 - m) m (by omega)
    (by omega)
  have hg2 := swapBlock_get (swapBlock q lo ((U - n : Nat) : Int) n) U (hi + 1 - m) m (by omega)
    (by omega)
  refine ⟨hs2.1.trans hsz1, hs2.2.1.trans hs1.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sameIn_swapBlock q lo (U - n) n lo hi (by omega) (by omega) le_rfl (by omega)).trans
      (sameIn_swapBlock _ U (hi + 1 - m) m lo hi (by omega) (by omega) (by omega) (by omega))
  · intro x hx
    rw [hs2.2.2.2 x (by omega), hs1.2.2.2 x (by omega)]
  · intro x hx1 hx2
    rw [hg2 x]
    simp only [hg1]
    split_ifs <;>
    first
      | omega
      | exact hL _ (by omega) (by omega)
  · intro x hx1 hx2
    rw [hg2 x]
    simp only [hg1]
    split_ifs <;>
    first
      | omega
      | exact hE _ (by omega) (by omega)
      | exact hD _ (by omega) (by omega)
      | (obtain h | h : (x : Int) < T ∨ gtHi < (x : Int) := by omega
         · exact hE _ (by omega) h
         · exact hD _ h (by omega))
  · intro x hx1 hx2
    rw [hg2 x]
    simp only [hg1]
    split_ifs <;>
    first
      | omega
      | exact hC _ (by omega) (by omega)

end Bzip2.Proofs.Compress.MainSort.Partition

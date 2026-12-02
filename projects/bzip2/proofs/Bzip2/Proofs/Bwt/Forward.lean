import Bzip2.Oracle.Compress.Bwt
import Bzip2.Proofs.Bwt.Rotations
import Bzip2.Proofs.Bwt.Sort

/-!
# The oracle's forward transform meets the spec

`Bzip2.Oracle.Compress.Bwt.bwt block` transforms a block through its root: `rootSize` finds a
length `d` that divides the size `n` of `block` and is a period of it (`rootSize_spec`, as
`IsRoot`), `sortRotations` sorts the rotations of the root `w` (`Sort.sortRotations_spec`), and
`lastColumn` writes the byte before each sorted rotation of `w`, `n / d` times each
(`lastColumn_data`). `bwt_eq_spec` says that this is the spec's `Spec.Bwt.bwt` of the block,
and that the returned `origPtr` points at the block in the spec's sorted rotations
(`Spec.Bwt.IsOrigPtr`): the rotations of `block` are those of `w` repeated, each of them
`n / d` times, in the same order. The empty block gives the empty column.

That `d` is the shortest root does not matter here: any period that divides the size gives
the same column. The C code (`BZ2_blockSort`, `blocksort.c:1031-1089`) sorts with
`fallbackSort` or `mainSort` instead (`blocksort.c:1044-1081`), and takes as `origPtr` the row
where its sort put the rotation at index 0 (`blocksort.c:1083-1086`), which among equal
rotations of a periodic block need not be the first; the spec allows any of them, and the C
library's choice is not proved here.
-/

namespace Bzip2.Proofs.Bwt.Forward

open Bzip2 Bzip2.Oracle.Compress.Bwt Bzip2.Proofs.Bwt.CountingSort Bzip2.Proofs.Bwt.Prefixes
open Bzip2.Proofs.Bwt.Sort Bzip2.Proofs.Bwt.Loops

/-! ### Bytes -/

theorem get!_eq_getElem (b : ByteArray) (i : Nat) (hi : i < b.size) : b.get! i = b[i] := by
  rcases b with ⟨d⟩
  have hi' : i < d.size := hi
  simp [ByteArray.get!, getElem!_pos d i hi', ByteArray.getElem_eq_getElem_data]

theorem get!_eq_getElem_toList (b : ByteArray) (i : Nat) (hi : i < b.data.toList.length) :
    b.get! i = b.data.toList[i] := by
  rcases b with ⟨d⟩
  have hi' : i < d.size := by simpa using hi
  simp [ByteArray.get!, getElem!_pos d i hi']

theorem get!_extract (b : ByteArray) (s e i : Nat) (he : e ≤ b.size) (hi : i < e - s) :
    (b.extract s e).get! i = b.get! (s + i) := by
  have hsz : (b.extract s e).size = e - s := by
    rw [ByteArray.size_extract, Nat.min_eq_left he]
  rw [get!_eq_getElem _ i (by omega), ByteArray.getElem_extract,
    get!_eq_getElem b (s + i) (by omega)]

/-! ### Periods and roots -/

/-- `block` is its own rotation by `d`: every byte equals the one `d` further on. -/
def ShiftPeriod (block : ByteArray) (d : Nat) : Prop :=
  ∀ i, i + d < block.size → block.get! (i + d) = block.get! i

theorem hasPeriod_spec (block : ByteArray) (d : Nat) (h : hasPeriod block d = true) :
    ShiftPeriod block d := by
  intro i hi
  unfold hasPeriod at h
  have he : block.extract d block.size = block.extract 0 (block.size - d) := beq_iff_eq.1 h
  have h1 := get!_extract block d block.size i (Nat.le_refl _) (by omega)
  have h2 := get!_extract block 0 (block.size - d) i (by omega) (by omega)
  rw [he, h2] at h1
  rw [Nat.add_comm i d, ← h1, Nat.zero_add]

theorem ShiftPeriod.get!_mod {block : ByteArray} {d : Nat} (h : ShiftPeriod block d)
    (hd : 0 < d) : ∀ i, i < block.size → block.get! i = block.get! (i % d) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hid : i < d
    · rw [Nat.mod_eq_of_lt hid]
    · have h1 := h (i - d) (by omega)
      rw [show i - d + d = i by omega] at h1
      rw [h1, ih (i - d) (by omega) (by omega), ← Nat.mod_eq_sub_mod (show d ≤ i by omega)]

/-- `d` is the length of a root of `block`, which is then `n / d` copies of its first `d` bytes:
a positive period that divides the size. -/
def IsRoot (block : ByteArray) (d : Nat) : Prop :=
  0 < d ∧ d ∣ block.size ∧ ShiftPeriod block d

/-- What the loops of `rootSize` keep: `d` is a root, and the rest `m` of the size still to
factor divides it. -/
def RootInv (block : ByteArray) (d m : Nat) : Prop :=
  0 < d ∧ d ∣ block.size ∧ 0 < m ∧ m ∣ d ∧ ShiftPeriod block d

theorem RootInv.div_m {block : ByteArray} {d m q : Nat} (h : RootInv block d m) (hq : 2 ≤ q)
    (hqm : q ∣ m) : RootInv block d (m / q) := by
  obtain ⟨hd, hdn, hm, hmd, hper⟩ := h
  exact ⟨hd, hdn, Nat.div_pos (Nat.le_of_dvd hm hqm) (by omega),
    Nat.dvd_trans (Nat.div_dvd_of_dvd hqm) hmd, hper⟩

theorem RootInv.div_both {block : ByteArray} {d m q : Nat} (h : RootInv block d m)
    (hq : 2 ≤ q) (hqm : q ∣ m) (hqd : q ∣ d) (hp : hasPeriod block (d / q) = true) :
    RootInv block (d / q) (m / q) := by
  obtain ⟨hd, hdn, hm, hmd, -⟩ := h
  exact ⟨Nat.div_pos (Nat.le_of_dvd hd hqd) (by omega), Nat.dvd_trans (Nat.div_dvd_of_dvd hqd) hdn,
    Nat.div_pos (Nat.le_of_dvd hm hqm) (by omega), Nat.div_dvd_div hqm hmd,
    hasPeriod_spec block _ hp⟩

/-- `rootSize` returns the length of a root of a nonempty block. -/
theorem rootSize_spec (block : ByteArray) (hn : 0 < block.size) :
    IsRoot block (rootSize block) := by
  unfold rootSize
  simp only [Id.run_bind]
  generalize hX : (forIn (m := Id) Lean.Loop.mk (block.size, block.size, 2) _) = X
  have hXinv : RootInv block X.run.1 X.run.2.1 := by
    rw [← hX]
    refine while_inv (β := Nat × Nat × Nat) _ (fun s => RootInv block s.1 s.2.1 ∧ 2 ≤ s.2.2)
      (fun s => block.size + 1 - s.2.2) (fun s => RootInv block s.1 s.2.1) ?step _ ?start
    case start =>
      exact ⟨⟨hn, Nat.dvd_refl _, hn, Nat.dvd_refl _, fun i hi => absurd hi (by omega)⟩,
        Nat.le_refl 2⟩
    rintro ⟨d, m, q⟩ ⟨hI, hq⟩
    simp only at hI hq ⊢
    have hmn : m ≤ block.size := Nat.le_of_dvd hn (Nat.dvd_trans hI.2.2.2.1 hI.2.1)
    by_cases hqm : q * q ≤ m
    · rw [ite_eq_left hqm]
      have hqq : q ≤ q * q := Nat.le_mul_self q
      by_cases hmq : (m % q == 0) = true
      · rw [ite_eq_left hmq]
        generalize hY : (forIn (m := Id) Lean.Loop.mk (d, m) _) = Y
        have hYinv : RootInv block Y.run.1 Y.run.2 := by
          rw [← hY]
          refine while_inv (β := Nat × Nat) _ (fun s => RootInv block s.1 s.2) (fun s => s.2)
            (fun s => RootInv block s.1 s.2) ?_ _ hI
          rintro ⟨d', m'⟩ hI'
          simp only at hI' ⊢
          by_cases hmq' : (m' % q == 0) = true
          · rw [ite_eq_left hmq']
            have hqm' : q ∣ m' := Nat.dvd_of_mod_eq_zero (by simpa using hmq')
            have hlt : m' / q < m' := Nat.div_lt_self hI'.2.2.1 (by omega)
            by_cases hb : (d' % q == 0 && hasPeriod block (d' / q)) = true
            · rw [ite_eq_left hb]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              exact ⟨hI'.div_both hq hqm' (Nat.dvd_of_mod_eq_zero hb.1) hb.2, hlt⟩
            · rw [ite_eq_right hb]
              exact ⟨hI'.div_m hq hqm', hlt⟩
          · rw [ite_eq_right hmq']
            exact hI'
        simp only [Id.run_bind, Id.run_pure]
        exact ⟨⟨hYinv, by omega⟩, by omega⟩
      · rw [ite_eq_right hmq]
        simp only [Id.run_pure]
        exact ⟨⟨hI, by omega⟩, by omega⟩
    · rw [ite_eq_right hqm]
      exact hI
  obtain ⟨hd, hdn, hm, hmd, hper⟩ := hXinv
  split
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨Nat.div_pos (Nat.le_of_dvd hd hmd) hm, Nat.dvd_trans (Nat.div_dvd_of_dvd hmd) hdn,
      hasPeriod_spec block _ hb.2⟩
  · exact ⟨hd, hdn, hper⟩

/-! ### The last column -/

/-- The byte before the rotation at `p[r]` of `root` (of size `d`), cyclically: the last byte
of that rotation. -/
def lastByte (root : ByteArray) (d : Nat) (p : Array Nat) (r : Nat) : UInt8 :=
  root.get! (if p[r]! == 0 then d - 1 else p[r]! - 1)

theorem repeatByte_data (out : ByteArray) (x : UInt8) (r : Nat) :
    (repeatByte out x r).data.toList = out.data.toList ++ List.replicate r x := by
  induction r generalizing out with
  | zero => simp [repeatByte]
  | succ r ih =>
    rw [repeatByte, ih]
    simp [ByteArray.data_push, List.replicate_succ]

theorem map_range'_div (f : Nat → UInt8) (reps i : Nat) :
    (List.range' (i * reps) reps).map (fun t => f (t / reps)) = List.replicate reps (f i) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [List.mem_map, List.mem_range'_1] at hb
  obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hb
  rw [Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)]

/-- `lastColumn` from row `i` on appends the last bytes of the rows `i .. d - 1`, `reps` times
each. -/
theorem lastColumn_data (root : ByteArray) (reps d : Nat) (p : Array Nat) :
    ∀ m i (out : ByteArray), d - i = m → (lastColumn root reps d i p out).data.toList =
      out.data.toList ++ (List.range' (i * reps) ((d - i) * reps)).map
        (fun t => lastByte root d p (t / reps)) := by
  intro m
  induction m with
  | zero =>
    intro i out hm
    rw [lastColumn, ite_eq_right (by omega : ¬ i < d), hm]
    simp
  | succ m ih =>
    intro i out hm
    rw [lastColumn, ite_eq_left (by omega : i < d)]
    dsimp only
    rw [ih (i + 1) _ (by omega), repeatByte_data, List.append_assoc]
    congr 1
    have h1 : (i + 1) * reps = i * reps + 1 * reps := by rw [Nat.one_mul, Nat.succ_mul]
    have h2 : (d - i) * reps = reps + (d - (i + 1)) * reps := by
      rw [show d - i = (d - (i + 1)) + 1 by omega, Nat.succ_mul, Nat.add_comm]
    rw [h1, h2, ← List.range'_append, List.map_append, map_range'_div _ reps i]
    rfl

/-! ### The transform -/

/-- The rotations of a block with a root of length `d`, as byte strings, are compared by the
cyclic prefixes of the root. -/
theorem key_rotation (block : ByteArray) (d : Nat) (hroot : IsRoot block d)
    (hn : 0 < block.size) (x : Nat) :
    Spec.Bwt.key (Spec.Bwt.rotation block.data.toList x) =
      pre (block.extract 0 d) block.size x := by
  obtain ⟨hd, hdn, hper⟩ := hroot
  have hdle : d ≤ block.size := Nat.le_of_dvd hn hdn
  have hw : (block.extract 0 d).size = d := by
    rw [ByteArray.size_extract, Nat.min_eq_left hdle, Nat.sub_zero]
  have hlen : block.data.toList.length = block.size := by simp
  apply List.ext_getElem (by simp [Spec.Bwt.key, Spec.Bwt.rotation, length_pre])
  intro t h1 h2
  have ht : t < block.size := by simpa [length_pre] using h2
  simp only [Spec.Bwt.key, Spec.Bwt.rotation, List.getElem_map, List.getElem_rotate, pre,
    List.getElem_range]
  rw [hw, get!_extract block 0 d _ hdle (by have := Nat.mod_lt (x + t) hd; omega),
    Nat.zero_add, ← get!_eq_getElem_toList, hlen, hper.get!_mod hd _ (Nat.mod_lt _ hn),
    Nat.mod_mod_of_dvd _ hdn, Nat.add_comm t x]

theorem last_index (n d x : Nat) (hn : 0 < n) (hdn : d ∣ n) (hx : x < d) :
    (n - 1 + x) % d = if x = 0 then d - 1 else x - 1 := by
  obtain ⟨r, rfl⟩ := hdn
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp at hn
    · exact h
  have he : d * r - 1 + x = (d - 1 + x) + d * (r - 1) := by
    have : d * r = d * (r - 1) + d := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
    omega
  rw [he, Nat.add_mul_mod_self_left]
  split_ifs with h0
  · subst h0
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show d - 1 + x = (x - 1) + d * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

/-- The oracle's forward transform is the spec's, and its `origPtr` points at the block in the
spec's sorted rotations. -/
theorem bwt_eq_spec (block : ByteArray) :
    (bwt block).1.data.toList = Spec.Bwt.bwt block.data.toList ∧
      (0 < block.size → Spec.Bwt.IsOrigPtr block.data.toList (bwt block).2) := by
  by_cases hn0 : block.size = 0
  · have hb : block.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hn0)
    have he : bwt block = (ByteArray.empty, 0) := by
      unfold bwt
      simp [hn0]
    rw [he, hb]
    exact ⟨rfl, fun h => absurd h (by omega)⟩
  have hn : 0 < block.size := by omega
  have hroot := rootSize_spec block hn
  have hbwt : bwt block = (lastColumn (block.extract 0 (rootSize block))
      (block.size / rootSize block) (rootSize block) 0
      (sortRotations (block.extract 0 (rootSize block))).1
      (ByteArray.emptyWithCapacity block.size),
      (sortRotations (block.extract 0 (rootSize block))).2[0]! *
        (block.size / rootSize block)) := by
    unfold bwt
    rw [ite_eq_right (by simpa using hn0)]
    rfl
  rw [hbwt]
  have hkey := key_rotation block _ hroot hn
  obtain ⟨hd, hdn, hper⟩ := hroot
  generalize rootSize block = d at hd hdn hper hkey ⊢
  set n := block.size with hn_def
  set w := block.extract 0 d with hw_def
  set b := block.data.toList with hb_def
  have hdle : d ≤ n := Nat.le_of_dvd hn hdn
  have hw : w.size = d := by
    rw [hw_def, ByteArray.size_extract, Nat.min_eq_left hdle, Nat.sub_zero]
  have hblen : b.length = n := by simp [hb_def, hn_def]
  obtain ⟨hpperm, hpsorted, hc0, hc0eq⟩ := sortRotations_spec w (by rw [hw]; exact hd)
  generalize sortRotations w = pc at hpperm hpsorted hc0 hc0eq ⊢
  obtain ⟨p, c⟩ := pc
  simp only at hpperm hpsorted hc0 hc0eq ⊢
  have hpre_n : ∀ x y, pre w d x ≤ pre w d y → pre w n x ≤ pre w n y := by
    intro x y h
    rw [← hw] at h
    exact pre_le_of_full w (by rw [hw]; exact hd) (by rw [hw]; exact hdle) x y h
  rw [hw] at hpperm hpsorted hc0 hc0eq
  set reps := n / d
  have hreps : 0 < reps := Nat.div_pos hdle hd
  have hnd : n = d * reps := (Nat.mul_div_cancel' hdn).symm
  have hdiv : ∀ i, i < n → i / reps < d := fun i hi =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  -- the sorted rotations of the block: those of the root, each `reps` times
  have hsr : Spec.Bwt.sortedRotations b =
      (List.range n).map (fun i => Spec.Bwt.rotation b p[i / reps]!) := by
    apply Rotations.eq_sortedRotations
    · let P : Nat → Nat := fun i => p[i / reps]! + d * (i % reps)
      have hPmod : ∀ i, i < n → P i % d = p[i / reps]! := by
        intro i hi
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hpperm.1 _ (hdiv i hi))]
      have hPdiv : ∀ i, i < n → P i / d = i % reps := by
        intro i hi
        rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (hpperm.1 _ (hdiv i hi)),
          Nat.zero_add]
      have hP : IsPerm n P := by
        constructor
        · intro i hi
          have h1 : p[i / reps]! < d := hpperm.1 _ (hdiv i hi)
          have h2 : i % reps + 1 ≤ reps := Nat.mod_lt _ hreps
          calc P i < d + d * (i % reps) := by simp only [P]; omega
            _ = d * (i % reps + 1) := by rw [Nat.mul_succ, Nat.add_comm]
            _ ≤ d * reps := Nat.mul_le_mul_left _ h2
            _ = n := hnd.symm
        · intro i j hi hj hij
          have h1 : i / reps = j / reps :=
            hpperm.2 _ _ (hdiv i hi) (hdiv j hj)
              (by show p[i / reps]! = p[j / reps]!; rw [← hPmod i hi, ← hPmod j hj, hij])
          have h2 : i % reps = j % reps := by rw [← hPdiv i hi, ← hPdiv j hj, hij]
          rw [← Nat.div_add_mod i reps, ← Nat.div_add_mod j reps, h1, h2]
      have hrot : ∀ i, i < n → Spec.Bwt.rotation b (P i) = Spec.Bwt.rotation b p[i / reps]! := by
        intro i hi
        apply Rotations.key_injective
        rw [hkey, hkey, ← pre_mod w n (P i), hw, hPmod i hi]
      have hmap : (List.range n).map (fun i => Spec.Bwt.rotation b p[i / reps]!) =
          ((List.range n).map P).map (Spec.Bwt.rotation b) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact (hrot i (List.mem_range.1 hi)).symm
      rw [hmap, hblen]
      exact hP.map_perm.map _
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro i j _ hj hij
      have hj' := List.mem_range.1 hj
      have hle := hpre_n _ _ (hpsorted (i / reps) (j / reps)
        (Nat.div_le_div_right (le_of_lt hij)) (hdiv j hj'))
      show ¬ Spec.Bwt.key (Spec.Bwt.rotation b p[j / reps]!) <
        Spec.Bwt.key (Spec.Bwt.rotation b p[i / reps]!)
      rw [hkey, hkey]
      exact not_lt.2 hle
  refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
  · -- the last column
    rw [lastColumn_data w reps d p _ 0 _ rfl, Spec.Bwt.bwt, hsr, List.map_map,
      Nat.sub_zero, Nat.zero_mul, ← hnd, ← List.range_eq_range']
    simp only [ByteArray.emptyWithCapacity]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.1 hi
    have hpi : p[i / reps]! < d := hpperm.1 _ (hdiv i hi')
    simp only [Function.comp, lastByte, Spec.Bwt.rotation]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_rotate, hblen,
      List.getElem?_eq_getElem (by rw [List.length_rotate, hblen]; omega), Option.getD_some,
      List.getElem_rotate, ← get!_eq_getElem_toList, hblen,
      hper.get!_mod hd _ (Nat.mod_lt _ hn), Nat.mod_mod_of_dvd _ hdn,
      last_index n d _ hn ⟨reps, hnd⟩ hpi]
    have hw' : ∀ j, j < d → w.get! j = block.get! j := by
      intro j hj
      rw [hw_def, get!_extract block 0 d j hdle (by omega), Nat.zero_add]
    by_cases h0 : p[i / reps]! = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [hw' _ (by omega)]
    · have h0' : (p[i / reps]! == 0) = false := by simpa using h0
      simp only [h0, h0', ↓reduceIte, Bool.false_eq_true]
      rw [hw' _ (by omega)]
  · -- `origPtr` is in range
    rw [hblen, hnd]
    exact Nat.mul_lt_mul_of_pos_right hc0 hreps
  · -- the block sits there
    have hlt : c[0]! * reps < n := by
      rw [hnd]
      exact Nat.mul_lt_mul_of_pos_right hc0 hreps
    rw [hsr, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
      Nat.mul_div_cancel _ hreps]
    congr 1
    apply Rotations.key_injective
    have h0 : Spec.Bwt.rotation b 0 = b := List.rotate_zero b
    rw [hkey, ← h0, hkey]
    rw [← hw] at hc0eq
    exact pre_eq_of_full w (by rw [hw]; exact hd) n _ _ hc0eq

end Bzip2.Proofs.Bwt.Forward

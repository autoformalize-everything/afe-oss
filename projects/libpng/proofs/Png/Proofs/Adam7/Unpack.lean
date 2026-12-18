import Png.Decoder.Scanline
import Png.Spec.Scanline

/-!
# Proofs: the decoder's loops over the bytes of a scanline

`Png.Decoder.Scanline.unpackRow` reads the samples of a reconstructed scanline with two tail
recursive loops over its bytes: `unpackBits` for the depths 1, 2 and 4, which takes the
`8 / depth` samples of a byte at once, and `unpackBytes` for the depths 8 (`wide = false`, a byte
per sample) and 16 (`wide = true`, two bytes per sample, most significant first). The spec's
`Png.Spec.Scanline.unpackRow` maps `Png.Spec.Scanline.sample` over the sample numbers. This
module proves that each loop appends the spec's samples to those it has read
(`png-3.md §7.2`: samples of less than a byte are packed leftmost sample in the high-order bits,
16-bit samples are most significant byte first):

* `unpackBits_eq_map_sample`: at depth 1, 2 or 4, the `i`-th group of `depth` bits of a byte,
  from its most significant bit, is the spec's sample `i` of a row that starts with that byte
  (`sample_cons_of_lt`), and the spec's sample `8 / depth + i` of a row is its sample `i` without
  the first byte (`sample_cons_add`).
* `unpackBytes_false_eq_map_sample` and `unpackBytes_true_eq_map_sample`: at depth 8 sample `i`
  is byte `i`, at depth 16 the bytes `2 * i` and `2 * i + 1`.

The module follows no C source: both sides are Lean definitions written from the standard.

## Edge cases

* A row with fewer bytes than its samples need gives zeros for the samples it has no bytes for,
  on both sides (`sample_nil`), and a 16-bit sample whose low byte is missing reads it as 0.
* The padding bits after the last sample are not read on either side: the loops stop after
  `count` samples, and the spec reads only samples below `count`.
* The statements hold for the five bit depths of `png-3.md §11.2.1`. For any other depth and a
  nonzero number of samples the two `unpackRow`s differ (`Png.Proofs.Adam7`).
-/

namespace Png.Proofs.Adam7.Unpack

open Png.Spec.Scanline (sample)

/-- A row with no bytes reads as zeros, at every depth. -/
theorem sample_nil (d i : Nat) : sample d [] i = 0 := by
  unfold sample
  rw [List.getD_nil, List.getD_nil, List.getD_nil, List.getD_nil, UInt8.toNat_zero,
    Nat.zero_shiftRight, Nat.zero_mod]
  split_ifs <;> rfl

/-- The first `n` samples of a row with no bytes are `n` zeros. -/
theorem map_sample_nil (d n : Nat) : (List.range n).map (sample d []) = List.replicate n 0 := by
  rw [show sample d [] = fun _ => 0 from funext (sample_nil d), List.map_const',
    List.length_range]

/-- At depth 1, 2 or 4, the first `8 / d` samples of a row are the groups of `d` bits of its first
byte, from the most significant bit. -/
theorem sample_cons_of_lt {d : Nat} (hd : d = 1 ∨ d = 2 ∨ d = 4) (b : UInt8)
    (rest : List UInt8) {i : Nat} (hi : i < 8 / d) :
    sample d (b :: rest) i = (b.toNat >>> (8 - d * (i + 1))) % 2 ^ d := by
  have h1 : i * d / 8 = 0 := by rcases hd with rfl | rfl | rfl <;> omega
  have h2 : 8 - d - i * d % 8 = 8 - d * (i + 1) := by rcases hd with rfl | rfl | rfl <;> omega
  have h3 : ¬ 16 ≤ d := by omega
  have h4 : ¬ 8 ≤ d := by omega
  simp only [sample, h3, h4, ↓reduceIte, h1, h2, List.getD_cons_zero]

/-- At depth 1, 2 or 4, the samples of a row after the first `8 / d` are those of the row without
its first byte. -/
theorem sample_cons_add {d : Nat} (hd : d = 1 ∨ d = 2 ∨ d = 4) (b : UInt8)
    (rest : List UInt8) (i : Nat) :
    sample d (b :: rest) (8 / d + i) = sample d rest i := by
  have h1 : (8 / d + i) * d / 8 = i * d / 8 + 1 := by rcases hd with rfl | rfl | rfl <;> omega
  have h2 : (8 / d + i) * d % 8 = i * d % 8 := by rcases hd with rfl | rfl | rfl <;> omega
  have h3 : ¬ 16 ≤ d := by omega
  have h4 : ¬ 8 ≤ d := by omega
  simp only [sample, h3, h4, ↓reduceIte, h1, h2, List.getD_cons_succ]

/-- At depth 1, 2 or 4, the decoder's loop over the bytes appends the spec's first `count`
samples of the row to the samples `acc` it has read (latest first). -/
theorem unpackBits_eq_map_sample {d : Nat} (hd : d = 1 ∨ d = 2 ∨ d = 4) :
    ∀ (row : List UInt8) (count : Nat) (acc : List Nat),
      Png.Decoder.Scanline.unpackBits d count row acc =
        acc.reverse ++ (List.range count).map (sample d row)
  | _, 0, acc => by simp [Png.Decoder.Scanline.unpackBits]
  | [], count + 1, acc => by
    rw [Png.Decoder.Scanline.unpackBits.eq_2 _ _ _ (by omega), map_sample_nil]
  | b :: rest, count + 1, acc => by
    rw [Png.Decoder.Scanline.unpackBits.eq_3 _ _ _ _ _ (by omega),
      unpackBits_eq_map_sample hd rest, List.reverse_append, List.reverse_reverse,
      List.append_assoc]
    congr 1
    -- The first `min (8 / d) (count + 1)` samples come from `b`, the others from `rest`.
    have hn : min (8 / d) (count + 1) ≤ count + 1 := Nat.min_le_right _ _
    conv_rhs => rw [show count + 1 = min (8 / d) (count + 1) +
      (count + 1 - min (8 / d) (count + 1)) by omega, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      exact (sample_cons_of_lt hd b rest (lt_of_lt_of_le hi (Nat.min_le_left _ _))).symm
    · rcases Nat.lt_or_ge (count + 1) (8 / d) with hlt | hge
      · rw [Nat.min_eq_right hlt.le, Nat.sub_self]
        rfl
      · rw [Nat.min_eq_left hge]
        apply List.map_congr_left
        intro i _
        exact (sample_cons_add hd b rest i).symm

/-- At depth 8, the decoder's loop over the bytes appends the spec's first `count` samples of the
row, a byte each, to the samples `acc` it has read (latest first). -/
theorem unpackBytes_false_eq_map_sample :
    ∀ (count : Nat) (row : List UInt8) (acc : List Nat),
      Png.Decoder.Scanline.unpackBytes false count row acc =
        acc.reverse ++ (List.range count).map (sample 8 row)
  | 0, _, acc => by simp [Png.Decoder.Scanline.unpackBytes]
  | count + 1, [], acc => by
    rw [Png.Decoder.Scanline.unpackBytes.eq_2 _ _ _ (by omega), map_sample_nil]
  | count + 1, [b], acc => by
    rw [Png.Decoder.Scanline.unpackBytes.eq_3, unpackBytes_false_eq_map_sample count,
      map_sample_nil, List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : sample 8 [b] ∘ Nat.succ = fun _ => 0 := by
      funext i
      simp [sample]
    rw [e, List.map_const', List.length_range]
    simp [sample]
  | count + 1, b :: c :: rest, acc => by
    rw [Png.Decoder.Scanline.unpackBytes.eq_4, ite_eq_right (by decide),
      unpackBytes_false_eq_map_sample count, List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : sample 8 (b :: c :: rest) ∘ Nat.succ = sample 8 (c :: rest) := by
      funext i
      simp [sample]
    rw [e]
    simp [sample]

/-- At depth 16, the decoder's loop over the bytes appends the spec's first `count` samples of the
row, two bytes each, most significant first, to the samples `acc` it has read (latest first). -/
theorem unpackBytes_true_eq_map_sample :
    ∀ (count : Nat) (row : List UInt8) (acc : List Nat),
      Png.Decoder.Scanline.unpackBytes true count row acc =
        acc.reverse ++ (List.range count).map (sample 16 row)
  | 0, _, acc => by simp [Png.Decoder.Scanline.unpackBytes]
  | count + 1, [], acc => by
    rw [Png.Decoder.Scanline.unpackBytes.eq_2 _ _ _ (by omega), map_sample_nil]
  | count + 1, [b], acc => by
    rw [Png.Decoder.Scanline.unpackBytes.eq_3, unpackBytes_true_eq_map_sample count,
      map_sample_nil, List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : sample 16 [b] ∘ Nat.succ = fun _ => 0 := by
      funext i
      simp [sample]
    rw [e, List.map_const', List.length_range]
    simp [sample]
  | count + 1, b :: c :: rest, acc => by
    rw [Png.Decoder.Scanline.unpackBytes.eq_4, ite_eq_left rfl,
      unpackBytes_true_eq_map_sample count, List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : sample 16 (b :: c :: rest) ∘ Nat.succ = sample 16 rest := by
      funext i
      have h1 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      simp only [Function.comp_apply, Nat.succ_eq_add_one, sample, le_refl, ↓reduceIte, h1,
        List.getD_cons_succ]
    rw [e]
    simp [sample]

end Png.Proofs.Adam7.Unpack

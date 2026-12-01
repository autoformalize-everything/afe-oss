import Bzip2.Spec.MtfRle2
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Nodup

/-!
# MTF/RUNA-RUNB: the specification's decoder step by step, and its roundtrip

Facts about `Bzip2.Spec.MtfRle2.decodeAux` one symbol at a time (`decodeAux_run`,
`decodeAux_eob`, `decodeAux_mtf`, `decodeAux_flush`), which the proofs about the oracle's
decoder and encoder use, and the roundtrip of the specification itself: decoding `encode block`
with the block's used bytes gives the block back (`decode_encode`).

A run of `z` zeros is written in bijective base 2, least significant digit first
(`compress.c:174-186`). The decoder reads the digits with the place values `1, 2, 4, ...` and
rejects a digit whose place value has reached `2 * 1024 * 1024` (`decompress.c:396`), so the
digits of a run read from the place value `N` are accepted when `(z + 1) * N < 2 * runLimit`
(`decodeAux_runDigits`). For the roundtrip the block must fit in `maxBlock level` bytes for a
level up to 9: it then has at most 900000 bytes, and none of its runs comes near that bound.
The move-to-front list may hold bytes that the block does not use, as long as it holds each
byte once and every byte of the block (`decode_rle2Aux`): `generateMTFValues` starts from the
list of the bytes marked in `inUse` (`compress.c:154`, `compress.c:161`).
-/

namespace Bzip2.Proofs.Rle.MtfCode

open Bzip2.Spec.MtfRle2

/-! ### The decoder, one symbol at a time -/

theorem decodeAux_run (L E : Nat) (order acc : List UInt8) (es N s : Nat) (ss : List Nat)
    (hs : s < 2) :
    decodeAux L E order acc es N (s :: ss) =
      if N ≥ runLimit then .error .dataError
      else decodeAux L E order acc (es + (s + 1) * N) (2 * N) ss := by
  have : s = RUNA ∨ s = RUNB := by simp only [RUNA, RUNB]; omega
  simp [decodeAux, this]

theorem decodeAux_eob (L E : Nat) (order acc : List UInt8) (N : Nat) (ss : List Nat)
    (hE : 2 ≤ E) : decodeAux L E order acc 0 N (E :: ss) = .ok acc := by
  have : ¬ (E = RUNA ∨ E = RUNB) := by simp only [RUNA, RUNB]; omega
  simp [decodeAux, this, flushRun, bind, Except.bind]

theorem decodeAux_mtf (L E : Nat) (order acc : List UInt8) (N s : Nat) (ss : List Nat)
    (hs2 : 2 ≤ s) (hsE : s ≠ E) (hs : s - 1 < order.length) :
    decodeAux L E order acc 0 N (s :: ss) =
      if L ≤ acc.length then .error .dataError
      else decodeAux L E (order[s - 1] :: order.eraseIdx (s - 1)) (acc ++ [order[s - 1]]) 0 1
        ss := by
  have : ¬ (s = RUNA ∨ s = RUNB) := by simp only [RUNA, RUNB]; omega
  simp [decodeAux, this, flushRun, hsE, hs, bind, Except.bind]

theorem decodeAux_flush (L E : Nat) (u : UInt8) (rest acc : List UInt8) (es N s : Nat)
    (ss : List Nat) (hs2 : 2 ≤ s) (hes : 0 < es) :
    decodeAux L E (u :: rest) acc es N (s :: ss) =
      if acc.length + es ≤ L then
        decodeAux L E (u :: rest) (acc ++ List.replicate es u) 0 1 (s :: ss)
      else .error .dataError := by
  have : ¬ (s = RUNA ∨ s = RUNB) := by simp only [RUNA, RUNB]; omega
  have hes' : es ≠ 0 := by omega
  by_cases hlim : acc.length + es ≤ L
  · simp [decodeAux, this, flushRun, hes', hlim, bind, Except.bind]
  · simp [decodeAux, this, flushRun, hes', hlim, bind, Except.bind]

theorem runLimit_le_iff (e : Nat) : runLimit ≤ 2 ^ e ↔ 21 ≤ e := by
  constructor
  · intro h
    by_contra hlt
    have : 2 ^ e < 2 ^ 21 := Nat.pow_lt_pow_right (by decide) (by omega)
    exact absurd h (by unfold runLimit; omega)
  · intro h
    exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h)

/-! ### Lists -/

theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.map f).eraseIdx k = (l.eraseIdx k).map f := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => cases k <;> simp [ih]

theorem take_eraseIdx {α : Type} (l : List α) (n k : Nat) (h : k ≤ n) :
    (l.eraseIdx k).take n = (l.take (n + 1)).eraseIdx k := by
  induction l generalizing n k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases n with
      | zero => omega
      | succ n => simp [ih n k (by omega)]

/-! ### The zero-run code -/

/-- The digits of a run of `z` zeros, read from the place value `N`, add `z * N` to the run:
the decoder is then before the symbols that follow, with some place value `N'`. The digits are
accepted when `(z + 1) * N < 2 * runLimit`, that is, when no digit has the place value
`runLimit` or more. -/
theorem decodeAux_runDigits (L E : Nat) (order acc : List UInt8) (rest : List Nat) (z : Nat) :
    ∀ (es N : Nat), (z + 1) * N < 2 * runLimit →
      ∃ N', decodeAux L E order acc es N (runDigits z ++ rest) =
        decodeAux L E order acc (es + z * N) N' rest := by
  induction z using Nat.strongRecOn with
  | _ z ih =>
    intro es N hz
    rw [runDigits]
    split
    · rename_i h0
      subst h0
      exact ⟨N, by simp⟩
    · rename_i h0
      have hN : N < runLimit := by
        have : 2 * N ≤ (z + 1) * N := Nat.mul_le_mul_right N (by omega)
        omega
      split
      · rename_i hodd
        obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q + 1 := ⟨(z - 1) / 2, by omega⟩
        have hq : (2 * q + 1 - 1) / 2 = q := by omega
        have hz' : (q + 1) * (2 * N) < 2 * runLimit := by
          have : (q + 1) * (2 * N) = (2 * q + 1 + 1) * N := by ring
          rw [this]
          exact hz
        obtain ⟨N', hN'⟩ := ih q (by omega) (es + (RUNA + 1) * N) (2 * N) hz'
        refine ⟨N', ?_⟩
        rw [hq, List.cons_append, decodeAux_run _ _ _ _ _ _ _ _ (by decide),
          ite_eq_right (by omega), hN']
        congr 1
        simp only [RUNA]
        ring
      · rename_i hodd
        obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q + 2 := ⟨(z - 2) / 2, by omega⟩
        have hq : (2 * q + 2 - 2) / 2 = q := by omega
        have hz' : (q + 1) * (2 * N) < 2 * runLimit := by
          have : (q + 1) * (2 * N) ≤ (2 * q + 2 + 1) * N := by
            have : (q + 1) * (2 * N) = (2 * q + 2) * N := by ring
            rw [this]
            exact Nat.mul_le_mul_right N (by omega)
          omega
        obtain ⟨N', hN'⟩ := ih q (by omega) (es + (RUNB + 1) * N) (2 * N) hz'
        refine ⟨N', ?_⟩
        rw [hq, List.cons_append, decodeAux_run _ _ _ _ _ _ _ _ (by decide),
          ite_eq_right (by omega), hN']
        congr 1
        simp only [RUNB]
        ring

/-- At a symbol that is not a run digit, the pending run is written first, whatever the place
value: the same as decoding from the block with the run appended. -/
theorem decodeAux_flush' (L E : Nat) (order acc : List UInt8) (z N s : Nat) (ss : List Nat)
    (hs2 : 2 ≤ s) (hne : order ≠ []) (hfit : acc.length + z ≤ L) :
    decodeAux L E order acc z N (s :: ss) =
      decodeAux L E order (acc ++ List.replicate z (order.headD 0)) 0 1 (s :: ss) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · have : ¬ (s = RUNA ∨ s = RUNB) := by simp only [RUNA, RUNB]; omega
    simp [decodeAux, this]
  · obtain ⟨u, rest, rfl⟩ : ∃ u rest, order = u :: rest := List.exists_cons_of_ne_nil hne
    rw [decodeAux_flush _ _ _ _ _ _ _ _ _ hs2 hz, ite_eq_left hfit]
    rfl

theorem eq_cons_of_idxOf_eq_zero {l : List UInt8} {b : UInt8} (hb : b ∈ l) (h : l.idxOf b = 0) :
    ∃ rest, l = b :: rest := by
  cases l with
  | nil => simp at hb
  | cons a rest =>
    rw [List.idxOf_cons] at h
    by_cases hab : (a == b) = true
    · exact ⟨rest, by rw [beq_iff_eq] at hab; rw [hab]⟩
    · simp [hab] at h

/-- Decoding what `rle2Aux` writes for the move-to-front indices of `bs`, with `z` zeros
pending, from the list `order`, appends the `z` repeats of the front byte and then `bs`. -/
theorem decodeAux_rle2Aux (L E : Nat) :
    ∀ (bs order acc : List UInt8) (z : Nat), order ≠ [] → order.Nodup →
      (∀ b ∈ bs, b ∈ order) → E = order.length + 1 → acc.length + z + bs.length ≤ L →
      z + bs.length + 1 < 2 * runLimit →
      decodeAux L E order acc 0 1 (rle2Aux z (mtfIndices order bs) ++ [E]) =
        .ok (acc ++ List.replicate z (order.headD 0) ++ bs) := by
  intro bs
  induction bs with
  | nil =>
    intro order acc z hne hnd hsub hE hlen hrun
    have hpos : 0 < order.length := List.length_pos_of_ne_nil hne
    simp only [List.length_nil, Nat.add_zero] at hlen hrun
    simp only [mtfIndices, rle2Aux]
    obtain ⟨N', hN'⟩ := decodeAux_runDigits L E order acc [E] z 0 1 (by omega)
    rw [hN', Nat.zero_add, Nat.mul_one, decodeAux_flush' _ _ _ _ _ _ _ _ (by omega) hne hlen,
      decodeAux_eob _ _ _ _ _ _ (by omega)]
    simp
  | cons b bs ih =>
    intro order acc z hne hnd hsub hE hlen hrun
    have hpos : 0 < order.length := List.length_pos_of_ne_nil hne
    have hb : b ∈ order := hsub b (by simp)
    have hidx := List.idxOf_lt_length_of_mem hb
    simp only [mtfIndices]
    rcases hi : order.idxOf b with _ | i
    · -- `b` is at the front: one more zero pending
      obtain ⟨rest, hrest⟩ := eq_cons_of_idxOf_eq_zero hb hi
      have horder : b :: order.erase b = order := by rw [hrest, List.erase_cons_head]
      simp only [rle2Aux]
      rw [horder, ih order acc (z + 1) hne hnd (fun x hx => hsub x (by simp [hx])) hE
        (by simp at hlen; omega) (by simp at hrun; omega)]
      rw [hrest, List.headD_cons, List.replicate_succ']
      simp
    · -- `b` moves to the front: the pending zeros, then the symbol `i + 2`
      simp only [rle2Aux, List.append_assoc, List.cons_append]
      obtain ⟨N', hN'⟩ := decodeAux_runDigits L E order acc
        ((i + 1 + 1) :: (rle2Aux 0 (mtfIndices (b :: order.erase b) bs) ++ [E])) z 0 1
        (by simp at hrun; omega)
      have hlt : i + 1 < order.length := by omega
      have hfit : acc.length + z ≤ L := by simp at hlen; omega
      rw [hN', Nat.zero_add, Nat.mul_one, decodeAux_flush' _ _ _ _ _ _ _ _ (by omega) hne hfit,
        decodeAux_mtf _ _ _ _ _ _ _ (by omega) (by omega) (by simpa using hlt)]
      have hfull : ¬ L ≤ (acc ++ List.replicate z (order.headD 0)).length := by
        simp at hlen ⊢
        omega
      rw [ite_eq_right hfull]
      have hget : order[i + 1 + 1 - 1]'(by simpa using hlt) = b := by
        simp only [Nat.add_sub_cancel]
        rw [← List.getElem_idxOf hidx]
        simp [hi]
      have herase : order.eraseIdx (i + 1 + 1 - 1) = order.erase b := by
        rw [Nat.add_sub_cancel, ← hi, List.eraseIdx_idxOf_eq_erase]
      rw [hget, herase]
      have hne' : b :: order.erase b ≠ [] := by simp
      have hnd' : (b :: order.erase b).Nodup :=
        List.nodup_cons.2 ⟨List.Nodup.not_mem_erase hnd, hnd.erase b⟩
      have hsub' : ∀ x ∈ bs, x ∈ b :: order.erase b := by
        intro x hx
        by_cases hxb : x = b
        · simp [hxb]
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxb).2 (hsub x (by simp [hx])))
      have hE' : E = (b :: order.erase b).length + 1 := by
        rw [List.length_cons, List.length_erase_of_mem hb]
        omega
      rw [ih _ _ 0 hne' hnd' hsub' hE' (by simp at hlen ⊢; omega) (by simp at hrun; omega)]
      simp

/-- Decoding the symbols that `rle2Aux` and `mtfIndices` give for a block, from a list `used` of
distinct bytes that holds every byte of the block, gives the block back, if it fits in
`maxBlock level` bytes for a level up to 9. -/
theorem decode_rle2Aux (level : Nat) (used block : List UInt8) (hne : used ≠ [])
    (hnd : used.Nodup) (hsub : ∀ b ∈ block, b ∈ used) (hlen : block.length ≤ maxBlock level)
    (hlevel : level ≤ 9) :
    decode level used (rle2Aux 0 (mtfIndices used block) ++ [used.length + 1]) = .ok block := by
  unfold decode
  rw [ite_eq_right hne]
  have hmax : maxBlock level ≤ 900000 := by unfold maxBlock; omega
  rw [decodeAux_rle2Aux _ _ block used [] 0 hne hnd hsub rfl (by simpa using hlen)
    (by unfold runLimit; omega)]
  simp

theorem nodup_used (block : List UInt8) : (used block).Nodup := by
  unfold used
  apply List.Nodup.filter
  apply (List.nodup_map_iff_inj_on List.nodup_range).2
  intro x hx y hy hxy
  simp only [List.mem_range] at hx hy
  have := congrArg UInt8.toNat hxy
  rwa [UInt8.toNat_ofNat_of_lt' (by change x < 256; omega),
    UInt8.toNat_ofNat_of_lt' (by change y < 256; omega)] at this

theorem mem_used {block : List UInt8} {b : UInt8} (hb : b ∈ block) : b ∈ used block := by
  unfold used
  rw [List.mem_filter]
  refine ⟨List.mem_map.2 ⟨b.toNat, List.mem_range.2 b.toNat_lt, by simp⟩, ?_⟩
  simp [inUse, hb]

/-- The specification's MTF/RUNA-RUNB roundtrip: decoding `encode block` with the block's used
bytes gives the block back, for a block that is not empty and fits in `maxBlock level` bytes,
level up to 9. -/
theorem decode_encode (level : Nat) (block : List UInt8) (hne : block ≠ [])
    (hlen : block.length ≤ maxBlock level) (hlevel : level ≤ 9) :
    decode level (used block) (encode block) = .ok block := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil block hne
  have hused : used block ≠ [] := List.ne_nil_of_mem (mem_used hb)
  exact decode_rle2Aux level (used block) block hused (nodup_used block)
    (fun _ hx => mem_used hx) hlen hlevel

end Bzip2.Proofs.Rle.MtfCode

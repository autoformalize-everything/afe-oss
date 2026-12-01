import Bzip2.Oracle.Decompress.Block
import Bzip2.Proofs.Rle.Output
import Bzip2.Proofs.Rle.Symbols
import Bzip2.Proofs.Bwt.Slots

/-!
# The oracle's inverse transform: `cftab`, the links, the walk

`Block.output` inverts the transform of a block as `BZ2_decompress` does in its fast mode:
`cftab` is the running sum of the byte counts `unzftab` (`decompress.c:507-509`), checked
against `nblock` (`decompress.c:502-505`, `decompress.c:511-516`); `links` writes into the upper
24 bits of `tt[cftab[uc]++]` the index `i` of each byte `uc` (`decompress.c:566-570`); the walk
starts at `tt[origPtr] >> 8` (`decompress.c:572`) and each step (`BZ_GET_FAST`,
`bzlib_private.h:444-449`) moves to the link of the current entry and yields its low byte.

This module proves, for the block `Rle.Symbols.blockOf L` that `Symbols.decode` builds from a
last column `L` (one `tt` entry per byte, the byte counts in `unzftab`):
* `cftab_blockOf`: `cftab` succeeds and gives the spec's `Spec.Bwt.cftab` (`cumArr_get`);
* `links_high_bits`: with those counts, the upper bits of every entry are the spec's
  `Spec.Bwt.next`, and the low bytes stay the last column (`links_low_byte`);
* `walkFrom_blockOf`: the first `nblock` steps of the walk from `origPtr` yield the spec's
  `Spec.Bwt.decodeBwt L origPtr`.

Choices: the walk is `Rle.Output.walkFrom`, the walk that `Rle.Output.output_eq` hands to RLE1
decoding, so the two results compose. The statements are about the non-randomised walk; a
randomised block flips some of the same bytes (`Block.Walk.next`, `bzlib.c:565-566`). Links are
24-bit, so the column is shorter than `2 ^ 24`: the decoder stops a block at
`nblockMAX = 100000 * blockSize100k` bytes (`decompress.c:358`), at most 900000.
-/

namespace Bzip2.Proofs.Bwt.Links

open Bzip2 Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Proofs.Bwt.Slots

/-! ### `cftab` -/

/-- The number of bytes of `L` below `t`: entry `t` of the C `cftab` once it is built. -/
def cum (L : List UInt8) (t : Nat) : Nat := (L.filter (fun x => x.toNat < t)).length

theorem cum_succ (L : List UInt8) (t : Nat) (ht : t < 256) :
    cum L (t + 1) = cum L t + L.count (UInt8.ofNat t) := by
  induction L with
  | nil => simp [cum]
  | cons x xs ih =>
    have hx : x = UInt8.ofNat t ↔ x.toNat = t := by
      constructor
      · rintro rfl
        exact UInt8.toNat_ofNat_of_lt' (by simpa using ht)
      · intro h
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_ofNat_of_lt' (by simpa using ht)]
        exact h
    unfold cum at *
    rw [List.count_cons]
    by_cases h1 : x.toNat < t
    · have h2 : x.toNat < t + 1 := by omega
      have h3 : ¬ x = UInt8.ofNat t := fun h => by rw [hx] at h; omega
      rw [List.filter_cons_of_pos (by simpa using h2),
        List.filter_cons_of_pos (by simpa using h1)]
      simp only [List.length_cons, ih, beq_iff_eq, h3, ite_false]
      omega
    · by_cases h4 : x.toNat = t
      · have h2 : x.toNat < t + 1 := by omega
        rw [List.filter_cons_of_pos (by simpa using h2),
          List.filter_cons_of_neg (by simpa using h1)]
        simp only [List.length_cons, ih, beq_iff_eq, hx.2 h4, ite_true]
        omega
      · have h2 : ¬ x.toNat < t + 1 := by omega
        have h3 : ¬ x = UInt8.ofNat t := fun h => h4 (hx.1 h)
        rw [List.filter_cons_of_neg (by simpa using h2),
          List.filter_cons_of_neg (by simpa using h1)]
        simp only [ih, beq_iff_eq, h3, ite_false]
        omega

theorem cum_le (L : List UInt8) (t : Nat) : cum L t ≤ L.length := List.length_filter_le _ _

theorem cftab_eq_cum (L : List UInt8) (b : UInt8) : Spec.Bwt.cftab L b = cum L b.toNat := by
  simp [Spec.Bwt.cftab, cum, UInt8.lt_iff_toNat_lt]

/-- `unzftab` of `blockOf L` holds the count of each byte. -/
theorem unzOf_get (L : List UInt8) (i : Nat) (hi : i < 256) (hL : L.length < 2 ^ 32) :
    ((Rle.Symbols.unzOf L)[i]?.getD 0).toNat = L.count (UInt8.ofNat i) := by
  have hc : L.count (UInt8.ofNat i) < 4294967296 := by
    have := List.count_le_length (a := UInt8.ofNat i) (l := L)
    omega
  simp [Rle.Symbols.unzOf, hi, UInt8.ofNatLT_eq_ofNat, hc]

/-- A property `I i` of the state of a `for` loop over `j .. j + m - 1` that each iteration
carries from `i` to `i + 1` without leaving the loop holds at its end. -/
theorem forIn_range'_inv {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop)
    (j m : Nat)
    (step : ∀ i s, j ≤ i → i < j + m → I i s → ∃ s', f i s = .yield s' ∧ I (i + 1) s') :
    ∀ s, I j s → I (j + m) (forIn (List.range' j m) s f : Id β) := by
  induction m generalizing j with
  | zero => intro s hs; exact hs
  | succ m ih =>
    intro s hs
    obtain ⟨s', hf, hs'⟩ := step j s (Nat.le_refl j) (by omega) hs
    rw [List.range'_succ, List.forIn_cons, hf]
    have h := ih (j + 1) (fun i s hi hi' his => step i s (by omega) (by omega) his) s' hs'
    rw [show j + 1 + m = j + (m + 1) by omega] at h
    exact h

/-- The state of the `cftab` loop after `i` iterations: no error, and the first `i + 1`
entries built. -/
def CftabInv (L : List UInt8) (i : Nat) (s : Option (Except Error (Array Nat)) × Array Nat) :
    Prop :=
  s.1 = none ∧ s.2.size = 257 ∧ ∀ t ≤ i, s.2[t]! = cum L t

/-- The `cftab` of a block whose last column is `L` (`decompress.c:507-509`). -/
def cumArr (L : List UInt8) : Array Nat := Array.ofFn (n := 257) fun t => cum L t

private theorem forIn_cftab (L : List UInt8)
    (f : Nat → Option (Except Error (Array Nat)) × Array Nat →
      Id (ForInStep (Option (Except Error (Array Nat)) × Array Nat)))
    (step : ∀ i s, 0 ≤ i → i < 0 + 256 → CftabInv L i s →
      ∃ s', f i s = .yield s' ∧ CftabInv L (i + 1) s') :
    forIn (List.range' 0 256) (none, Array.replicate 257 0) f = (none, cumArr L) := by
  have h := forIn_range'_inv f (CftabInv L) 0 256 step (none, Array.replicate 257 0)
    ⟨rfl, by simp, by
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp [cum]⟩
  revert h
  generalize (forIn (List.range' 0 256) (none, Array.replicate 257 0) f : Id _) = X
  rintro ⟨h1, h2, h3⟩
  obtain ⟨o, c⟩ := X
  simp only at h1 h2 h3
  subst h1
  refine Prod.ext rfl ?_
  apply Array.ext
  · simp [cumArr, h2]
  · intro t ht ht'
    simp only at ht ht'
    have := h3 t (by omega)
    simp only [cumArr, Array.getElem_ofFn]
    rw [getElem!_pos c t ht] at this
    exact this

/-- On the counts of a last column, `cftab` (`decompress.c:500-522`) succeeds: no count and no
sum is over `nblock`. -/
theorem cftab_blockOf (L : List UInt8) (hL : L.length < 2 ^ 32) :
    cftab (Rle.Symbols.unzOf L) L.length = .ok (cumArr L) := by
  unfold cftab
  simp only [Id.run_bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [:256].start [:256].size [:256].step = List.range' 0 256 := rfl
  rw [hr, forIn_cftab L]
  · simp only [Id.run]
    rfl
  · rintro i ⟨o, c⟩ - hi ⟨ho, hsize, hc⟩
    simp only at ho hsize hc
    subst ho
    have hu := unzOf_get L i (by omega) hL
    have hci := hc i (Nat.le_refl i)
    have hset : (c.set! (i + 1) (c[i]! + L.count (UInt8.ofNat i)))[i + 1]! =
        cum L (i + 1) := by
      rw [cum_succ L i (by omega), ← hci, Array.getElem!_set!_self _ _ _ (by omega)]
    refine ⟨(none, c.set! (i + 1) (c[i]! + L.count (UInt8.ofNat i))), ?_, ?_⟩
    · have h1 : ¬ L.count (UInt8.ofNat i) > L.length := by
        have : L.count (UInt8.ofNat i) ≤ L.length := List.count_le_length
        omega
      have h2 : ¬ (c.set! (i + 1) (c[i]! + L.count (UInt8.ofNat i)))[i + 1]! >
          L.length := by
        rw [hset]
        have := cum_le L (i + 1)
        omega
      simp only [hu, h1, h2, ite_false]
      rfl
    · refine ⟨rfl, by simp [hsize], ?_⟩
      intro t ht
      by_cases hti : t = i + 1
      · subst hti
        exact hset
      · simp only
        rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hti)]
        exact hc t (by omega)

theorem cumArr_size (L : List UInt8) : (cumArr L).size = 257 := by simp [cumArr]

/-- Entry `b` of the built `cftab` is the spec's `cftab L b`. -/
theorem cumArr_get (L : List UInt8) (b : UInt8) :
    (cumArr L)[b.toNat]! = Spec.Bwt.cftab L b := by
  have hb := b.toNat_lt
  rw [getElem!_pos (cumArr L) b.toNat (by simp [cumArr]; omega)]
  simp [cumArr, cftab_eq_cum]

/-! ### The links -/

/-- The low byte of a decoder table entry. -/
def lowByte (x : UInt32) : UInt8 := (x &&& 0xff).toUInt8

theorem lowByte_toUInt32 (x : UInt8) : lowByte x.toUInt32 = x := by
  suffices hmask : x &&& 255 = x by
    simpa [lowByte, UInt32.toUInt8_and] using hmask
  apply UInt8.toBitVec_inj.mp
  change x.toBitVec &&& (255#8) = x.toBitVec
  exact BitVec.and_allOnes

/-- The last column stored in the low bytes of a decoder table. -/
def rawLastColumn (raw : Array UInt32) : List UInt8 :=
  raw.toList.map lowByte

/-- Two decoder tables have the same length and low bytes at every index. -/
private def LowBytesEqual (raw cur : Array UInt32) : Prop :=
  cur.size = raw.size ∧
    ∀ (j : Nat), (cur[j]?).map lowByte = (raw[j]?).map lowByte

private theorem lowByte_or_shift (x y : UInt32) :
    lowByte (x ||| (y <<< 8)) = lowByte x := by
  have hs : (y <<< 8).toUInt8 = 0 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [UInt32.toBitVec_toUInt8]
  simp [lowByte, UInt32.toUInt8_and, UInt32.toUInt8_or, hs]

private theorem lowBytesEqual_modify (raw cur : Array UInt32) (idx : Nat) (y : UInt32)
    (h : LowBytesEqual raw cur) :
    LowBytesEqual raw (cur.modify idx (· ||| (y <<< 8))) := by
  constructor
  · simpa only [Array.size_modify] using h.1
  intro j
  rw [Array.getElem?_modify]
  by_cases hij : idx = j
  · subst idx
    simp only [↓reduceIte, Option.map_map]
    simpa only [Function.comp_def, lowByte_or_shift, Option.map_id] using h.2 j
  · simp only [hij, ↓reduceIte]
    exact h.2 j

/-- One iteration of the decoder's link loop (`decompress.c:566-570`). -/
private def linkStep (i : Nat) (s : Array UInt32 × Array Nat) :
    Array UInt32 × Array Nat :=
  let uc := (s.1[i]! &&& 0xff).toNat
  (s.1.modify s.2[uc]! (· ||| (i.toUInt32 <<< 8)), s.2.modify uc (· + 1))

private theorem linkStep_lowBytesEqual (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) (h : LowBytesEqual raw s.1) :
    LowBytesEqual raw (linkStep i s).1 :=
  lowBytesEqual_modify raw s.1 _ _ h

private theorem linkLoop_lowBytesEqual (raw : Array UInt32) (l : List Nat)
    (s : Array UInt32 × Array Nat) (h : LowBytesEqual raw s.1) :
    LowBytesEqual raw ((forIn l s fun i s => pure (ForInStep.yield (linkStep i s)) :
      Id (Array UInt32 × Array Nat)).1) := by
  induction l generalizing s with
  | nil => simpa
  | cons i l ih =>
    simpa [List.forIn_cons] using ih (linkStep i s) (linkStep_lowBytesEqual raw i s h)

private theorem links_lowBytesEqual (raw : Array UInt32) (c : Array Nat) :
    LowBytesEqual raw (links raw c) := by
  unfold links
  simp only [Id.run_bind, Id.run_pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply linkLoop_lowBytesEqual raw _ (raw, c)
  exact ⟨rfl, by intro k; rfl⟩

/-- Building the links keeps the table's size. -/
theorem links_size (raw : Array UInt32) (c : Array Nat) : (links raw c).size = raw.size :=
  (links_lowBytesEqual raw c).1

/-- Building the links keeps every byte of the last column: the update writes only above the
low byte (`decompress.c:568`). -/
theorem links_low_byte (raw : Array UInt32) (c : Array Nat) (j : Nat) :
    ((links raw c)[j]?).map lowByte = (raw[j]?).map lowByte :=
  (links_lowBytesEqual raw c).2 j

/-- At an entry of the table, building the links keeps its low byte. -/
theorem links_low_byte_get (raw : Array UInt32) (c : Array Nat) (j : Nat)
    (hj : j < raw.size) : lowByte ((links raw c)[j]!) = lowByte (raw[j]!) := by
  have hl : j < (links raw c).size := by simpa only [links_size] using hj
  have h := links_low_byte raw c j
  rw [Array.getElem?_eq_some_getElem! _ _ hl, Array.getElem?_eq_some_getElem! _ _ hj] at h
  exact Option.some.inj (by simpa only [Option.map_some] using h)

/-- The decoder's cursor for byte `b` after the first `i` entries of the last column. -/
def countAt (L : List UInt8) (i : Nat) (b : UInt8) : Nat :=
  Spec.Bwt.cftab L b + (L.take i).count b

/-- The cursor of the current byte is the row that byte fills. -/
theorem countAt_current (L : List UInt8) (i : Nat) :
    countAt L i (L.getD i 0) = Spec.Bwt.slot L i := by
  simp only [countAt, Spec.Bwt.slot, List.count_eq_length_filter]

/-- Each entry advances its byte's cursor by one and leaves the others (`decompress.c:569`). -/
theorem countAt_succ (L : List UInt8) (i : Nat) (hi : i < L.length) (b : UInt8) :
    countAt L (i + 1) b = countAt L i b + if L.getD i 0 == b then 1 else 0 := by
  simp only [countAt, List.take_add_one]
  have hget : L[i]?.toList = [L.getD i 0] := by
    simp [List.getD, hi]
  rw [hget, List.count_append]
  simp [List.count_cons, List.count_nil]
  omega

private theorem maskedByteNat (x : UInt32) : (x &&& 0xff).toNat = (lowByte x).toNat := by
  simp only [lowByte, UInt32.toNat_toUInt8, UInt32.toNat_and]
  have h : (255 : UInt32).toNat = 255 := by decide
  rw [h]
  have hm (y : Nat) : y &&& 255 = y % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod y 8
  rw [hm]
  omega

private theorem lowBytesEqual_get (raw cur : Array UInt32) (i : Nat)
    (h : LowBytesEqual raw cur) (hi : i < raw.size) :
    lowByte (cur[i]!) = lowByte (raw[i]!) := by
  have hi' : i < cur.size := by simpa [h.1] using hi
  have heq := h.2 i
  rw [Array.getElem?_eq_some_getElem! _ _ hi', Array.getElem?_eq_some_getElem! _ _ hi] at heq
  exact Option.some.inj (by simpa only [Option.map_some] using heq)

private theorem linkStep_countAt (raw cur : Array UInt32) (c : Array Nat) (i : Nat)
    (hi : i < raw.size) (hbytes : LowBytesEqual raw cur) (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = countAt (rawLastColumn raw) i b) (b : UInt8) :
    (linkStep i (cur, c)).2[b.toNat]! = countAt (rawLastColumn raw) (i + 1) b := by
  have huc : (cur[i]! &&& 0xff).toNat = ((rawLastColumn raw).getD i 0).toNat := by
    rw [maskedByteNat, lowBytesEqual_get raw cur i hbytes hi]
    simp [rawLastColumn, hi]
  have hb : b.toNat < c.size := by have := b.toNat_lt; omega
  have hiL : i < (rawLastColumn raw).length := by simpa [rawLastColumn] using hi
  simp only [linkStep]
  have hm : (c.modify ((cur[i]! &&& 0xff).toNat) (· + 1))[b.toNat]! =
      if (cur[i]! &&& 0xff).toNat = b.toNat then c[b.toNat]! + 1 else c[b.toNat]! := by
    simp [getElem!_pos, hb, Array.getElem_modify]
  rw [hm, hc b, countAt_succ (rawLastColumn raw) i hiL b, huc]
  by_cases heq : (rawLastColumn raw)[i]?.getD 0 = b
  · simp [heq]
  · have hne : ((rawLastColumn raw)[i]?.getD 0).toNat ≠ b.toNat := by
      intro h
      exact heq (UInt8.toNat_inj.mp h)
    simp [heq, hne]

/-- The low bytes and count cursors after `i` iterations of the link loop. -/
private def CursorMatches (raw : Array UInt32) (i : Nat) (s : Array UInt32 × Array Nat) :
    Prop :=
  LowBytesEqual raw s.1 ∧ s.2.size = 257 ∧
    ∀ b : UInt8, s.2[b.toNat]! = countAt (rawLastColumn raw) i b

private theorem cursorMatches_step (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) (hi : i < raw.size) (h : CursorMatches raw i s) :
    CursorMatches raw (i + 1) (linkStep i s) := by
  refine ⟨linkStep_lowBytesEqual raw i s h.1, ?_, ?_⟩
  · simp [linkStep, h.2.1]
  · exact linkStep_countAt raw s.1 s.2 i hi h.1 h.2.1 h.2.2

/-- A link update writes an index below `2 ^ 24` into an entry's clear upper bits. -/
private theorem highByte_or_shift (x : UInt32) (i : Nat)
    (hx : (x >>> 8).toNat = 0) (hi : i < 2 ^ 24) :
    ((x ||| (i.toUInt32 <<< 8)) >>> 8).toNat = i := by
  have hs : (i.toUInt32 <<< 8).toNat = i * 256 := by
    simp only [UInt32.toNat_shiftLeft, Nat.toUInt32_eq]
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8, Nat.shiftLeft_eq, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]
    have hm : i * 256 < 4294967296 := by omega
    simp [hm]
  simp only [UInt32.toNat_shiftRight, UInt32.toNat_or]
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  rw [h8, Nat.shiftRight_or_distrib, hs]
  have hx' : x.toNat >>> 8 = 0 := by
    simpa [UInt32.toNat_shiftRight, h8] using hx
  rw [hx']
  simp [Nat.shiftRight_eq_div_pow]

/-- The upper bits already written at the rows of processed entries, and still clear at the
rows of later ones. -/
private def HighState (raw cur : Array UInt32) (i : Nat) : Prop :=
  (∀ k, k < i → (cur[Spec.Bwt.slot (rawLastColumn raw) k]! >>> 8).toNat = k) ∧
  (∀ k, i ≤ k → k < raw.size →
    (cur[Spec.Bwt.slot (rawLastColumn raw) k]! >>> 8).toNat = 0)

private theorem high_modify_at (cur : Array UInt32) (r i : Nat) (hr : r < cur.size) :
    ((cur.modify r (· ||| (i.toUInt32 <<< 8)))[r]! >>> 8).toNat =
      ((cur[r]! ||| (i.toUInt32 <<< 8)) >>> 8).toNat := by
  simp [getElem!_pos, hr, Array.getElem_modify]

private theorem high_modify_ne (cur : Array UInt32) (r s i : Nat) (hne : r ≠ s) :
    ((cur.modify r (· ||| (i.toUInt32 <<< 8)))[s]! >>> 8).toNat =
      (cur[s]! >>> 8).toNat := by
  by_cases hs : s < cur.size
  · simp [getElem!_pos, hs, Array.getElem_modify, hne]
  · simp [getElem!_neg, hs, Array.size_modify]

private theorem highState_step (raw : Array UInt32) (i : Nat)
    (s : Array UInt32 × Array Nat) (hi : i < raw.size)
    (hc : CursorMatches raw i s) (hh : HighState raw s.1 i)
    (hbound : raw.size < 2 ^ 24) :
    HighState raw (linkStep i s).1 (i + 1) := by
  let L := rawLastColumn raw
  have hiL : i < L.length := by simpa [L, rawLastColumn] using hi
  have huc : (s.1[i]! &&& 0xff).toNat = (L.getD i 0).toNat := by
    rw [maskedByteNat, lowBytesEqual_get raw s.1 i hc.1 hi]
    simp [L, rawLastColumn, hi]
  have hidx : s.2[(s.1[i]! &&& 0xff).toNat]! = Spec.Bwt.slot L i := by
    rw [huc, hc.2.2 (L.getD i 0), countAt_current]
  have hslot : Spec.Bwt.slot L i < s.1.size := by
    rw [hc.1.1]
    simpa [L, rawLastColumn] using slot_lt L i hiL
  have hzero : (s.1[Spec.Bwt.slot L i]! >>> 8).toNat = 0 :=
    hh.2 i (by omega) hi
  constructor
  · intro k hk
    by_cases hki : k = i
    · subst k
      change ((s.1.modify s.2[(s.1[i]! &&& 0xff).toNat]!
        (· ||| (i.toUInt32 <<< 8)))[Spec.Bwt.slot L i]! >>> 8).toNat = i
      rw [hidx, high_modify_at s.1 (Spec.Bwt.slot L i) i hslot]
      exact highByte_or_shift _ i hzero (by omega)
    · have hk' : k < i := by omega
      have hki' : k < L.length := by omega
      have hne : Spec.Bwt.slot L i ≠ Spec.Bwt.slot L k := by
        intro heq
        exact hki (slot_injective L k i hki' hiL heq.symm)
      change ((s.1.modify s.2[(s.1[i]! &&& 0xff).toNat]!
        (· ||| (i.toUInt32 <<< 8)))[Spec.Bwt.slot L k]! >>> 8).toNat = k
      rw [hidx, high_modify_ne s.1 (Spec.Bwt.slot L i) (Spec.Bwt.slot L k) i hne]
      exact hh.1 k hk'
  · intro k hk hkraw
    have hkL : k < L.length := by simpa [L, rawLastColumn] using hkraw
    have hne : Spec.Bwt.slot L i ≠ Spec.Bwt.slot L k := by
      intro heq
      have h := slot_injective L i k hiL hkL heq
      omega
    change ((s.1.modify s.2[(s.1[i]! &&& 0xff).toNat]!
      (· ||| (i.toUInt32 <<< 8)))[Spec.Bwt.slot L k]! >>> 8).toNat = 0
    rw [hidx, high_modify_ne s.1 (Spec.Bwt.slot L i) (Spec.Bwt.slot L k) i hne]
    exact hh.2 k (by omega) hkraw

/-- The cursors and the upper bits after consecutive iterations of the link loop. -/
private def LinkState (raw : Array UInt32) (i : Nat) (s : Array UInt32 × Array Nat) : Prop :=
  CursorMatches raw i s ∧ HighState raw s.1 i

private theorem linkLoop_state (raw : Array UInt32) (i n : Nat)
    (s : Array UInt32 × Array Nat) (hbound : i + n ≤ raw.size)
    (hsize : raw.size < 2 ^ 24) (h : LinkState raw i s) :
    LinkState raw (i + n)
      (forIn (List.range' i n) s fun j t => pure (ForInStep.yield (linkStep j t)) :
        Id (Array UInt32 × Array Nat)) := by
  induction n generalizing i s with
  | zero =>
    change LinkState raw i s
    exact h
  | succ n ih =>
    have hi : i < raw.size := by omega
    have hbound' : (i + 1) + n ≤ raw.size := by omega
    have hstep : LinkState raw (i + 1) (linkStep i s) :=
      ⟨cursorMatches_step raw i s hi h.1, highState_step raw i s hi h.1 h.2 hsize⟩
    have h' := ih (i + 1) (linkStep i s) hbound' hstep
    have heq : (i + 1) + n = i + (n + 1) := by omega
    rw [heq] at h'
    simpa [List.range'_succ, List.forIn_cons] using h'

/-- With the true cumulative counts and clear upper bits, the link loop
(`decompress.c:566-570`) writes the spec's `next` into the upper bits of every entry. -/
theorem links_high_bits (raw : Array UInt32) (c : Array Nat)
    (hsize : raw.size < 2 ^ 24)
    (hraw : ∀ j, j < raw.size → (raw[j]! >>> 8).toNat = 0)
    (hcsize : c.size = 257)
    (hc : ∀ b : UInt8, c[b.toNat]! = Spec.Bwt.cftab (rawLastColumn raw) b)
    (r : Nat) (hr : r < raw.size) :
    ((links raw c)[r]! >>> 8).toNat = Spec.Bwt.next (rawLastColumn raw) r := by
  have hinit : LinkState raw 0 (raw, c) := by
    constructor
    · exact ⟨⟨rfl, by intro j; rfl⟩, hcsize, by simpa [countAt] using hc⟩
    · constructor
      · intro k hk
        omega
      · intro k _ hk
        apply hraw
        simpa [rawLastColumn] using
          slot_lt (rawLastColumn raw) k (by simpa [rawLastColumn] using hk)
  have hfull := linkLoop_state raw 0 raw.size (raw, c) (by omega) hsize hinit
  simp only [Nat.zero_add] at hfull
  have hslot := slot_next (rawLastColumn raw) r (by simpa [rawLastColumn] using hr)
  have hnext : Spec.Bwt.next (rawLastColumn raw) r < raw.size := by
    simpa [rawLastColumn] using next_lt (rawLastColumn raw) (by
      simp [rawLastColumn]; omega) r
  have h := hfull.2.1 (Spec.Bwt.next (rawLastColumn raw) r) hnext
  rw [hslot] at h
  have heq : links raw c =
      (forIn (List.range' 0 raw.size) (raw, c)
        fun j t => pure (ForInStep.yield (linkStep j t)) :
          Id (Array UInt32 × Array Nat)).1 := by
    unfold links
    simp only [Id.run_bind, Id.run_pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp only [Id.run]
    simp [linkStep]
  rw [heq]
  exact h

/-! ### The walk -/

/-- A decoder table whose low bytes are the last column `L` and whose upper bits are the
spec's links. -/
def TableMatches (L : List UInt8) (tt : Array UInt32) : Prop :=
  tt.size = L.length ∧ ∀ i, i < L.length →
    lowByte tt[i]! = L.getD i 0 ∧ (tt[i]! >>> 8).toNat = Spec.Bwt.next L i

/-- On a table with the spec's bytes and links, the non-randomised walk from a row yields the
spec's walk from that row. -/
theorem walkBytes_eq_walk (L : List UInt8) (tt : Array UInt32) (hm : TableMatches L tt)
    (k : Nat) (w : Walk) (ht : w.tPos < L.length) :
    Rle.Output.walkBytes tt false w k = Spec.Bwt.walk L k w.tPos := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hb, hn⟩ := hm.2 w.tPos ht
    have hpos : 0 < L.length := by omega
    have hnext : (tt[w.tPos]! >>> 8).toNat < L.length := by
      rw [hn]
      exact next_lt L hpos _
    rw [Rle.Output.walkBytes, Spec.Bwt.walk, ← hn]
    simp only [Walk.next, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ hnext]
    exact congrArg (· :: _) hb

/-- The table `Symbols.decode` builds from the last column `L`, with the links of
`cftab L`, has the spec's bytes and links. -/
theorem links_blockOf (L : List UInt8) (hL : L.length < 2 ^ 24) :
    TableMatches L (links (Rle.Symbols.blockOf L).tt (cumArr L)) := by
  set raw := (Rle.Symbols.blockOf L).tt with hraw
  have hcol : rawLastColumn raw = L := by
    simp [rawLastColumn, hraw, Rle.Symbols.blockOf, Function.comp_def, lowByte_toUInt32]
  have hsize : raw.size = L.length := by simp [hraw, Rle.Symbols.blockOf]
  have hhigh : ∀ j, j < raw.size → (raw[j]! >>> 8).toNat = 0 := by
    intro j hj
    have hj' : j < L.length := by omega
    simp only [hraw, Rle.Symbols.blockOf]
    rw [getElem!_pos _ j (by simpa using hj')]
    simp only [List.getElem_toArray, List.getElem_map, UInt32.toNat_shiftRight,
      UInt8.toNat_toUInt32]
    have hlt := (L[j]'hj').toNat_lt
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨by rw [links_size, hsize], ?_⟩
  intro i hi
  have hi' : i < raw.size := by omega
  constructor
  · rw [links_low_byte_get raw _ i hi']
    have h := congrArg (fun l : List UInt8 => l.getD i 0) hcol
    simpa [rawLastColumn, getElem!_pos raw i hi', hi'] using h
  · have h := links_high_bits raw (cumArr L) (by omega) hhigh (cumArr_size L)
      (by intro b; rw [cumArr_get, hcol]) i hi'
    rwa [hcol] at h

/-- The first `nblock` steps of the non-randomised walk from `origPtr`, on the table that
`Symbols.decode` builds from the last column `L` and its counts, yield the spec's inverse
`Spec.Bwt.decodeBwt L origPtr`. -/
theorem walkFrom_blockOf (L : List UInt8) (origPtr : Nat) (hL : L.length < 2 ^ 24)
    (hp : origPtr < L.length) :
    Rle.Output.walkFrom (links (Rle.Symbols.blockOf L).tt (cumArr L)) false origPtr
      L.length = Spec.Bwt.decodeBwt L origPtr := by
  have hm := links_blockOf L hL
  have hn := (hm.2 origPtr hp).2
  have hpos : 0 < L.length := by omega
  unfold Rle.Output.walkFrom Spec.Bwt.decodeBwt
  rw [walkBytes_eq_walk L _ hm L.length _ (by
    simp only [Rle.Output.start]
    rw [hn]
    exact next_lt L hpos _)]
  simp only [Rle.Output.start]
  rw [hn]

end Bzip2.Proofs.Bwt.Links

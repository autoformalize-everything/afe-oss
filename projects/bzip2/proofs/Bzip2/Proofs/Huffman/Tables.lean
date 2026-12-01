import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Bzip2.Oracle.BitIO
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Oracle.Decompress.Huffman
import Bzip2.Spec.Huffman
import Bzip2.Proofs.Huffman.Outer
import Bzip2.Proofs.Huffman.Tree
import Bzip2.Proofs.Huffman.Choose
import Bzip2.Proofs.Huffman.Codes
import Bzip2.Proofs.Huffman.Canonical
import Bzip2.Proofs.Huffman.Decode
import Bzip2.Proofs.Huffman.DecodeTables
import Bzip2.Proofs.Huffman.Bits

/-!
# Huffman proofs: the tables the compressor picks

`Oracle.Compress.Huffman.choose` picks, for the symbols of a block over `alphaSize = nInUse + 2`
symbols (`compress.c:266`: 2 to 258), `nGroups` tables of code lengths and their codes. The
lengths are `BZ2_hbMakeCodeLengths`' with the limit 17 (`compress.c:447-451`,
`huffman.c:63-148`) and the codes `BZ2_hbAssignCodes`' from the least and the greatest length
(`compress.c:480-492`, `huffman.c:152-166`). This module proves what the rest of the
formalization needs of them. Nothing is assumed of the block's symbols `mtfv`: the facts hold
whatever `choose` is given.

* `choose_lengths`: every table has `alphaSize` lengths, each in `1 .. 17`, and they form a
  complete prefix code: the Kraft sum is exactly 1, as for the leaves of a full binary tree. (The
  C code asserts the range, `compress.c:488-489`; here it is proved.) The lengths are therefore
  legal in a stream (`1 .. 20`, `decompress.c:323-333`) and not over-subscribed, which is what
  the decoder's correctness for them needs (`Canonical.decodeSym_codeword`).
* `choose_code`: the code `choose` records for each symbol is the spec's `Spec.Huffman.code` of
  the table's lengths (`Codes.assignCodes_eq_spec`). `choose_code_lt`: it fits in the symbol's
  length. `choose_written`: the bits written for a symbol, the low `len` bits of `code`, most
  significant first, are the spec's `codeword`. That is what `bsW ( len, code )` puts in the
  output (`compress.c:73-78`, called per symbol at `compress.c:562-566` and
  `compress.c:583-587`): `bsW` does not mask `code` to `len` bits, which does not matter when
  `code < 2 ^ len`; `BitWriter.writeBits` masks. `written` is the written bits.
* `choose_prefix_free`: no codeword is the beginning of another (a prefix code).
* `decode_encode`: writing symbols with a table and reading them back with the oracle's decoder
  (`Oracle.Decompress.Huffman.decodeSym`, `GET_MTF_VAL` of `decompress.c:74-102`, on the tables
  `BZ2_decompress` builds from the lengths, `decompress.c:339-352`) returns the symbols and leaves
  the reader on the bits that follow, in the same input. `readSyms` reads the symbols one after
  the other, without the selector bookkeeping, which belongs to the stream format.

The decoder's side needs the lengths as bytes, as `Header.parse` gives them: the lengths
`choose` records are `Nat`s below 256 and `Nat.toUInt8` keeps them (`lensOf_map_toUInt8`).
-/

namespace Bzip2.Proofs.Huffman.Tables

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.Huffman.DecodeTables Bzip2.Proofs.Huffman.Decode

/-! ### The lengths -/

/-- A sum over a list of the first `n` numbers is a sum over `Finset.range n`. -/
theorem sum_map_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The entries of an array, as a sum over its indices. -/
theorem toList_map_sum (a : Array Nat) (g : Nat → Nat) :
    (a.toList.map g).sum = ∑ i ∈ Finset.range a.size, g a[i]! := by
  have h : a.toList = (List.range a.size).map (fun i => a[i]!) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos a i (by simpa using h1)]
      simp
  rw [h, List.map_map, sum_map_range]
  rfl

/-- Lengths below 21 whose `(1 / 2) ^ length` add up to 1 form a complete code. -/
theorem complete_of_sum (a : Array Nat) (hle : ∀ i < a.size, a[i]! ≤ 20)
    (hsum : ∑ i ∈ Finset.range a.size, (1 / 2 : ℚ) ^ a[i]! = 1) :
    Spec.Huffman.Complete a.toList := by
  unfold Spec.Huffman.Complete
  rw [toList_map_sum]
  have h : ((∑ i ∈ Finset.range a.size, 2 ^ (20 - a[i]!) : Nat) : ℚ) = 2 ^ 20 := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hterm : ∀ i ∈ Finset.range a.size,
        ((2 : ℚ) ^ (20 - a[i]!)) = 2 ^ 20 * (1 / 2) ^ a[i]! := by
      intro i hi
      have hl := hle i (Finset.mem_range.mp hi)
      have e : (2 : ℚ) ^ 20 = 2 ^ (20 - a[i]!) * 2 ^ a[i]! := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, mul_assoc, ← mul_pow]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, mul_one]
  exact_mod_cast h

/-- Reading an entry of a mapped array inside its bounds. -/
theorem getElem!_map_of_lt {α β : Type} [Inhabited α] [Inhabited β] (a : Array α) (f : α → β)
    (t : Nat) (ht : t < a.size) : (a.map f)[t]! = f a[t]! := by
  rw [getElem!_pos (a.map f) t (by simpa using ht), getElem!_pos a t ht, Array.getElem_map]

/-- The lengths `BZ2_hbMakeCodeLengths` returns for 2 to 258 counts with the limit the
compressor passes (`compress.c:447-451`): in `1 .. 17`, a complete prefix code. -/
theorem table_lengths (f : Array Nat) (h2 : 2 ≤ f.size) (h258 : f.size ≤ 258) :
    (makeCodeLengths f maxCodeLen).size = f.size ∧
    (∀ l ∈ makeCodeLengths f maxCodeLen, 1 ≤ l ∧ l ≤ 17) ∧
    Spec.Huffman.Complete (makeCodeLengths f maxCodeLen).toList := by
  obtain ⟨hsize, hrange, hsum⟩ := Outer.makeCodeLengths_spec f maxCodeLen h2 h258 (by decide)
    (Tree.pass_spec f.size maxCodeLen)
  refine ⟨hsize, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hl
    have h := hrange i (by omega)
    rw [← getElem!_pos (makeCodeLengths f maxCodeLen) i hi]
    exact h
  · apply complete_of_sum
    · intro i hi
      have h := hrange i (by omega)
      have : maxCodeLen = 17 := rfl
      omega
    · rw [hsize]
      exact hsum

/-- The code lengths of every table `choose` picks are `alphaSize` numbers in `1 .. 17` that
form a complete prefix code (Kraft sum exactly 1). -/
theorem choose_lengths (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) :
    (choose mtfv alphaSize).len.size = (choose mtfv alphaSize).nGroups ∧
    ∀ t, t < (choose mtfv alphaSize).nGroups →
      (choose mtfv alphaSize).len[t]!.size = alphaSize ∧
      (∀ l ∈ (choose mtfv alphaSize).len[t]!, 1 ≤ l ∧ l ≤ 17) ∧
      Spec.Huffman.Complete (choose mtfv alphaSize).len[t]!.toList := by
  obtain ⟨rfreq, hsz, hshape, hlen, -⟩ := Choose.choose_eq mtfv alphaSize
  rw [hlen]
  refine ⟨by rw [Array.size_map, hsz], fun t ht => ?_⟩
  have htr : t < rfreq.size := by omega
  rw [getElem!_map_of_lt rfreq _ t htr]
  have hf := hshape t htr
  obtain ⟨h1, h3, h4⟩ := table_lengths rfreq[t]! (by omega) (by omega)
  exact ⟨by rw [h1, hf], h3, h4⟩

/-! ### The codes -/

/-- The bits `writeBits n v` writes: the low `n` bits of `v`, most significant first
(`compress.c:73-78`). -/
def written (n v : Nat) : List Bool := (List.range n).reverse.map (fun k => v.testBit k)

/-- The code of symbol `s` of table `t` is the spec's code of the table's lengths
(`compress.c:480-492`). -/
theorem choose_code (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) :
    (choose mtfv alphaSize).code[t]!.toList =
      (List.range alphaSize).map (Spec.Huffman.code (choose mtfv alphaSize).len[t]!.toList) := by
  obtain ⟨-, -, -, -, hcode⟩ := Choose.choose_eq mtfv alphaSize
  obtain ⟨hsizes, hone⟩ := choose_lengths mtfv alphaSize h2 h258
  have hsize := (hone t ht).1
  have htl : t < (choose mtfv alphaSize).len.size := by rw [hsizes]; exact ht
  rw [hcode, getElem!_map_of_lt _ _ t htl, Codes.assignCodes_eq_spec, hsize]

/-- The entry of symbol `s` in table `t`'s codes is the spec's code of `s`. -/
theorem choose_code_getElem (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) (s : Nat)
    (hs : s < alphaSize) :
    (choose mtfv alphaSize).code[t]![s]! =
      Spec.Huffman.code (choose mtfv alphaSize).len[t]!.toList s := by
  have hc := choose_code mtfv alphaSize h2 h258 t ht
  rw [Codes.getElem!_eq_getD (choose mtfv alphaSize).code[t]! s, hc]
  simp [List.getD_eq_getElem?_getD, hs]

/-- In a complete table of lengths in `1 .. 20` the code of a symbol is below `2 ^` its length. -/
theorem code_lt_pow (lens : List Nat) (hlegal : ∀ x ∈ lens, 1 ≤ x ∧ x ≤ 20)
    (hk : Canonical.Kraft lens) (s : Nat) (hs : s < lens.length) :
    Spec.Huffman.code lens s < 2 ^ lens.getD s 0 := by
  have hne : lens ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨-, -, -, hbounds⟩ := minLen_maxLen lens hne hlegal
  have hmem : lens.getD s 0 ∈ lens := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
    exact List.getElem_mem hs
  obtain ⟨hl1, -⟩ := hbounds _ hmem
  have hall : ∀ x ∈ lens, Spec.Huffman.minLen lens ≤ x := fun x hx => (hbounds x hx).1
  have hfit := Canonical.startAt_add_cnt_le lens hall hk _ hl1 (hlegal _ hmem).2
  have hcnt := Canonical.count_take_lt lens s hs
  show Spec.Huffman.startAt lens (lens.getD s 0 - Spec.Huffman.minLen lens) +
    (lens.take s).count (lens.getD s 0) < 2 ^ lens.getD s 0
  omega

/-- The code of symbol `s` fits in its length, so the unmasked `bsW` (`compress.c:73-78`)
writes the low `len` bits of it and nothing more. -/
theorem choose_code_lt (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) (s : Nat)
    (hs : s < alphaSize) :
    (choose mtfv alphaSize).code[t]![s]! < 2 ^ (choose mtfv alphaSize).len[t]![s]! := by
  obtain ⟨-, hone⟩ := choose_lengths mtfv alphaSize h2 h258
  obtain ⟨hsize, hrange, hcomplete⟩ := hone t ht
  have hlegal : ∀ x ∈ (choose mtfv alphaSize).len[t]!.toList, 1 ≤ x ∧ x ≤ 20 := fun x hx => by
    have := hrange x (Array.mem_toList_iff.mp hx)
    omega
  have hlen : s < ((choose mtfv alphaSize).len[t]!.toList).length := by
    rw [Array.length_toList, hsize]
    exact hs
  rw [choose_code_getElem mtfv alphaSize h2 h258 t ht s hs,
    Codes.getElem!_eq_getD (choose mtfv alphaSize).len[t]! s]
  exact code_lt_pow _ hlegal (Canonical.Kraft.of_complete hcomplete) s hlen

/-- What the compressor writes for symbol `s` of table `t` (`bsW ( len[s], code[s] )`,
`compress.c:583-587`) is the spec's `codeword` of the table's lengths. -/
theorem choose_written (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) (s : Nat)
    (hs : s < alphaSize) :
    written (choose mtfv alphaSize).len[t]![s]! (choose mtfv alphaSize).code[t]![s]! =
      Spec.Huffman.codeword (choose mtfv alphaSize).len[t]!.toList s := by
  have hcs := choose_code_getElem mtfv alphaSize h2 h258 t ht s hs
  unfold written Spec.Huffman.codeword
  rw [hcs, Codes.getElem!_eq_getD (choose mtfv alphaSize).len[t]! s]

/-- The codewords the compressor writes for two symbols of one table are never one the beginning
of the other, unless the symbols are the same: the lengths and codes form a prefix code. -/
theorem choose_prefix_free (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) (s s' : Nat)
    (hs : s < alphaSize) (hs' : s' < alphaSize)
    (hpre : written (choose mtfv alphaSize).len[t]![s]! (choose mtfv alphaSize).code[t]![s]! <+:
      written (choose mtfv alphaSize).len[t]![s']! (choose mtfv alphaSize).code[t]![s']!) :
    s = s' := by
  obtain ⟨-, hone⟩ := choose_lengths mtfv alphaSize h2 h258
  obtain ⟨hsize, hrange, hcomplete⟩ := hone t ht
  have hlegal : ∀ x ∈ (choose mtfv alphaSize).len[t]!.toList, 1 ≤ x ∧ x ≤ 20 := fun x hx => by
    have := hrange x (Array.mem_toList_iff.mp hx)
    omega
  have hlen : ((choose mtfv alphaSize).len[t]!.toList).length = alphaSize := by
    rw [Array.length_toList, hsize]
  rw [choose_written mtfv alphaSize h2 h258 t ht s hs,
    choose_written mtfv alphaSize h2 h258 t ht s' hs'] at hpre
  exact Canonical.codeword_prefix_free _ hlegal (by omega)
    (Canonical.Kraft.of_complete hcomplete) s s' (by omega) (by omega) hpre

/-! ### Reading the symbols back -/

/-- `readSyms t n r` reads `n` symbols one after the other with the oracle's decoder on the tables
`t` (`Oracle.Decompress.Huffman.decodeSym`, `GET_MTF_VAL` of `decompress.c:74-102`, without the
selector bookkeeping): the symbols and the reader after them, or the first error. -/
def readSyms (t : Oracle.Decompress.Huffman.Tables) :
    Nat → BitReader → Except Oracle.Error (List Nat × BitReader)
  | 0, r => .ok ([], r)
  | n + 1, r =>
    match Oracle.Decompress.Huffman.decodeSym t r with
    | .error e => .error e
    | .ok (s, r') =>
      match readSyms t n r' with
      | .error e => .error e
      | .ok (l, r'') => .ok (s :: l, r'')

/-- A length below 256 survives the conversion to a byte. -/
theorem toNat_toUInt8 (x : Nat) (hx : x < 256) : x.toUInt8.toNat = x := by
  simp only [Nat.toUInt8]
  exact Nat.mod_eq_of_lt hx

/-- The lengths of an array of small numbers, as the spec's list. -/
theorem lensOf_map_toUInt8 (a : Array Nat) (h : ∀ x ∈ a, x < 256) :
    lensOf (a.map Nat.toUInt8) = a.toList := by
  unfold lensOf
  rw [Array.toList_map, List.map_map]
  conv_rhs => rw [← List.map_id a.toList]
  apply List.map_congr_left
  intro x hx
  exact toNat_toUInt8 x (h x (Array.mem_toList_iff.mp hx))

/-- Reading `syms.length` symbols of a prefix code written one after the other gives the symbols
back, whatever follows. -/
theorem readSyms_encodeSyms (lens : List Nat) (L : Array UInt8) (hL : lensOf L = lens)
    (hne : 0 < L.size) (hle : L.size ≤ 258) (hlegal : ∀ l ∈ L, 1 ≤ l.toNat ∧ l.toNat ≤ 20)
    (hk : Canonical.Kraft lens) :
    ∀ (syms : List Nat), (∀ s ∈ syms, s < lens.length) → ∀ (rest : List Bool) (r : BitReader),
      bits r = Canonical.encodeSyms lens syms ++ rest →
      ∃ r', readSyms (tablesOf L) syms.length r = .ok (syms, r') ∧ r'.data = r.data ∧
        bits r' = rest := by
  intro syms
  induction syms with
  | nil =>
    intro _ rest r hr
    exact ⟨r, rfl, rfl, by simpa [Canonical.encodeSyms] using hr⟩
  | cons s t ih =>
    intro hs rest r hr
    have hs0 : s < lens.length := hs s (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x < lens.length := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have hr' : bits r = Spec.Huffman.codeword lens s ++ (Canonical.encodeSyms lens t ++ rest) := by
      rw [hr]
      simp [Canonical.encodeSyms]
    have hlegal' : ∀ x ∈ lens, 1 ≤ x ∧ x ≤ 20 := by
      intro x hx
      rw [← hL] at hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact hlegal l (Array.mem_toList_iff.mp hl)
    have hlen : lens.length ≤ 258 := by
      rw [← hL, lensOf_length]
      exact hle
    have hspec := Canonical.decodeSym_codeword lens hlegal' hlen hk s hs0
      (Canonical.encodeSyms lens t ++ rest)
    have hm := Decode.decode_eq_spec L hne hle hlegal r
    rw [hL, hr', hspec] at hm
    obtain ⟨r1, h1, hd1, hb1⟩ := hm
    obtain ⟨r2, h2, hd2, hb2⟩ := ih ht rest r1 (by rw [hb1])
    refine ⟨r2, ?_, hd2.trans hd1, hb2⟩
    rw [List.length_cons]
    unfold readSyms
    rw [h1]
    simp only []
    rw [h2]

/-- Encoding then decoding returns the symbols: take table `t` of `choose`'s tables, symbols
below `alphaSize`, and a reader whose remaining bits are what the compressor writes for them
(`written`) followed by anything. The oracle's decoder, on the tables built from the lengths as a
stream carries them (`tablesOf`, bytes), reads the symbols and leaves the reader on the bits
that follow, in the same input. -/
theorem decode_encode (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups)
    (syms : List Nat) (hsyms : ∀ s ∈ syms, s < alphaSize) (rest : List Bool) (r : BitReader)
    (hr : bits r = (syms.flatMap fun s => written (choose mtfv alphaSize).len[t]![s]!
      (choose mtfv alphaSize).code[t]![s]!) ++ rest) :
    ∃ r', readSyms (tablesOf ((choose mtfv alphaSize).len[t]!.map Nat.toUInt8)) syms.length r =
      .ok (syms, r') ∧ r'.data = r.data ∧ bits r' = rest := by
  obtain ⟨-, hone⟩ := choose_lengths mtfv alphaSize h2 h258
  obtain ⟨hsize, hrange, hcomplete⟩ := hone t ht
  have hsmall : ∀ x ∈ (choose mtfv alphaSize).len[t]!, x < 256 := fun x hx => by
    have := (hrange x hx).2
    omega
  have hL := lensOf_map_toUInt8 _ hsmall
  have hlens : ((choose mtfv alphaSize).len[t]!.toList).length = alphaSize := by
    rw [Array.length_toList, hsize]
  refine readSyms_encodeSyms (choose mtfv alphaSize).len[t]!.toList _ hL (by simp; omega)
    (by simp; omega) ?_ (Canonical.Kraft.of_complete hcomplete) syms
    (fun s hs => by rw [hlens]; exact hsyms s hs) rest r ?_
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hl
    have h := hrange x hx
    rw [toNat_toUInt8 x (hsmall x hx)]
    omega
  · rw [hr]
    unfold Canonical.encodeSyms
    rw [List.flatMap_congr (g := Spec.Huffman.codeword (choose mtfv alphaSize).len[t]!.toList)]
    intro s hs
    exact choose_written mtfv alphaSize h2 h258 t ht s (hsyms s hs)

end Bzip2.Proofs.Huffman.Tables

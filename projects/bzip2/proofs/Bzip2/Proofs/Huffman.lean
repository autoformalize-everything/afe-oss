import Bzip2.Proofs.Huffman.Decode
import Bzip2.Proofs.Huffman.Tables

/-!
# Proofs: Huffman tables

Two things are proved about the Huffman tables of bzip2: the decoder's, and the code lengths the
compressor chooses.

* `decode_eq_spec`: for the code lengths of any coding table a stream can carry (1 to 258
  lengths, each in `1 .. 20`: what `BZ2_decompress` checks, `decompress.c:323-333`), reading a
  symbol with `Oracle.Decompress.Huffman.decodeSym` on the tables `Header.parse` builds
  (`DecodeTables.tablesOf`; `Decode.ofLengths_eq`) is reading it with `Spec.Huffman.decodeSym` on
  the bits the reader has left: the same symbol and bits left, `Error.data` where the spec says
  `dataError`, `Error.eof` where it says `needMoreInput`, and the spec never says `staleEntry`.
  Nothing is assumed about the lengths beyond that: incomplete and over-subscribed tables, which
  the decoder accepts (`decompress.c:339-352`), are covered.
* `choose_lengths`: the tables `Oracle.Compress.Huffman.choose` picks (`sendMTFValues`,
  `compress.c:447-451`) have `alphaSize` code lengths each, all in `1 .. 17`, forming a complete
  prefix code: the Kraft sum is exactly 1, because `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`)
  builds a full binary tree and, when a leaf would be deeper than 17, flattens the weights and
  builds it again until none is. That the flattening ends is part of the proof
  (`Tree.pass_spec`: once every count is 1 or 2 no leaf is deeper than 15).
* `choose_code`: the code `choose` records for a symbol is the spec's `Spec.Huffman.code` of the
  table's lengths (`BZ2_hbAssignCodes`, `huffman.c:152-166`), so the bits written for it are the
  spec's `codeword`; `choose_prefix_free`: no codeword begins another; `decode_encode`: writing a
  sequence of symbols with one table and reading them back with the oracle's decoder returns the
  sequence, and leaves the reader on the bits that follow.

Where each part is proved: the decoder in `DecodeTables`, `Stop`, `Decode` (the tables are the
spec's, the loop stops where the spec says); the assigned code in `Canonical` (the codeword reads
back for every table that is not over-subscribed) and `Codes` (`assignCodes` is the spec's
`code`); the compressor's lengths in `Heap.Up`, `Heap.Down` (the heap of `huffman.c:33-59`),
`Merge` (the merge loop), `Walk`, `Kraft` (the lengths of the leaves of the tree), `Tree` (one
trip of the outer loop), `Outer` (the trips, and why they end), and `Choose`, `Tables` (the
tables of `choose`).
-/

namespace Bzip2.Proofs.Huffman

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.Huffman.DecodeTables Bzip2.Proofs.Huffman.Decode

/-- The oracle's decoding tables decode exactly as the spec's `decodeSym`, on every table the
format can carry: for `length` with between 1 and 258 entries, each in `1 .. 20`, and any reader
`r`, the oracle's result `Oracle.Decompress.Huffman.decodeSym (tablesOf length) r` matches the
spec's `decodeSym` of the code lengths on `bits r`, the bits `r` has left (`Decode.Matches`). -/
theorem decode_eq_spec (length : Array UInt8) (hne : 0 < length.size)
    (hle : length.size ≤ 258) (hlegal : ∀ l ∈ length, 1 ≤ l.toNat ∧ l.toNat ≤ 20)
    (r : BitReader) :
    Matches r (Spec.Huffman.decodeSym (lensOf length) (bits r))
      (Oracle.Decompress.Huffman.decodeSym (tablesOf length) r) :=
  Decode.decode_eq_spec length hne hle hlegal r

/-- The code lengths of every table the compressor chooses (`Oracle.Compress.Huffman.choose` over
`alphaSize = nInUse + 2` symbols, 2 to 258) are `alphaSize` numbers in `1 .. 17` that form a
complete prefix code: their Kraft sum `∑ 2 ^ (20 - length)` is exactly `2 ^ 20`. -/
theorem choose_lengths (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) :
    (choose mtfv alphaSize).len.size = (choose mtfv alphaSize).nGroups ∧
    ∀ t, t < (choose mtfv alphaSize).nGroups →
      (choose mtfv alphaSize).len[t]!.size = alphaSize ∧
      (∀ l ∈ (choose mtfv alphaSize).len[t]!, 1 ≤ l ∧ l ≤ 17) ∧
      Spec.Huffman.Complete (choose mtfv alphaSize).len[t]!.toList :=
  Tables.choose_lengths mtfv alphaSize h2 h258

/-- The code the compressor records for symbol `s` of table `t` is the spec's code of the table's
lengths, and the bits it writes for `s` (the low `len` bits of `code`, most significant first,
`Tables.written`) are the spec's `codeword`. -/
theorem choose_code (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) :
    (choose mtfv alphaSize).code[t]!.toList =
      (List.range alphaSize).map (Spec.Huffman.code (choose mtfv alphaSize).len[t]!.toList) ∧
    ∀ s, s < alphaSize →
      Tables.written (choose mtfv alphaSize).len[t]![s]! (choose mtfv alphaSize).code[t]![s]! =
        Spec.Huffman.codeword (choose mtfv alphaSize).len[t]!.toList s :=
  ⟨Tables.choose_code mtfv alphaSize h2 h258 t ht,
    fun s hs => Tables.choose_written mtfv alphaSize h2 h258 t ht s hs⟩

/-- The codewords the compressor writes for the symbols of one table form a prefix code: if the
codeword of `s` begins the codeword of `s'`, they are the same symbol. -/
theorem choose_prefix_free (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) (s s' : Nat)
    (hs : s < alphaSize) (hs' : s' < alphaSize)
    (hpre : Tables.written (choose mtfv alphaSize).len[t]![s]!
        (choose mtfv alphaSize).code[t]![s]! <+:
      Tables.written (choose mtfv alphaSize).len[t]![s']!
        (choose mtfv alphaSize).code[t]![s']!) :
    s = s' :=
  Tables.choose_prefix_free mtfv alphaSize h2 h258 t ht s s' hs hs' hpre

/-- Encoding then decoding returns the symbols. Take table `t` of the tables `choose` picks,
symbols below `alphaSize`, and a reader whose remaining bits are what the compressor writes for
them (`Tables.written`: `len[s]` bits of `code[s]`) followed by anything. The oracle's decoder
(`Tables.readSyms`: `decodeSym` repeated), on the tables built from the lengths as a stream
carries them, reads the symbols and leaves the reader on the bits that follow, in the same
input. -/
theorem decode_encode (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups)
    (syms : List Nat) (hsyms : ∀ s ∈ syms, s < alphaSize) (rest : List Bool) (r : BitReader)
    (hr : bits r = (syms.flatMap fun s => Tables.written (choose mtfv alphaSize).len[t]![s]!
      (choose mtfv alphaSize).code[t]![s]!) ++ rest) :
    ∃ r', Tables.readSyms (tablesOf ((choose mtfv alphaSize).len[t]!.map Nat.toUInt8))
        syms.length r = .ok (syms, r') ∧ r'.data = r.data ∧ bits r' = rest :=
  Tables.decode_encode mtfv alphaSize h2 h258 t ht syms hsyms rest r hr

end Bzip2.Proofs.Huffman

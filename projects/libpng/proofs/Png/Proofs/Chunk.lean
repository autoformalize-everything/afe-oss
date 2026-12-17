import Png.Spec.Chunk
import Png.Decoder.Chunk
import Png.Proofs.Crc

/-!
# Agreement of the decoder and spec on PNG chunk framing

`decoder_signature_eq_spec` identifies the eight signature bytes (`png-3.md §5.2`).
`decoder_parse_eq_spec` proves that for every `Quirks` and every input, both parsers fail or
return the same chunks in the same order. The two Lean chunk structures store the same fields,
so `toSpec` copies the type, data and CRC flag unchanged. The proof compares the two Lean
parsers directly. They share the quirk settings and require no model of the C reader.

## One chunk

* Both parsers read the length most significant byte first (`png-3.md §7.1`), enforce the
  `2 ^ 31 - 1` limit and require four CRC bytes even for empty data (`png-3.md §5.3`).
  The decoder's bounded walk and split agree with the spec's length check, `take` and `drop`.
* A type consists of four letters (`png-3.md §5.3`). With `rejectReservedBit`, the decoder
  checks whether the third letter is lower case by comparing it with 97. The spec tests bit 5
  (`png-3.md §5.4`). These tests agree on letters. Both parsers skip the entire type check
  immediately after IDAT when `skipTypeCheckAfterIdat` is set.
* `Png.Proofs.Crc.decoder_chunk_crc_eq_spec` gives agreement on the CRC of the type and data
  (`png-3.md §5.3`, `png-3.md §5.5`). The stored CRC fits in 32 bits, so converting it to
  `UInt32` preserves the comparison. Both parsers record a mismatch as `crcOk = false`.

## The loop invariant

`decoder_chunks_eq_spec` proceeds by induction on the decoder's fuel. The decoder stores the
chunks already read in reverse order. Reversing them and prepending them to the spec's result
gives the decoder's result after conversion. The fuel starts at the original input length,
which exceeds the remaining length after the signature. Each chunk consumes at least twelve
bytes and costs one unit of fuel, preserving this strict bound.

Both parsers fail on a truncated field or missing IEND. At the first IEND they return the
chunks through IEND, rejecting trailing bytes (`png-3.md §15.3.1`) unless `ignoreTrailingData`
is set.
-/

namespace Png.Proofs.Chunk

open Png.Spec (Quirks)

/-- The spec's chunk with the decoder chunk's type, data and CRC flag. -/
def toSpec (c : Png.Decoder.Chunk.Chunk) : Png.Spec.Chunk.Chunk :=
  { type := c.type, data := c.data, crcOk := c.crcOk }

/-- The decoder's signature is the spec's (`png-3.md §5.2`). -/
theorem decoder_signature_eq_spec : Png.Decoder.Chunk.signature = Png.Spec.Chunk.signature :=
  rfl

/-! ## One step of each loop -/

/-- `splitAt n l acc` is `acc` reversed followed by the first `n` bytes of `l`, and the rest. -/
theorem decoder_splitAt_eq (n : Nat) (l acc : List UInt8) :
    Png.Decoder.Chunk.splitAt n l acc = (acc.reverse ++ l.take n, l.drop n) := by
  induction n generalizing l acc with
  | zero => simp [Png.Decoder.Chunk.splitAt]
  | succ n ih => cases l <;> simp [Png.Decoder.Chunk.splitAt, ih]

/-- One step of the decoder on a complete header with decoded length `n`. -/
private theorem decoder_chunks_succ_cons {q : Quirks} {fuel : Nat} {afterIdat : Bool}
    {acc : List Png.Decoder.Chunk.Chunk} {l0 l1 l2 l3 t0 t1 t2 t3 : UInt8} {rest : List UInt8}
    {n : Nat} (hn : Png.Decoder.Chunk.uint32 l0 l1 l2 l3 = n) :
    Png.Decoder.Chunk.chunks q (fuel + 1) afterIdat acc
        (l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest) =
      if Png.Decoder.Chunk.maxLength < n then none
      else if !(afterIdat && q.skipTypeCheckAfterIdat) &&
          !Png.Decoder.Chunk.typeOk q t0 t1 t2 t3 then none
      else if !Png.Decoder.Chunk.hasAtLeast (n + 4) rest then none
      else
        match rest.drop n with
        | c0 :: c1 :: c2 :: c3 :: rest' =>
          let type := [t0, t1, t2, t3]
          let data := rest.take n
          let stored := (Png.Decoder.Chunk.uint32 c0 c1 c2 c3).toUInt32
          let chunk : Png.Decoder.Chunk.Chunk :=
            { type, data, crcOk := Png.Decoder.Crc.chunkCrc type data == stored }
          if type == Png.Decoder.Chunk.iendType then
            if rest'.isEmpty || q.ignoreTrailingData then some (chunk :: acc).reverse else none
          else Png.Decoder.Chunk.chunks q fuel (type == Png.Decoder.Chunk.idatType)
            (chunk :: acc) rest'
        | _ => none := by
  -- Generating the usual loop equations is expensive on symbolic inputs to `uint32`.
  -- Unfold one fuel step and identify the recursive call before exposing the header bytes.
  subst n
  have step (l : List UInt8) :
      Png.Decoder.Chunk.chunks q (fuel + 1) afterIdat acc l =
        Png.Decoder.Chunk.chunks._f q (Nat.succ fuel)
          (Nat.brecOn.go fuel (Png.Decoder.Chunk.chunks._f q)) afterIdat acc l := by
    delta Png.Decoder.Chunk.chunks
    rfl
  have prev :
      (Nat.brecOn.go fuel (Png.Decoder.Chunk.chunks._f q)).1 = Png.Decoder.Chunk.chunks q fuel := by
    delta Png.Decoder.Chunk.chunks
    rfl
  rw [step, ← prev]
  -- Keep the recursion, integer arithmetic and CRC opaque while rewriting the split.
  generalize Nat.brecOn.go fuel (Png.Decoder.Chunk.chunks._f q) = B
  delta Png.Decoder.Chunk.chunks._f
  generalize Png.Decoder.Chunk.uint32 = U
  generalize Png.Decoder.Crc.chunkCrc = C
  show (if Png.Decoder.Chunk.maxLength < U l0 l1 l2 l3 then none
    else if _ then none else if _ then none else _) = _
  rw [decoder_splitAt_eq, List.reverse_nil, List.nil_append]
  rcases rest.drop (U l0 l1 l2 l3) with
    _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest'⟩⟩⟩⟩ <;> rfl

/-- Express the spec's dependent match as a bind so that both loops can split on the same
checks for a complete, valid chunk header and enough bytes for the data and CRC. -/
theorem spec_chunks_eq (q : Quirks) (afterIdat : Bool) (bytes : List UInt8) :
    Png.Spec.Chunk.chunks q afterIdat bytes =
      (Png.Spec.Chunk.readChunk q (!(afterIdat && q.skipTypeCheckAfterIdat)) bytes).bind
        fun (c, rest) =>
          if c.type = Png.Spec.Chunk.IEND then
            if rest.isEmpty || q.ignoreTrailingData then some [c] else none
          else
            (Png.Spec.Chunk.chunks q (decide (c.type = Png.Spec.Chunk.IDAT)) rest).map
              (c :: ·) := by
  rw [Png.Spec.Chunk.chunks]
  split
  · next heq => simp only [heq, Option.bind_none]
  · next heq => simp only [heq, Option.bind_some]

/-! ## Agreement on chunk fields -/

/-- The decoder's four-byte integer is the spec's `getUint32` (`png-3.md §7.1`). -/
theorem decoder_uint32_eq_spec (a b c d : UInt8) :
    Png.Decoder.Chunk.uint32 a b c d = Png.Spec.Chunk.getUint32 [a, b, c, d] := by
  simp only [Png.Decoder.Chunk.uint32, Png.Spec.Chunk.getUint32, List.foldl_cons, List.foldl_nil]
  omega

/-- A four-byte integer is below `2 ^ 32`. -/
theorem getUint32_lt (a b c d : UInt8) : Png.Spec.Chunk.getUint32 [a, b, c, d] < 2 ^ 32 := by
  rw [← decoder_uint32_eq_spec, Png.Decoder.Chunk.uint32]
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  omega

/-- The decoder's largest length is the spec's, `2 ^ 31 - 1` (`png-3.md §5.3`). -/
theorem decoder_maxLength_eq_spec : Png.Decoder.Chunk.maxLength = Png.Spec.Chunk.uint31Max :=
  rfl

/-- A letter is at least `a` exactly when its bit 5 is set (`png-3.md §5.4`). -/
theorem le_eq_bit5_of_isLetter (c : UInt8) (h : Png.Spec.Chunk.isLetter c = true) :
    decide (97 ≤ c) = (c &&& 0x20 != 0) := by
  revert c h
  decide

/-- The decoder's check of the four type bytes is the spec's `checkChunkName`. -/
theorem decoder_typeOk_eq_spec (q : Quirks) (a b c d : UInt8) :
    Png.Decoder.Chunk.typeOk q a b c d = Png.Spec.Chunk.checkChunkName q [a, b, c, d] := by
  have hl : ∀ x, Png.Decoder.Chunk.isLetter x = Png.Spec.Chunk.isLetter x := fun _ => rfl
  simp only [Png.Decoder.Chunk.typeOk, Png.Spec.Chunk.checkChunkName, Png.Spec.Chunk.reservedBit,
    List.all_cons, List.all_nil, hl, Bool.and_true, Bool.and_assoc]
  cases hc : Png.Spec.Chunk.isLetter c
  · simp
  · rw [le_eq_bit5_of_isLetter c hc]

/-- `hasAtLeast n l` is whether `l` has at least `n` bytes. -/
theorem decoder_hasAtLeast_eq (n : Nat) (l : List UInt8) :
    Png.Decoder.Chunk.hasAtLeast n l = decide (n ≤ l.length) := by
  induction n generalizing l with
  | zero => simp [Png.Decoder.Chunk.hasAtLeast]
  | succ n ih => cases l <;> simp [Png.Decoder.Chunk.hasAtLeast, ih]

/-- Comparing the stored CRC as a `UInt32` or as a `Nat` gives the same flag. -/
theorem decoder_crcOk_eq_spec (type data : List UInt8) (s : Nat) (hs : s < 2 ^ 32) :
    (Png.Decoder.Crc.chunkCrc type data == s.toUInt32) =
      (s == (Png.Spec.Crc.chunkCrc type data).toNat) := by
  rw [Png.Proofs.Crc.decoder_chunk_crc_eq_spec]
  generalize Png.Spec.Crc.chunkCrc type data = x
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · rintro rfl
    simp [Nat.mod_eq_of_lt hs]
  · rintro rfl
    simp

/-! ## The loops -/

/-- After the data, the next four bytes form the stored CRC. -/
private theorem exists_eq_cons4 (l : List UInt8) (h : 4 ≤ l.length) :
    ∃ c0 c1 c2 c3 rest, l = c0 :: c1 :: c2 :: c3 :: rest := by
  match l, h with
  | c0 :: c1 :: c2 :: c3 :: rest, _ => exact ⟨c0, c1, c2, c3, rest, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h =>
    simp only [List.length_cons, List.length_nil] at h
    omega

/-- The decoder's loop with `fuel` above the length of its input, and the chunks `acc` read
before, is the spec's `chunks` with those chunks in front. -/
theorem decoder_chunks_eq_spec (q : Quirks) (fuel : Nat) (afterIdat : Bool)
    (acc : List Png.Decoder.Chunk.Chunk) (l : List UInt8) (h : l.length < fuel) :
    (Png.Decoder.Chunk.chunks q fuel afterIdat acc l).map (List.map toSpec) =
      (Png.Spec.Chunk.chunks q afterIdat l).map (acc.reverse.map toSpec ++ ·) := by
  induction fuel generalizing afterIdat acc l with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    rw [spec_chunks_eq]
    match l, h with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
    | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
    | l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest, h =>
      rw [decoder_chunks_succ_cons (decoder_uint32_eq_spec l0 l1 l2 l3), decoder_maxLength_eq_spec,
        decoder_typeOk_eq_spec, decoder_hasAtLeast_eq]
      simp only [Png.Spec.Chunk.readChunk]
      generalize Png.Spec.Chunk.getUint32 [l0, l1, l2, l3] = n
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_le]
      split
      · rfl -- Length exceeds the limit.
      split
      · rfl -- Type check failed.
      split
      · rfl -- Truncated data or CRC.
      obtain ⟨c0, c1, c2, c3, rest', hd⟩ :=
        exists_eq_cons4 (rest.drop n) (by simp only [List.length_drop]; omega)
      have hc : (c0 :: c1 :: c2 :: c3 :: rest').take 4 = [c0, c1, c2, c3] := rfl
      have hrest : rest.drop (n + 4) = rest' := by
        rw [← List.drop_drop, hd]
        rfl
      have hlen : rest'.length < fuel := by
        rw [← hrest, List.length_drop]
        simp only [List.length_cons] at h
        omega
      simp only [hd, hc, hrest, Option.bind_some]
      rw [decoder_uint32_eq_spec, decoder_crcOk_eq_spec _ _ _ (getUint32_lt c0 c1 c2 c3)]
      have hiend : Png.Decoder.Chunk.iendType = Png.Spec.Chunk.IEND := rfl
      have hidat : Png.Decoder.Chunk.idatType = Png.Spec.Chunk.IDAT := rfl
      simp only [hiend, hidat, beq_iff_eq, Bool.beq_eq_decide_eq _ Png.Spec.Chunk.IDAT]
      split
      · -- IEND terminates both loops, subject to the trailing data check.
        split
        · simp [toSpec]
        · rfl
      · rw [ih _ _ rest' hlen, Option.map_map]
        congr 1
        funext x
        simp [toSpec]

/-- `dropSignature s l` is the rest of `l` when `l` starts with `s`, and `none` otherwise. -/
theorem decoder_dropSignature_eq (s l : List UInt8) :
    Png.Decoder.Chunk.dropSignature s l =
      if l.take s.length = s then some (l.drop s.length) else none := by
  induction s generalizing l with
  | nil => simp [Png.Decoder.Chunk.dropSignature]
  | cons x xs ih =>
    cases l with
    | nil => simp [Png.Decoder.Chunk.dropSignature]
    | cons b t =>
      by_cases hb : x = b
      · subst hb
        simp [Png.Decoder.Chunk.dropSignature, ih]
      · simp [Png.Decoder.Chunk.dropSignature, hb, Ne.symm hb]

/-- The decoder and spec agree on chunk framing for every `Quirks` and every input. -/
theorem decoder_parse_eq_spec (q : Quirks) (b : List UInt8) :
    (Png.Decoder.Chunk.parse q b).map (List.map toSpec) = Png.Spec.Chunk.parse q b := by
  have h8 : Png.Spec.Chunk.signature.length = 8 := rfl
  unfold Png.Decoder.Chunk.parse Png.Spec.Chunk.parse
  rw [decoder_dropSignature_eq, decoder_signature_eq_spec, h8]
  by_cases hs : b.take 8 = Png.Spec.Chunk.signature
  · have hl : 8 ≤ b.length := by
      have := congrArg List.length hs
      rw [List.length_take, h8] at this
      omega
    simp only [hs, ↓reduceIte]
    rw [decoder_chunks_eq_spec q b.length false [] (b.drop 8)
      (by rw [List.length_drop]; omega)]
    simp
  · simp only [hs, ↓reduceIte, Option.map_none]

end Png.Proofs.Chunk

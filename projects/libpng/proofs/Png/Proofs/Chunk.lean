import Png.Spec.Chunk
import Png.Decoder.Chunk
import Png.Proofs.Crc

/-!
# Proofs: the decoder's chunk framing is the spec's

`Png.Decoder.Chunk.parse` and `Png.Spec.Chunk.parse` frame a datastream the same way, for every
`Quirks`: the eight-byte signature (`png-3.md §5.2`), then chunks, each a four-byte length (most
significant byte first, `png-3.md §7.1`, at most `2 ^ 31 - 1`), a four-byte type made of letters
(`png-3.md §5.3`, `png-3.md §5.4`), the data and a four-byte CRC over the type and the data
(`png-3.md §5.3`, `png-3.md §5.5`), up to and including the first IEND chunk.

* `toSpec` reads a decoder chunk as a spec chunk. The two structures have the same three fields
  (the type, the data, and whether the stored CRC is the chunk's), so `toSpec` copies them: there
  is nothing else it could be.
* `decoder_signature_eq_spec`: the two signatures are the same eight bytes.
* `decoder_parse_eq_spec`: the decoder's `parse`, its chunks read by `toSpec`, is the spec's
  `parse`: the same chunks in the same order, and `none` on the same inputs.

No C code is involved: both sides are written from the standard, and libpng enters only through
the quirks, which both sides read from the same `Quirks`.

## Where the two sides differ, and why it does not matter

* The length limit: the decoder's `maxLength` is the literal `2147483647`, the spec's
  `uint31Max` is `2 ^ 31 - 1` (`decoder_maxLength_eq_spec`).
* The length and the stored CRC: the decoder reads four bytes with `uint32`, the spec with
  `getUint32`, a fold over the list (`decoder_uint32_eq_spec`).
* The type check: the decoder tests the reserved bit as `97 ≤ c`, a lower-case letter, the spec
  as bit 5 of the byte, `c &&& 0x20 != 0` (`png-3.md §5.4`). The two agree on letters
  (`le_eq_bit5_of_isLetter`, checked on all 256 bytes by `decide`), and the bit is only tested
  together with the letter check, so the two checks agree on every type
  (`decoder_typeOk_eq_spec`). Both skip the check for the chunk after an IDAT chunk under
  `q.skipTypeCheckAfterIdat`, and pass on whether a chunk was IDAT the same way.
* Truncation: the decoder walks the input as far as the data and the CRC are long (`hasAtLeast`,
  `decoder_hasAtLeast_eq`) where the spec compares the input's length, and splits the data off
  with `splitAt` (`decoder_splitAt_eq`) where the spec uses `take` and `drop`.
* The CRC flag: the decoder compares its `UInt32` CRC with the stored four bytes as a `UInt32`,
  the spec compares the stored four bytes as a `Nat` with its CRC's `toNat`. The two CRCs are
  equal (`Png.Proofs.Crc.decoder_chunk_crc_eq_spec`) and four bytes are below `2 ^ 32`
  (`getUint32_lt`), so the comparisons agree (`decoder_crcOk_eq_spec`). A wrong CRC is not a
  failure on either side, only `crcOk = false`.
* IEND and what follows it: the decoder tests the type with `==`, the spec with `=`
  (`list_beq_eq_decide`). Both stop at the first IEND chunk and fail when bytes follow it, unless
  `q.ignoreTrailingData`; both fail when the input ends before an IEND chunk.
* The loop: the decoder's `chunks` is tail recursive, with the chunks so far in an accumulator,
  last first, and with fuel; the spec's is well-founded recursion on the input's length. The
  decoder's `parse` starts with the input's length as fuel, and every chunk takes at least twelve
  bytes, so the fuel never runs out first: `decoder_chunks_eq_spec` needs only fuel above the
  length of what is left, and puts the accumulator's chunks, reversed, in front of the spec's.
* The signature: the decoder walks it with `dropSignature`, the spec compares the first eight
  bytes (`decoder_dropSignature_eq`).

## How the decoder's loop is unfolded

Lean gives no usable equation for `Png.Decoder.Chunk.chunks`: generating its equations,
`chunks.eq_def` or the ones `simp [chunks]` rewrites with, does not finish
(`#check @chunks.eq_def` alone was past 6 GB of memory after half a minute), nor does checking
one step by `rfl`. The cause is the literals of `uint32`,
`a.toNat * 16777216 + b.toNat * 65536 + ...`, unfolded on unknown bytes. In a scratch copy of
`chunks` with `uint32` written `((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat`,
`eq_def` took two seconds and a step held by `rfl`; with `uint32` opaque, `eq_def` took two
seconds too; with it marked `@[irreducible]`, `eq_def` still did not finish. So
`decoder_chunks_succ_cons` takes a step apart by hand: it unfolds `chunks` into the `Nat.brecOn`
that structural recursion compiles it to (`decoder_chunks_succ`), names the recursive call
(`decoder_brecOn_go_fst`), replaces `uint32` and the CRC function by variables, and only then
compares the body with the stated step by `rfl`, which then has no arithmetic to do. The spec's
`readChunk` is taken apart the same way (`spec_readChunk_cons`), with `getUint32` and the CRC
function replaced by variables.
-/

namespace Png.Proofs.Chunk

open Png.Spec (Quirks)

/-- The spec's chunk with the decoder chunk's type, data and CRC flag. -/
def toSpec (c : Png.Decoder.Chunk.Chunk) : Png.Spec.Chunk.Chunk :=
  { type := c.type, data := c.data, crcOk := c.crcOk }

/-- The decoder's signature is the spec's (`png-3.md §5.2`). -/
theorem decoder_signature_eq_spec : Png.Decoder.Chunk.signature = Png.Spec.Chunk.signature :=
  rfl

/-! ## The decoder's loop, one step at a time -/

/-- On fewer than eight bytes the decoder's loop stops with `none`. -/
theorem decoder_chunks_succ_of_length_lt (q : Quirks) (fuel : Nat) (afterIdat : Bool)
    (acc : List Png.Decoder.Chunk.Chunk) (l : List UInt8) (h : l.length < 8) :
    Png.Decoder.Chunk.chunks q (fuel + 1) afterIdat acc l = none := by
  match l, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
  | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
    simp only [List.length_cons] at h
    omega

/-- One step of the decoder's loop, with the recursive call as the projection of
`Nat.brecOn.go` that structural recursion compiles it to. -/
theorem decoder_chunks_succ (q : Quirks) (fuel : Nat) (afterIdat : Bool)
    (acc : List Png.Decoder.Chunk.Chunk) (l : List UInt8) :
    Png.Decoder.Chunk.chunks q (Nat.succ fuel) afterIdat acc l =
      Png.Decoder.Chunk.chunks._f q (Nat.succ fuel)
        (Nat.brecOn.go fuel (Png.Decoder.Chunk.chunks._f q)) afterIdat acc l := by
  delta Png.Decoder.Chunk.chunks
  rfl

/-- The projection of `Nat.brecOn.go` in `decoder_chunks_succ` is the decoder's loop. -/
theorem decoder_brecOn_go_fst (q : Quirks) (fuel : Nat) :
    (Nat.brecOn.go fuel (Png.Decoder.Chunk.chunks._f q)).1 = Png.Decoder.Chunk.chunks q fuel := by
  delta Png.Decoder.Chunk.chunks
  rfl

/-- `splitAt n l acc` is `acc` reversed followed by the first `n` bytes of `l`, and the rest. -/
theorem decoder_splitAt_eq (n : Nat) (l acc : List UInt8) :
    Png.Decoder.Chunk.splitAt n l acc = (acc.reverse ++ l.take n, l.drop n) := by
  induction n generalizing l acc with
  | zero => simp [Png.Decoder.Chunk.splitAt]
  | succ n ih => cases l <;> simp [Png.Decoder.Chunk.splitAt, ih]

/-- One step of the decoder's loop on at least eight bytes. -/
theorem decoder_chunks_succ_cons (q : Quirks) (fuel : Nat) (afterIdat : Bool)
    (acc : List Png.Decoder.Chunk.Chunk) (l0 l1 l2 l3 t0 t1 t2 t3 : UInt8) (rest : List UInt8) :
    Png.Decoder.Chunk.chunks q (fuel + 1) afterIdat acc
        (l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest) =
      if Png.Decoder.Chunk.maxLength < Png.Decoder.Chunk.uint32 l0 l1 l2 l3 then none
      else if (!(afterIdat && q.skipTypeCheckAfterIdat) &&
          !Png.Decoder.Chunk.typeOk q t0 t1 t2 t3) = true then none
      else if (!Png.Decoder.Chunk.hasAtLeast (Png.Decoder.Chunk.uint32 l0 l1 l2 l3 + 4) rest) = true
        then none
      else
        match rest.drop (Png.Decoder.Chunk.uint32 l0 l1 l2 l3) with
        | c0 :: c1 :: c2 :: c3 :: rest' =>
          if ([t0, t1, t2, t3] == Png.Decoder.Chunk.iendType) = true then
            if (rest'.isEmpty || q.ignoreTrailingData) = true then
              some (Png.Decoder.Chunk.Chunk.mk [t0, t1, t2, t3]
                (rest.take (Png.Decoder.Chunk.uint32 l0 l1 l2 l3))
                (Png.Decoder.Crc.chunkCrc [t0, t1, t2, t3]
                  (rest.take (Png.Decoder.Chunk.uint32 l0 l1 l2 l3)) ==
                    (Png.Decoder.Chunk.uint32 c0 c1 c2 c3).toUInt32) :: acc).reverse
            else none
          else
            Png.Decoder.Chunk.chunks q fuel ([t0, t1, t2, t3] == Png.Decoder.Chunk.idatType)
              (Png.Decoder.Chunk.Chunk.mk [t0, t1, t2, t3]
                (rest.take (Png.Decoder.Chunk.uint32 l0 l1 l2 l3))
                (Png.Decoder.Crc.chunkCrc [t0, t1, t2, t3]
                  (rest.take (Png.Decoder.Chunk.uint32 l0 l1 l2 l3)) ==
                    (Png.Decoder.Chunk.uint32 c0 c1 c2 c3).toUInt32) :: acc) rest'
        | _ => none := by
  show Png.Decoder.Chunk.chunks q (Nat.succ fuel) afterIdat acc _ = _
  rw [decoder_chunks_succ, ← decoder_brecOn_go_fst]
  generalize Nat.brecOn.go fuel (Png.Decoder.Chunk.chunks._f q) = B
  delta Png.Decoder.Chunk.chunks._f
  generalize (Png.Decoder.Chunk.uint32 : UInt8 → UInt8 → UInt8 → UInt8 → Nat) = U
  generalize Png.Decoder.Crc.chunkCrc = C
  show (if Png.Decoder.Chunk.maxLength < U l0 l1 l2 l3 then none
    else if _ then none else if _ then none else _) = _
  rw [decoder_splitAt_eq, List.reverse_nil, List.nil_append]
  rcases rest.drop (U l0 l1 l2 l3) with
    _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest'⟩⟩⟩⟩ <;> rfl

/-! ## The spec's framing, one step at a time -/

/-- The spec's `chunks`, unfolded once: frame a chunk, then stop at IEND or go on. -/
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

/-- On fewer than eight bytes the spec frames no chunk. -/
theorem spec_readChunk_of_length_lt (q : Quirks) (checkType : Bool) (l : List UInt8)
    (h : l.length < 8) : Png.Spec.Chunk.readChunk q checkType l = none := by
  match l, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
  | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
    simp only [List.length_cons] at h
    omega

/-- The spec's `readChunk` on at least eight bytes. -/
theorem spec_readChunk_cons (q : Quirks) (checkType : Bool) (l0 l1 l2 l3 t0 t1 t2 t3 : UInt8)
    (rest : List UInt8) :
    Png.Spec.Chunk.readChunk q checkType (l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest) =
      if Png.Spec.Chunk.uint31Max < Png.Spec.Chunk.getUint32 [l0, l1, l2, l3] then none
      else if (checkType && !Png.Spec.Chunk.checkChunkName q [t0, t1, t2, t3]) = true then none
      else if rest.length < Png.Spec.Chunk.getUint32 [l0, l1, l2, l3] + 4 then none
      else
        some (Png.Spec.Chunk.Chunk.mk [t0, t1, t2, t3]
          (rest.take (Png.Spec.Chunk.getUint32 [l0, l1, l2, l3]))
          (Png.Spec.Chunk.getUint32
              ((rest.drop (Png.Spec.Chunk.getUint32 [l0, l1, l2, l3])).take 4) ==
            (Png.Spec.Crc.chunkCrc [t0, t1, t2, t3]
              (rest.take (Png.Spec.Chunk.getUint32 [l0, l1, l2, l3]))).toNat),
          rest.drop (Png.Spec.Chunk.getUint32 [l0, l1, l2, l3] + 4)) := by
  delta Png.Spec.Chunk.readChunk
  generalize Png.Spec.Chunk.getUint32 = G
  generalize Png.Spec.Crc.chunkCrc = C
  rfl

/-! ## The fields, the decoder's against the spec's -/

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

/-- The decoder's CRC flag is the spec's: the stored CRC, read as a `UInt32` or as a `Nat`
below `2 ^ 32`, equals the chunk's CRC (`Png.Proofs.Crc.decoder_chunk_crc_eq_spec`). -/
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

/-- A list of bytes compared with `==` is compared with `=`. -/
theorem list_beq_eq_decide (a b : List UInt8) : (a == b) = decide (a = b) := by
  cases h : a == b <;> simp_all

/-- The decoder's chunk, read as the spec's. -/
theorem toSpec_mk (type data : List UInt8) (crcOk : Bool) :
    toSpec (Png.Decoder.Chunk.Chunk.mk type data crcOk) = Png.Spec.Chunk.Chunk.mk type data crcOk :=
  rfl

/-! ## The loops -/

/-- At least eight bytes are a length, a type and the rest. -/
theorem exists_eq_cons8 (l : List UInt8) (h : 8 ≤ l.length) :
    ∃ l0 l1 l2 l3 t0 t1 t2 t3 rest, l = l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest := by
  match l, h with
  | l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest, _ =>
    exact ⟨l0, l1, l2, l3, t0, t1, t2, t3, rest, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h =>
    simp only [List.length_cons, List.length_nil] at h
    omega

/-- At least four bytes are four bytes and the rest. -/
theorem exists_eq_cons4 (l : List UInt8) (h : 4 ≤ l.length) :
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
    rcases Nat.lt_or_ge l.length 8 with hl | hl
    · rw [decoder_chunks_succ_of_length_lt q fuel afterIdat acc l hl,
        spec_readChunk_of_length_lt _ _ l hl]
      rfl
    obtain ⟨l0, l1, l2, l3, t0, t1, t2, t3, rest, rfl⟩ := exists_eq_cons8 l hl
    rw [decoder_chunks_succ_cons, spec_readChunk_cons, decoder_uint32_eq_spec,
      decoder_maxLength_eq_spec, decoder_typeOk_eq_spec, decoder_hasAtLeast_eq]
    generalize Png.Spec.Chunk.getUint32 [l0, l1, l2, l3] = n
    by_cases h1 : Png.Spec.Chunk.uint31Max < n
    · simp only [h1, ↓reduceIte, Option.map_none, Option.bind_none]
    by_cases h2 : (!(afterIdat && q.skipTypeCheckAfterIdat) &&
        !Png.Spec.Chunk.checkChunkName q [t0, t1, t2, t3]) = true
    · simp only [h1, h2, ↓reduceIte, Option.map_none, Option.bind_none]
    by_cases h3 : rest.length < n + 4
    · have h3' : (!decide (n + 4 ≤ rest.length)) = true := by
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_le]
        exact h3
      simp only [h1, h2, h3, h3', Bool.false_eq_true, ↓reduceIte, Option.map_none,
        Option.bind_none]
    have h3' : (!decide (n + 4 ≤ rest.length)) = false := by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
      omega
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
    simp only [h1, h2, h3, h3', Bool.false_eq_true, ↓reduceIte, hd, hc, hrest, Option.bind_some]
    rw [decoder_uint32_eq_spec]
    have hs := getUint32_lt c0 c1 c2 c3
    generalize Png.Spec.Chunk.getUint32 [c0, c1, c2, c3] = s at hs ⊢
    rw [decoder_crcOk_eq_spec _ _ s hs]
    have hiend : Png.Decoder.Chunk.iendType = Png.Spec.Chunk.IEND := rfl
    have hidat : Png.Decoder.Chunk.idatType = Png.Spec.Chunk.IDAT := rfl
    rw [hiend, hidat, list_beq_eq_decide, list_beq_eq_decide]
    by_cases h5 : [t0, t1, t2, t3] = Png.Spec.Chunk.IEND
    · have e5 : decide ([t0, t1, t2, t3] = Png.Spec.Chunk.IEND) = true := decide_eq_true h5
      rw [ite_eq_left_of_eq_true _ _ (eq_true e5), ite_eq_left_of_eq_true _ _ (eq_true h5)]
      cases (rest'.isEmpty || q.ignoreTrailingData)
      · rfl
      · simp only [↓reduceIte, Option.map_some, List.reverse_cons, List.map_append,
          List.map_cons, List.map_nil, toSpec_mk]
    · have e5 : decide ([t0, t1, t2, t3] = Png.Spec.Chunk.IEND) = false := decide_eq_false h5
      have e5' : ¬decide ([t0, t1, t2, t3] = Png.Spec.Chunk.IEND) = true := by
        rw [e5]
        exact Bool.false_ne_true
      rw [ite_eq_right_of_eq_false _ _ (eq_false e5'), ite_eq_right_of_eq_false _ _ (eq_false h5),
        ih _ _ rest' hlen, Option.map_map]
      congr 1
      funext x
      simp only [Function.comp_apply, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, toSpec_mk, List.append_assoc, List.cons_append, List.nil_append]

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

/-- The decoder's chunk parsing is the spec's (`png-3.md §5.2`-`§5.5`), for every `Quirks`. -/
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

import Bzip2.Oracle.Decompress.Stream
import Bzip2.Proofs.Decompress.Block
import Bzip2.Proofs.Decompress.Consume

/-!
# Decompression proofs: one stream

`sim_decode` says that the oracle's `Decompress.Stream.decode` and the specification's
`readStream` agree on the stream that starts at byte `start` of an input: both fail with the
same class of error, or both succeed with the same bytes, and the next stream starts at the
same bit (`Sim`, in `Bzip2.Proofs.Decompress.Read`). The block is `Block.sim_decodeBlock`;
`Consume` says that the specification's parsers only take bits.

What is proved here follows `BZ2_decompress` and `BZ2_bzDecompress`:
* The magic bytes are read one at a time and the first that differs ends the read
  (`sim_expectWith`). The header's `B`, `Z`, `h` are `Error.magic` (`decompress.c:197-204`), as
  is a level byte outside `1` to `9` (`decompress.c:206-209`). The first byte of a block header is
  `0x17` for the end of the stream or `0x31` for a block, and anything else is `Error.data`
  (`decompress.c:222-225`), as is a wrong byte of the rest of a block magic (`decompress.c:226-235`)
  or of the end-of-stream magic (`decompress.c:590-599`). Input that ends before the byte that
  differs is `Error.eof`, on both sides.
* The stored combined CRC is the 32 bits after the end-of-stream magic (`decompress.c:601-609`),
  compared with the combination of the block CRCs (`bzlib.c:832-835`) once all of it is read
  (`bzlib.c:847-848`): a mismatch is `Error.data`, input that ends first is `Error.eof`.
* The stream ends at the byte that holds its last bit: `GET_BITS` takes a whole byte only when it
  needs more bits (`decompress.c:43-68`). The specification drops the rest of that byte
  (`discardPadding`); the oracle's reader is `align`ed to it, which is also where the next
  stream starts (`bytePos`).

Choices. The oracle's loop over blocks has fuel `remaining / 48 + 1` and the specification's has
one pass per bit left: `sim_blocks` takes both as hypotheses (every block takes its 48-bit
magic, and every pass reads a byte), so that neither can run out before the input does, and
`sim_decode` supplies them. A stream takes at least one byte (`sim_decode` says so, from the
four bytes of its header), which the proof about several streams needs.
-/

namespace Bzip2.Proofs.Decompress.Stream

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Stream Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.Decompress.Read Bzip2.Proofs.Decompress.Consume

/-! ### Reading whole bytes -/

/-- `sim_readByte`, also saying that eight bits were taken. -/
theorem sim_readByte_len {data : ByteArray} (r : BitReader) (hd : r.data = data) :
    Sim Prod.snd (fun s m => s.1.toNat = m ∧ (bits s.2).length + 8 = (bits r).length) data
      r.readByte (Spec.Format.readByte (bits r)) := by
  have h1 := sim_readByte r hd
  have h2 := sim_readBits_len r hd 8 (by decide) (by decide)
  have hs : Spec.Format.readByte (bits r) = Spec.Format.readNat 8 (bits r) := rfl
  rw [hs] at h1 ⊢
  unfold BitReader.readByte at h1 ⊢
  revert h1 h2
  cases r.readBits 8 with
  | error e =>
    cases Spec.Format.readNat 8 (bits r) with
    | error e' => intro h1 _; exact h1
    | ok y => intro h1; exact h1.elim
  | ok x =>
    cases Spec.Format.readNat 8 (bits r) with
    | error e' => intro h1; exact h1.elim
    | ok y =>
      obtain ⟨v, r'⟩ := x
      intro h1 h2
      exact ⟨⟨h1.1, h2.1.2⟩, h1.2.1, h1.2.2⟩

/-- The oracle's loops that read the bytes `expected` one at a time and fail with `e` at the
first that differs (`readHeader` and `expectBytes`, which differ in `e` only). -/
def expectWith (e : Error) (expected : List UInt8) (reader : BitReader) :
    Except Error BitReader := do
  let mut r := reader
  for b in expected do
    let (c, r') ← r.readByte
    r := r'
    if c != b then throw e
  return r

theorem expectWith_nil (e : Error) (r : BitReader) : expectWith e [] r = pure r := by
  unfold expectWith
  simp

theorem expectWith_cons (e : Error) (b : UInt8) (l : List UInt8) (r : BitReader) :
    expectWith e (b :: l) r = (r.readByte >>= fun x =>
      if (x.1 != b) = true then throw e else expectWith e l x.2) := by
  unfold expectWith
  simp only [List.forIn_cons]
  cases hr : r.readByte with
  | error e' => rfl
  | ok x =>
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases hc : (x.1 != b) = true
    · simp only [hc, ↓reduceIte]
      rfl
    · simp only [hc]
      rfl

/-- The specification's check of one byte of a magic (`require ((← readByte) == e) err` in the
loops of `readStream` and `readBlocks`). -/
def specExpect (err : Spec.Format.Error) (e : Nat) (_ : PUnit) :
    Spec.Format.Parser (ForInStep PUnit) := do
  Spec.Format.require ((← Spec.Format.readByte) == e) err
  pure (ForInStep.yield PUnit.unit)

theorem spec_forIn_cons (err : Spec.Format.Error) (e : Nat) (l : List Nat) :
    (forIn (e :: l) PUnit.unit (specExpect err) : Spec.Format.Parser PUnit) =
      (Spec.Format.readByte >>= fun x => Spec.Format.require (x == e) err >>= fun _ =>
        forIn l PUnit.unit (specExpect err)) := by
  rw [List.forIn_cons]
  simp only [specExpect, bind_assoc, pure_bind]

theorem spec_forIn_nil (err : Spec.Format.Error) :
    (forIn ([] : List Nat) PUnit.unit (specExpect err) : Spec.Format.Parser PUnit) =
      pure PUnit.unit := by
  rw [List.forIn_nil]

/-- Reading the bytes `l` one at a time against the specification's loop over them: the same
class of failure at the first byte that differs. -/
theorem sim_expectWith (eo : Error) (es : Spec.Format.Error) (he : errorOf eo = some es) :
    ∀ (l : List UInt8) (r : BitReader) (data : ByteArray), r.data = data →
      Sim (fun s : BitReader => s) (fun s _ => (bits s).length + 8 * l.length = (bits r).length)
        data (expectWith eo l r)
        (forIn (l.map UInt8.toNat) PUnit.unit (specExpect es) (bits r)) := by
  intro l
  induction l with
  | nil =>
    intro r data hd
    rw [expectWith_nil, List.map_nil, spec_forIn_nil]
    exact sim_pure (by simp) hd rfl
  | cons b l ih =>
    intro r data hd
    rw [expectWith_cons, List.map_cons, spec_forIn_cons]
    refine sim_bind (sim_readByte_len r hd) ?_
    rintro ⟨c, r'⟩ x ⟨hx, hlen⟩ hd'
    simp only at hx hlen hd' ⊢
    by_cases hcb : c = b
    · subst hcb
      have h1 : (c != c) = false := by simp
      have h2 : (x == c.toNat) = true := by simp [← hx]
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, spec_require_true, pure_bind]
      refine sim_mono (ih r' data hd') ?_
      intro s _ hR _
      simp only [List.length_cons] at *
      omega
    · have h1 : (c != b) = true := by simpa using hcb
      have h2 : (x == b.toNat) = false := by
        have : x ≠ b.toNat := by
          rw [← hx]
          exact fun h => hcb (UInt8.toNat_inj.mp h)
        simpa using this
      simp only [h1, ↓reduceIte, h2, spec_require_false, spec_throw_bind]
      exact sim_error he

/-! ### The stream header -/

theorem expectBytes_eq (expected : Array UInt8) (r : BitReader) :
    expectBytes expected r =
      expectWith (.data "Stream: bad block or end-of-stream magic") expected.toList r := by
  unfold expectBytes expectWith
  dsimp only
  rw [← Array.forIn_toList]

theorem readHeader_eq (r : BitReader) : readHeader r = (do
    let r ← expectWith .magic headerMagic.toList r
    let (level, r) ← r.readByte
    if level < 0x31 || level > 0x39 then throw .magic
    return (level.toNat - 0x30, r)) := by
  unfold readHeader expectWith
  dsimp only
  rw [← Array.forIn_toList, bind_pure]

/-- The specification's `readStream` up to the level. -/
def specLevel : Spec.Format.Parser Nat := do
  for expected in [0x42, 0x5a, 0x68] do
    Spec.Format.require ((← Spec.Format.readByte) == expected) .magic
  let levelByte ← Spec.Format.readByte
  Spec.Format.require (0x31 ≤ levelByte && levelByte ≤ 0x39) .magic
  return levelByte - 0x30

theorem readStream_eq : Spec.Format.readStream .upstream = (do
    let level ← specLevel
    let output ← Spec.Format.readBlocks .upstream level (← get).length [] 0#32
    return (level, output)) := by
  unfold Spec.Format.readStream specLevel
  simp only [bind_assoc, pure_bind]

/-- The oracle's `readHeader` against the specification's header: the same level, from 1 to 9,
after 32 bits, or the same class of error. -/
theorem sim_readHeader (r : BitReader) (data : ByteArray) (hd : r.data = data) :
    Sim Prod.snd (fun s lvl => s.1 = lvl ∧ 1 ≤ lvl ∧ lvl ≤ 9 ∧
      (bits s.2).length + 32 = (bits r).length) data (readHeader r) (specLevel (bits r)) := by
  rw [readHeader_eq]
  unfold specLevel
  refine sim_bind (sim_expectWith .magic .magic rfl [0x42, 0x5a, 0x68] r data hd) ?_
  intro r1 _ hlen1 hd1
  simp only [List.length_cons, List.length_nil] at hlen1
  refine sim_bind (sim_readByte_len r1 hd1) ?_
  rintro ⟨level, r2⟩ lb ⟨hlb, hlen2⟩ hd2
  simp only at hlb hlen2 hd2 ⊢
  have hlt : level < 49 ↔ lb < 49 := by rw [UInt8.lt_iff_toNat_lt, hlb]; rfl
  have hgt : level > 57 ↔ lb > 57 := by
    show 57 < level ↔ 57 < lb
    rw [UInt8.lt_iff_toNat_lt, hlb]; rfl
  by_cases hr : 49 ≤ lb ∧ lb ≤ 57
  · have h1 : (decide (level < 49) || decide (level > 57)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, hlt, hgt]; omega
    have h2 : (decide (49 ≤ lb) && decide (lb ≤ 57)) = true := by simp [hr]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, spec_require_true, pure_bind]
    refine ⟨⟨by rw [hlb], by omega, by omega, ?_⟩, hd2, rfl⟩
    show (bits r2).length + 32 = (bits r).length
    omega
  · have h1 : (decide (level < 49) || decide (level > 57)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hlt, hgt]; omega
    have h2 : (decide (49 ≤ lb) && decide (lb ≤ 57)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [h1, ↓reduceIte, h2, spec_require_false, spec_throw_bind]
    exact sim_error rfl

/-! ### The padding after the end-of-stream CRC -/

/-- The reader at the first byte boundary at or after `r`: where the next stream starts. -/
def align (r : BitReader) : BitReader := { r with pos := 8 * r.bytePos }

theorem bits_align (r : BitReader) : bits (align r) = (bits r).drop ((bits r).length % 8) := by
  by_cases h : r.pos ≤ r.data.size * 8
  · have hle : (bits r).length % 8 ≤ r.remaining := by
      rw [bits_length]
      exact Nat.mod_le _ _
    rw [drop_bits r _ hle]
    have hp : r.pos + (bits r).length % 8 = 8 * r.bytePos := by
      rw [bits_length, BitReader.remaining, BitReader.bytePos]
      omega
    simp only [align]
    rw [hp]
  · have hnil : bits r = [] := by
      rw [bits, show r.data.size * 8 - r.pos = 0 by omega]
      rfl
    have hnil' : bits (align r) = [] := by
      simp only [bits, align, BitReader.bytePos]
      rw [show r.data.size * 8 - 8 * ((r.pos + 7) / 8) = 0 by omega]
      rfl
    rw [hnil', hnil]
    rfl

theorem spec_discardPadding (bs : List Bool) :
    Spec.Format.discardPadding .upstream bs = .ok ((), bs.drop (bs.length % 8)) := by
  unfold Spec.Format.discardPadding
  simp only [Spec.Quirks.upstream_ignorePaddingBits, Bool.or_true, spec_require_true]
  rw [spec_get_bind]
  have h : (Spec.Format.readNat (bs.length % 8) >>= fun _ => (pure () : Spec.Format.Parser Unit))
      bs = .ok ((), bs.drop (bs.length % 8)) := by
    have hle : bs.length % 8 ≤ bs.length := Nat.mod_le _ _
    rw [bind_apply, spec_readNat]
    simp only [hle, ↓reduceIte]
    rfl
  exact h

/-! ### The blocks of a stream -/

theorem blocks_zero (level : Nat) (r : BitReader) (out : ByteArray) (c : UInt32) :
    blocks level r out c 0 = .error (.data "Stream: out of fuel") := by
  rw [blocks]

theorem blocks_succ (level : Nat) (r : BitReader) (out : ByteArray) (c : UInt32) (fuel : Nat) :
    blocks level r out c (fuel + 1) = (do
      let (first, r) ← r.readByte
      if first == 0x17 then
        let r ← expectBytes endMagic r
        let (stored, r) ← r.readBits 32
        if stored != c then throw (.data "Stream: combined CRC mismatch")
        return (out, r)
      else if first != 0x31 then
        throw (.data "Stream: bad block or end-of-stream magic")
      else
        let r ← expectBytes blockMagic r
        let (block, r) ← Decompress.Block.decodeBlock level r
        blocks level r (out ++ block.bytes) (Crc.combine c block.blockCRC) fuel) := by
  rw [blocks]

theorem readBlocks_zero (level : Nat) (out : List UInt8) (c : BitVec 32) :
    Spec.Format.readBlocks .upstream level 0 out c = throw .eof := by
  rw [Spec.Format.readBlocks]

theorem readBlocks_succ (level fuel : Nat) (out : List UInt8) (c : BitVec 32) :
    Spec.Format.readBlocks .upstream level (fuel + 1) out c = (do
      let first ← Spec.Format.readByte
      if first = 0x17 then
        forIn [0x72, 0x45, 0x38, 0x50, 0x90] PUnit.unit (specExpect .data)
        let stored ← Spec.Format.readNat 32
        Spec.Format.require (c.toNat == stored)
        Spec.Format.discardPadding .upstream
        return out
      else
        Spec.Format.require (first == 0x31)
        forIn [0x41, 0x59, 0x26, 0x53, 0x59] PUnit.unit (specExpect .data)
        let (block, crc) ← Spec.Format.readBlock .upstream level
        Spec.Format.readBlocks .upstream level fuel (out ++ block)
          (Spec.Crc.combineCrc c crc)) := by
  rw [Spec.Format.readBlocks]
  rfl

/-- The oracle's `blocks` against the specification's `readBlocks`: the same bytes, the next
stream starting at the same bit (`align`), or the same class of error. The oracle's fuel is
enough (fewer than 48 bits left per pass), and so is the specification's (a bit per pass). -/
theorem sim_blocks (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (data : ByteArray) :
    ∀ (fuel : Nat) (r : BitReader) (out : ByteArray) (c : UInt32) (fuelS : Nat)
      (outS : List UInt8) (cS : BitVec 32),
      r.data = data → r.remaining < 48 * fuel → (bits r).length ≤ fuelS →
      out.data.toList = outS → c.toBitVec = cS →
      Sim (fun s : ByteArray × BitReader => align s.2) (fun s o => s.1.data.toList = o) data
        (blocks level r out c fuel)
        (Spec.Format.readBlocks .upstream level fuelS outS cS (bits r)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r out c fuelS outS cS hd hf
    omega
  | succ fuel ih =>
    intro r out c fuelS outS cS hd hf hs hout hc
    rw [blocks_succ]
    cases fuelS with
    | zero =>
      rw [readBlocks_zero]
      have h8 : ¬ 8 ≤ (bits r).length := by omega
      have h := sim_readByte r hd
      rw [spec_readByte] at h
      simp only [h8, ↓reduceIte] at h
      cases ho : r.readByte with
      | error e =>
        rw [ho] at h
        exact h
      | ok x => rw [ho] at h; exact h.elim
    | succ m =>
      rw [readBlocks_succ]
      refine sim_bind (sim_readByte_len r hd) ?_
      rintro ⟨first, r1⟩ first' ⟨hfirst, hlen1⟩ hd1
      simp only at hfirst hlen1 hd1 ⊢
      by_cases h17 : first = 0x17
      · have hf17 : (first == 0x17) = true := by simp [h17]
        have hf17' : first' = 0x17 := by rw [← hfirst, h17]; rfl
        simp only [hf17, ↓reduceIte, hf17']
        rw [expectBytes_eq]
        refine sim_bind (sim_expectWith (.data "Stream: bad block or end-of-stream magic") .data
          rfl [0x72, 0x45, 0x38, 0x50, 0x90] r1 data hd1) ?_
        intro r2 _ hlen2 hd2
        simp only [List.length_cons, List.length_nil] at hlen2
        refine sim_bind (sim_readBits_len r2 hd2 32 (by decide) (by decide)) ?_
        rintro ⟨stored, r3⟩ stored' ⟨hst, hlen3⟩ hd3
        simp only at hst hlen3 hd3 ⊢
        by_cases hsc : stored = c
        · subst hsc
          have h1 : (stored != stored) = false := by simp
          have h2 : (cS.toNat == stored') = true := by
            rw [← hc, ← hst]
            simp
          simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, spec_require_true, pure_bind]
          rw [bind_apply, spec_discardPadding]
          exact sim_ok.2 ⟨hout, hd3, bits_align r3⟩
        · have h1 : (stored != c) = true := by simpa using hsc
          have h2 : (cS.toNat == stored') = false := by
            have : cS.toNat ≠ stored' := by
              rw [← hc, ← hst]
              intro h
              exact hsc (UInt32.toNat_inj.mp h.symm)
            simpa using this
          simp only [h1, ↓reduceIte, h2, spec_require_false, spec_throw_bind]
          exact sim_error rfl
      · have hf17 : (first == 0x17) = false := by simpa using h17
        have hf17' : ¬ first' = 0x17 := by
          rw [← hfirst]
          exact fun h => h17 (UInt8.toNat_inj.mp h)
        simp only [hf17, Bool.false_eq_true, ↓reduceIte, hf17']
        by_cases h31 : first = 0x31
        · have hf31 : (first != 0x31) = false := by simp [h31]
          have hf31' : (first' == 0x31) = true := by rw [← hfirst, h31]; rfl
          simp only [hf31, Bool.false_eq_true, ↓reduceIte, hf31', spec_require_true, pure_bind]
          rw [expectBytes_eq]
          refine sim_bind (sim_expectWith (.data "Stream: bad block or end-of-stream magic") .data
            rfl [0x41, 0x59, 0x26, 0x53, 0x59] r1 data hd1) ?_
          intro r2 _ hlen2 hd2
          simp only [List.length_cons, List.length_nil] at hlen2
          refine sim_bind (sim_consumes (Block.sim_decodeBlock level hl r2 data hd2)
            (consumes_readBlock level)) ?_
          rintro ⟨blk, r3⟩ p ⟨⟨hb1, hb2⟩, hlen3⟩ hd3
          simp only at hb1 hb2 hlen3 hd3 ⊢
          refine ih r3 _ _ m _ _ hd3 ?_ ?_ ?_ ?_
          · have := bits_length r
            rw [← bits_length]; omega
          · omega
          · rw [ByteArray.toList_data_append, hout, hb1]
          · rw [Proofs.Crc.combine_eq_spec, hc, hb2]
        · have hf31 : (first != 0x31) = true := by simpa using h31
          have hf31' : (first' == 0x31) = false := by
            rw [← hfirst]
            have : ¬ first.toNat = 0x31 := fun h => h31 (UInt8.toNat_inj.mp h)
            simpa using this
          simp only [hf31, ↓reduceIte, hf31', spec_require_false, spec_throw_bind]
          exact sim_error rfl

/-! ### One stream -/

/-- The reader at bit `8 * k` of `input`: where `k` bytes of it have been taken. -/
def readerAt (input : ByteArray) (k : Nat) : BitReader := { data := input, pos := k * 8 }

/-- The oracle's `decode` against the specification's `readStream` from the start of the stream
at byte `start`: the same bytes, the next stream starting at the same bit, after at least one
byte (`used`), or the same class of error. -/
theorem sim_decode (input : ByteArray) (start : Nat) :
    Sim (fun s : ByteArray × Nat => readerAt input (start + s.2))
      (fun s o => s.1.data.toList = o.2 ∧ 1 ≤ s.2) input
      (Decompress.Stream.decode input start)
      (Spec.Format.readStream .upstream (bits (readerAt input start))) := by
  rw [readStream_eq]
  unfold Decompress.Stream.decode
  refine sim_bind (sim_readHeader (readerAt input start) input rfl) ?_
  rintro ⟨level, r1⟩ lvl ⟨hlvl, h1, h9, hlen1⟩ hd1
  simp only at hlvl hlen1 hd1 ⊢
  subst hlvl
  rw [spec_get_bind]
  have hcons := consumes_readBlocks level (bits r1).length [] 0#32
  have hblocks := sim_consumes (sim_blocks level ⟨h1, h9⟩ input (r1.remaining / 48 + 1) r1
    ByteArray.empty 0 (bits r1).length [] 0#32 hd1 (by omega) le_rfl rfl rfl) hcons
  refine sim_bind hblocks ?_
  rintro ⟨out, r2⟩ o ⟨ho, hlen2⟩ hd2
  simp only [align] at ho hlen2 hd2 ⊢
  rw [bits_length, hd2] at hlen2
  rw [bits_length (readerAt input start)] at hlen1
  have hb : start + 1 ≤ r2.bytePos := by
    simp only [BitReader.remaining, readerAt] at hlen1 hlen2
    omega
  have hs : start + (r2.bytePos - start) = r2.bytePos := by omega
  refine sim_pure ⟨ho, by omega⟩ rfl ?_
  simp only [hs, readerAt, hd2, Nat.mul_comm]


end Bzip2.Proofs.Decompress.Stream

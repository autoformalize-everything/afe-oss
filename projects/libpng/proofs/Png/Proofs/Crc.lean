import Png.Spec.Crc
import Png.Decoder.Crc
import Png.Oracle.Chunk

/-!
# Proofs: the decoder's and the oracle's CRC-32 are the spec's

The three CRC-32 implementations compute the function of `png-3.md §5.5` (`Png.Spec.Crc.crc32`,
the bitwise definition), for every argument:

* `decoder_crc32_eq_spec`: the decoder's table-driven `Png.Decoder.Crc.crc32`, on every list of
  bytes, and `decoder_chunk_crc_eq_spec`: its `chunkCrc`, the CRC over the chunk type field and
  the chunk data field (`png-3.md §5.3`);
* `oracle_crc32_eq_spec`: `Png.Oracle.Chunk.crc32 0`, the oracle's mirror of zlib's `crc32`
  started from 0, on every `ByteArray`;
* `oracle_crc32_append`: two calls of the oracle's `crc32`, the second continuing from the CRC
  the first gives, are one call on the bytes joined; `oracle_crc32_crc32` is the same from any
  starting CRC.

The last is what libpng relies on, since it computes a chunk's CRC piece by piece:
`png_reset_crc` (`png.c:139-144`) starts it at `crc32(0, Z_NULL, 0)`, and `png_calculate_crc`
(`png.c:151-200`) continues it over the next piece (`png.c:186`), unless the flags say that the
CRC of a chunk of this class is not used (`png.c:154-167`). In both readers the first piece is
the chunk type (`png_read_chunk_header`, `pngrutil.c:200-202`) and the next ones are what
`png_crc_read` (`pngrutil.c:225-233`) reads: a chunk handler's reads, the skip loop of
`png_crc_finish_critical` (`pngrutil.c:318-329`, at most 1024 bytes at a time in the default
`pnglibconf.h`) and the sequential reader's IDAT data (`png_read_IDAT_data`,
`pngrutil.c:4213-4233`). The progressive reader reads the header of an IDAT chunk after the
first itself (`pngpread.c:412-418`) and runs the CRC over the IDAT data in as many pieces as the
application's buffers cut it into (`png_push_read_IDAT`, `pngpread.c:450` and `pngpread.c:476`).

The three modules share their types (`UInt8`, `UInt32`, `List UInt8`, and on the oracle's side
`ByteArray`, which the spec's side reads through `ByteArray.toList`): there is no copy of a type
on either side, so no `toSpec` map is needed and the theorems are plain equalities.

## The argument

The decoder's and the oracle's byte step is the table lookup of `png-3.md §D`,
`c = crc_table[(c ^ byte) & 0xff] ^ (c >> 8)`; the spec's byte step is eight bit steps from the
register with the byte xored in (`Png.Spec.Crc.crcByte`). They agree by the standard argument:

* A bit step is linear over GF(2): `crcBit (x ^^^ y) = crcBit x ^^^ crcBit y` (`crcBit_xor`),
  since the shift is, and the polynomial is xored in exactly when the bit shifted out is 1, and
  the bit shifted out of `x ^^^ y` is the xor of those of `x` and `y`. So `k` bit steps are
  linear (`crcBits_xor`).
* `k` bit steps from a register whose low `k` bits are 0 never shift out a 1, so they are a
  shift right by `k` (`toNat_crcBits_of_mod`).
* Split the register into its low byte and the rest: the eight bit steps from it are the eight
  steps from its low byte, a table entry, xor those from the rest, which are the register
  shifted right by eight (`crcBits_eight`). With a byte xored into `c`, that shift is `c`'s,
  since a byte has no bits above the low eight: one table step is eight bit steps
  (`crcBits_eight_xor`).
* Each table entry is the bitwise recurrence run eight times from its index. The decoder's
  `crcTable` is built with its own copy of `crcBits`, which is the spec's
  (`decoder_crcBits_eq_spec`, `decoder_crcTable_getD`); the oracle's runs the loop body of
  `make_crc_table` eight times, which is the spec's `crcBit` with the test written
  `c &&& 1 != 0` (`oracle_crcTable_getElem`). So the two tables are the same table
  (`oracle_crcTable_toArray_eq_decoder`), and both byte steps are the spec's by the same lemma,
  `crcBits_eight_xor` (`decoder_crcByte_eq_spec`, `oracle_crcByte_eq_spec`).

The loops are then folds of equal byte steps over the same bytes:

* The decoder's `crcUpdate` is `List.foldl` of its `crcByte`, like the spec's; the proof is an
  induction on the list (`decoder_crcUpdate_eq_spec`), and `crc32` and `chunkCrc` are the same
  compositions on both sides.
* The oracle's `crc32` is a `for` loop over the `ByteArray`, between two complements.
  `ByteArray.forIn`, the definition the kernel sees, runs its `loop` by structural recursion on
  the number of bytes left; by induction on it, a loop whose body always yields is `List.foldl`
  over the bytes of `data` (`byteArray_forIn_eq_foldl`). The spec's side reads the bytes through
  `ByteArray.toList`, a loop by well-founded recursion, which gives the same list
  (`byteArray_toList_eq_data_toList`, by its functional induction). So `crc32 crc buf` is the
  spec's `crcUpdate` from `~~~crc`, complemented (`oracle_crc32_eq_crcUpdate`). From 0 that is
  the spec's `crc32`, the complement of 0 being all ones; and of two calls in a row the
  complements in the middle cancel, which leaves `Png.Spec.Crc.crcUpdate_append`.

## Edge cases

Nothing is assumed of the arguments. The empty list and the empty `ByteArray` are covered: the
CRC-32 of no bytes is 0 (`Png.Spec.Crc.crc32_nil`), and the oracle's `crc32 crc` of no bytes is
`crc` (`oracle_crc32_empty`), so `png_reset_crc`'s `crc32(0, Z_NULL, 0)` is 0. The decoder's
lookup `getD` falls back on its default only at an index of 256 or more, and its index is a low
byte; the oracle's index is a `UInt8`, below 256 by its type.

What is proved is about the Lean definitions. In compiled code `ByteArray.forIn` is replaced by
`ByteArray.forInUnsafe` (`@[implemented_by]`), which Lean trusts to compute the same; and the
oracle's `crc32` computes zlib's function, not zlib's code (`Png.Oracle.Chunk` says how). Which
chunks libpng runs the CRC over, and what it does on a mismatch, are the oracle's to mirror
(`Png.Oracle.Chunk`), not claims of this module.
-/

namespace Png.Proofs.Crc

/-! ## A bit step is linear over GF(2) -/

/-- The low bit of a register is 0 or 1. -/
theorem and_one_eq_zero_or_one (c : UInt32) : c &&& 1 = 0 ∨ c &&& 1 = 1 := by
  have h : (c &&& 1).toNat = c.toNat % 2 := by simp [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one c.toNat with h0 | h1
  · left
    apply UInt32.toNat_inj.mp
    simp [h, h0]
  · right
    apply UInt32.toNat_inj.mp
    simp [h, h1]

/-- The low bit of a xor is the xor of the low bits. -/
theorem xor_and_one (x y : UInt32) : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
  apply UInt32.toNat_inj.mp
  simpa [Nat.and_one_is_mod] using @Nat.xor_mod_two_pow x.toNat y.toNat 1

/-- Xoring the same register in twice leaves the other one. -/
theorem xor_xor_cancel_left (a b : UInt32) : a ^^^ (a ^^^ b) = b := by
  rw [← UInt32.xor_assoc, UInt32.xor_self, UInt32.zero_xor]

/-- A bit step is the shift xor the polynomial masked by the bit shifted out. -/
theorem crcBit_eq_xor (c : UInt32) :
    Png.Spec.Crc.crcBit c =
      (c >>> 1) ^^^ (if c &&& 1 = 1 then Png.Spec.Crc.polynomial else 0) := by
  unfold Png.Spec.Crc.crcBit
  split <;> simp [UInt32.xor_comm]

/-- The polynomial masked by the bit shifted out is linear in the register. -/
theorem polynomial_mask_xor (x y : UInt32) :
    (if (x ^^^ y) &&& 1 = 1 then Png.Spec.Crc.polynomial else 0) =
      (if x &&& 1 = 1 then Png.Spec.Crc.polynomial else 0) ^^^
        (if y &&& 1 = 1 then Png.Spec.Crc.polynomial else 0) := by
  rw [xor_and_one]
  rcases and_one_eq_zero_or_one x with hx | hx <;>
    rcases and_one_eq_zero_or_one y with hy | hy <;> simp [hx, hy]

/-- A bit step is linear: the step of a xor is the xor of the steps. -/
theorem crcBit_xor (x y : UInt32) :
    Png.Spec.Crc.crcBit (x ^^^ y) = Png.Spec.Crc.crcBit x ^^^ Png.Spec.Crc.crcBit y := by
  rw [crcBit_eq_xor, crcBit_eq_xor x, crcBit_eq_xor y, polynomial_mask_xor,
    UInt32.shiftRight_xor]
  ac_rfl

/-- `k` bit steps are linear. -/
theorem crcBits_xor (k : Nat) (x y : UInt32) :
    Png.Spec.Crc.crcBits k (x ^^^ y) = Png.Spec.Crc.crcBits k x ^^^ Png.Spec.Crc.crcBits k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [Png.Spec.Crc.crcBits, crcBit_xor, ih]

/-! ## Bit steps from a register whose low bits are 0 are a shift -/

/-- A bit step from an even register is a shift right by one. -/
theorem crcBit_of_even (y : UInt32) (h : y.toNat % 2 = 0) : Png.Spec.Crc.crcBit y = y >>> 1 := by
  have h1 : y &&& 1 ≠ 1 := by
    intro h1
    have := congrArg UInt32.toNat h1
    simp [Nat.and_one_is_mod, h] at this
  simp [Png.Spec.Crc.crcBit, h1]

/-- `k` bit steps from a register whose low `k` bits are 0 are a shift right by `k`. -/
theorem toNat_crcBits_of_mod (k : Nat) (y : UInt32) (h : y.toNat % 2 ^ k = 0) :
    (Png.Spec.Crc.crcBits k y).toNat = y.toNat / 2 ^ k := by
  induction k generalizing y with
  | zero => simp [Png.Spec.Crc.crcBits]
  | succ k ih =>
    have hs : y.toNat % 2 ^ (k + 1) = y.toNat % 2 + 2 * (y.toNat / 2 % 2 ^ k) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    have h2 : y.toNat % 2 = 0 := by omega
    have hk : (y >>> 1).toNat % 2 ^ k = 0 := by
      simp only [UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.reduceMod,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
      omega
    rw [Png.Spec.Crc.crcBits, crcBit_of_even y h2, ih _ hk]
    simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-! ## One table step is eight bit steps -/

/-- Eight bit steps from a register are the eight steps from its low byte (a table entry) xor
the register shifted right by eight. -/
theorem crcBits_eight (x : UInt32) :
    Png.Spec.Crc.crcBits 8 x = Png.Spec.Crc.crcBits 8 (x &&& 0xFF) ^^^ (x >>> 8) := by
  have h255 : x.toNat &&& 255 = x.toNat % 256 := Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  have hhi : Png.Spec.Crc.crcBits 8 ((x &&& 0xFF) ^^^ x) = x >>> 8 := by
    apply UInt32.toNat_inj.mp
    rw [toNat_crcBits_of_mod]
    · simp only [UInt32.toNat_xor, UInt32.toNat_and, UInt32.reduceToNat, h255,
        UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_xor]
    · simp only [UInt32.toNat_xor, UInt32.toNat_and, UInt32.reduceToNat, h255]
      rw [Nat.xor_mod_two_pow, Nat.mod_mod, Nat.xor_self]
  conv => lhs; rw [← xor_xor_cancel_left (x &&& 0xFF) x]
  rw [crcBits_xor, hhi]

/-- One table step is eight bit steps: with a byte `i` xored into the register `c`, the table
entry of the low byte xor `c` shifted right by eight is the eight bit steps from `c ^^^ i`. -/
theorem crcBits_eight_xor (c i : UInt32) (hi : i.toNat < 256) :
    Png.Spec.Crc.crcBits 8 ((c ^^^ i) &&& 0xFF) ^^^ (c >>> 8) =
      Png.Spec.Crc.crcBits 8 (c ^^^ i) := by
  have hi8 : i >>> 8 = 0 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.reduceMod,
      Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hi
  rw [crcBits_eight (c ^^^ i), UInt32.shiftRight_xor, hi8, UInt32.xor_zero]

/-! ## The decoder -/

/-- The decoder's `k` bit steps, which build its table, are the spec's. -/
theorem decoder_crcBits_eq_spec (k : Nat) (c : UInt32) :
    Png.Decoder.Crc.crcBits k c = Png.Spec.Crc.crcBits k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

/-- The decoder's table entry at an index below 256 is the eight bit steps from the index. -/
theorem decoder_crcTable_getD (j : UInt32) (h : j.toNat < 256) :
    Png.Decoder.Crc.crcTable.getD j.toNat 0 = Png.Spec.Crc.crcBits 8 j := by
  simp [Png.Decoder.Crc.crcTable, h, decoder_crcBits_eq_spec]

/-- The decoder's byte step, one table lookup, is the spec's. -/
theorem decoder_crcByte_eq_spec (c : UInt32) (b : UInt8) :
    Png.Decoder.Crc.crcByte c b = Png.Spec.Crc.crcByte c b := by
  have hlo : ((c ^^^ b.toUInt32) &&& 0xFF).toNat < 256 := by
    simp only [UInt32.toNat_and, UInt32.reduceToNat]
    exact Nat.lt_succ_of_le Nat.and_le_right
  rw [Png.Decoder.Crc.crcByte, decoder_crcTable_getD _ hlo,
    crcBits_eight_xor c b.toUInt32 b.toNat_lt, Png.Spec.Crc.crcByte]

/-- The decoder's register after a list of bytes is the spec's. -/
theorem decoder_crcUpdate_eq_spec (c : UInt32) (data : List UInt8) :
    Png.Decoder.Crc.crcUpdate c data = Png.Spec.Crc.crcUpdate c data := by
  induction data generalizing c with
  | nil => rfl
  | cons b data ih =>
    simp only [Png.Decoder.Crc.crcUpdate, Png.Spec.Crc.crcUpdate, List.foldl_cons,
      decoder_crcByte_eq_spec] at ih ⊢
    exact ih _

/-- The decoder's CRC-32 of a list of bytes is the spec's (`png-3.md §5.5`). -/
theorem decoder_crc32_eq_spec (l : List UInt8) :
    Png.Decoder.Crc.crc32 l = Png.Spec.Crc.crc32 l := by
  rw [Png.Decoder.Crc.crc32, Png.Spec.Crc.crc32, decoder_crcUpdate_eq_spec]

/-- The decoder's chunk CRC, over the chunk type and the chunk data, is the spec's
(`png-3.md §5.3`). -/
theorem decoder_chunk_crc_eq_spec (t d : List UInt8) :
    Png.Decoder.Crc.chunkCrc t d = Png.Spec.Crc.chunkCrc t d :=
  decoder_crc32_eq_spec (t ++ d)

/-! ## The oracle's table -/

/-- The loop body of the oracle's table, the inner loop of `make_crc_table` (`png-3.md §D`), is
the spec's bit step. -/
theorem oracle_table_step_eq_crcBit (c : UInt32) :
    (if (c &&& 1 != 0) = true then (0xedb88320 : UInt32) ^^^ c >>> 1 else c >>> 1) =
      Png.Spec.Crc.crcBit c := by
  rcases and_one_eq_zero_or_one c with h | h <;>
    simp [Png.Spec.Crc.crcBit, Png.Spec.Crc.polynomial, h]

/-- Folding the bit step over a list, whatever its elements, is that many bit steps. -/
theorem foldl_crcBit {α : Type} (l : List α) (c : UInt32) :
    l.foldl (fun c _ => Png.Spec.Crc.crcBit c) c = Png.Spec.Crc.crcBits l.length c := by
  induction l generalizing c with
  | nil => rfl
  | cons _ l ih => exact ih _

/-- The oracle's table entry `n` is the eight bit steps from `n`. -/
theorem oracle_crcTable_getElem (n : Nat) (h : n < 256) :
    Png.Oracle.Chunk.crcTable[n] = Png.Spec.Crc.crcBits 8 n.toUInt32 := by
  simp only [Png.Oracle.Chunk.crcTable, Vector.getElem_ofFn,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind,
    oracle_table_step_eq_crcBit, foldl_crcBit, List.length_range']
  rfl

/-- The oracle's table and the decoder's are the same table. -/
theorem oracle_crcTable_toArray_eq_decoder :
    Png.Oracle.Chunk.crcTable.toArray = Png.Decoder.Crc.crcTable := by
  apply Array.ext
  · simp [Png.Decoder.Crc.crcTable]
  · intro n h1 _
    have hn : n < 256 := by simpa using h1
    rw [Vector.getElem_toArray, oracle_crcTable_getElem n hn]
    simp [Png.Decoder.Crc.crcTable, decoder_crcBits_eq_spec]

/-- The oracle's byte step, one table lookup, is the spec's. -/
theorem oracle_crcByte_eq_spec (c : UInt32) (b : UInt8) :
    Png.Oracle.Chunk.crcTable[(c.toUInt8 ^^^ b).toNat]'(UInt8.toNat_lt _) ^^^ (c >>> 8) =
      Png.Spec.Crc.crcByte c b := by
  have hidx : (c.toUInt8 ^^^ b).toNat.toUInt32 = (c ^^^ b.toUInt32) &&& 0xFF := by
    apply UInt32.toNat_inj.mp
    have hlt : c.toNat % 2 ^ 8 ^^^ b.toNat < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) b.toNat_lt) (by decide)
    have h255 : (c.toNat ^^^ b.toNat) &&& 255 = (c.toNat ^^^ b.toNat) % 2 ^ 8 :=
      Nat.and_two_pow_sub_one_eq_mod _ 8
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat', UInt8.toNat_xor, UInt32.toNat_toUInt8,
      UInt32.toNat_and, UInt32.toNat_xor, UInt8.toNat_toUInt32, UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt hlt, h255, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt b.toNat_lt]
  rw [oracle_crcTable_getElem _ (UInt8.toNat_lt _), hidx,
    crcBits_eight_xor c b.toUInt32 b.toNat_lt, Png.Spec.Crc.crcByte]

/-! ## The oracle's loops over a `ByteArray` -/

/-- `ByteArray.forIn`'s loop, `i` bytes from the end, with a body that always yields, is the
fold of the body over the last `i` bytes. -/
theorem byteArray_forIn_loop_eq_foldl {β : Type} (as : ByteArray) (g : β → UInt8 → β) (i : Nat)
    (h : i ≤ as.size) (s : β) :
    ByteArray.forIn.loop (m := Id) as (fun b s => pure (ForInStep.yield (g s b))) i h s =
      pure ((as.data.toList.drop (as.size - i)).foldl g s) := by
  induction i generalizing s with
  | zero => simp [ByteArray.forIn.loop, List.drop_of_length_le]
  | succ i ih =>
    have hlt : as.size - (i + 1) < as.data.toList.length := by
      simp only [Array.length_toList, ByteArray.size_data]
      omega
    have hidx : as.size - 1 - i = as.size - (i + 1) := by omega
    have hdrop : as.size - (i + 1) + 1 = as.size - i := by omega
    rw [ByteArray.forIn.loop, List.drop_eq_getElem_cons hlt]
    simp only [pure_bind, List.foldl_cons, ih, hdrop, hidx, Array.getElem_toList,
      ByteArray.getElem_eq_getElem_data]

/-- A `for` loop over a `ByteArray` whose body always yields is the fold of the body over its
bytes. -/
theorem byteArray_forIn_eq_foldl {β : Type} (as : ByteArray) (g : β → UInt8 → β) (s : β) :
    forIn (m := Id) as s (fun b s => pure (ForInStep.yield (g s b))) =
      pure (as.data.toList.foldl g s) := by
  simp only [forIn, ByteArray.forIn, byteArray_forIn_loop_eq_foldl, Nat.sub_self,
    List.drop_zero]

/-- `ByteArray.get!` at an index in range is the byte there. -/
theorem byteArray_get!_eq_getElem (bs : ByteArray) (i : Nat) (h : i < bs.data.toList.length) :
    bs.get! i = bs.data.toList[i] := by
  rcases bs with ⟨data⟩
  simp only [ByteArray.get!, Array.getElem_toList]
  exact getElem!_pos data i (by simpa using h)

/-- `ByteArray.toList`'s loop from index `i`, with the bytes `r` collected so far (newest
first), is those bytes in order followed by the bytes from `i`. -/
theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r hi ih =>
    have hlt : i < bs.data.toList.length := by simpa using hi
    rw [ByteArray.toList.loop]
    simp only [hi, ↓reduceIte]
    rw [ih, List.drop_eq_getElem_cons hlt, byteArray_get!_eq_getElem bs i hlt]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  | case2 i r hi =>
    have hle : bs.data.toList.length ≤ i := by
      simp only [Array.length_toList, ByteArray.size_data]
      omega
    rw [ByteArray.toList.loop]
    simp only [hi, ↓reduceIte, List.drop_eq_nil_of_le hle, List.append_nil]

/-- The bytes of a `ByteArray`, as the spec reads them, are those of its `data`. -/
theorem byteArray_toList_eq_data_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, byteArray_toList_loop_eq]

/-! ## The oracle's CRC-32 -/

/-- The oracle's `crc32 crc buf` is the spec's register after the bytes of `buf` from the
complement of `crc`, complemented. -/
theorem oracle_crc32_eq_crcUpdate (crc : UInt32) (buf : ByteArray) :
    Png.Oracle.Chunk.crc32 crc buf = ~~~Png.Spec.Crc.crcUpdate (~~~crc) buf.toList := by
  simp only [Png.Oracle.Chunk.crc32, byteArray_forIn_eq_foldl, pure_bind,
    oracle_crcByte_eq_spec, byteArray_toList_eq_data_toList]
  rfl

/-- The oracle's CRC-32 of a `ByteArray`, from 0, is the spec's CRC-32 of its bytes
(`png-3.md §5.5`). -/
theorem oracle_crc32_eq_spec (b : ByteArray) :
    Png.Oracle.Chunk.crc32 0 b = Png.Spec.Crc.crc32 b.toList := by
  rw [oracle_crc32_eq_crcUpdate, Png.Spec.Crc.crc32, UInt32.not_zero,
    show (0xFFFFFFFF : UInt32) = -1 from rfl, UInt32.xor_neg_one]

/-- The oracle's `crc32` of no bytes leaves the CRC as it is: `png_reset_crc`'s
`crc32(0, Z_NULL, 0)` is 0. -/
theorem oracle_crc32_empty (crc : UInt32) : Png.Oracle.Chunk.crc32 crc ByteArray.empty = crc := by
  rw [oracle_crc32_eq_crcUpdate, byteArray_toList_eq_data_toList]
  simp

/-- Calls of the oracle's `crc32` chain: continuing from the CRC of `a` over `b` is the CRC of
`a ++ b`, from any starting CRC. -/
theorem oracle_crc32_crc32 (crc : UInt32) (a b : ByteArray) :
    Png.Oracle.Chunk.crc32 (Png.Oracle.Chunk.crc32 crc a) b =
      Png.Oracle.Chunk.crc32 crc (a ++ b) := by
  simp only [oracle_crc32_eq_crcUpdate, UInt32.not_not, byteArray_toList_eq_data_toList,
    ByteArray.toList_data_append, Png.Spec.Crc.crcUpdate_append]

/-- The oracle's CRC-32 of `a`, continued over `b` as `png_calculate_crc` continues a chunk's CRC
over its next piece (`png.c:151-200`), is the CRC-32 of `a ++ b`. -/
theorem oracle_crc32_append (a b : ByteArray) :
    Png.Oracle.Chunk.crc32 (Png.Oracle.Chunk.crc32 0 a) b = Png.Oracle.Chunk.crc32 0 (a ++ b) :=
  oracle_crc32_crc32 0 a b

end Png.Proofs.Crc

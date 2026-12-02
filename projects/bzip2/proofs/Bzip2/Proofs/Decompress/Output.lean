import Bzip2.Proofs.Decompress.Symbols
import Bzip2.Proofs.Bwt
import Bzip2.Proofs.Rle
import Bzip2.Proofs.Crc

/-!
# Decompression proofs: a block's bytes

WIP
-/

namespace Bzip2.Proofs.Decompress.Output

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Proofs.Rle.Output

/-! ### Randomised blocks -/

/-- The specification's `derandomise` from the state `remaining`, `position` of its loop. -/
def derandAux : Nat → Nat → List UInt8 → List UInt8
  | _, _, [] => []
  | r, p, x :: xs =>
    if r = 0 then
      (if Spec.Format.randomNumbers.getD p 0 - 1 = 1 then x ^^^ 1 else x) ::
        derandAux (Spec.Format.randomNumbers.getD p 0 - 1) ((p + 1) % 512) xs
    else (if r - 1 = 1 then x ^^^ 1 else x) :: derandAux (r - 1) p xs

/-- The step of `derandomise`'s loop. -/
def derandStep (s : Nat × Nat × List UInt8) (x : UInt8) : Nat × Nat × List UInt8 :=
  if s.1 = 0 then
    (Spec.Format.randomNumbers.getD s.2.1 0 - 1, (s.2.1 + 1) % 512,
      (if Spec.Format.randomNumbers.getD s.2.1 0 - 1 = 1 then x ^^^ 1 else x) :: s.2.2)
  else (s.1 - 1, s.2.1, (if s.1 - 1 = 1 then x ^^^ 1 else x) :: s.2.2)

theorem foldl_derandStep (xs : List UInt8) : ∀ (r p : Nat) (out : List UInt8),
    (xs.foldl derandStep (r, p, out)).2.2.reverse = out.reverse ++ derandAux r p xs := by
  induction xs with
  | nil => intro r p out; simp [derandAux]
  | cons x xs ih =>
    intro r p out
    simp only [List.foldl_cons]
    by_cases hr : r = 0
    · simp only [derandStep, hr, ↓reduceIte, derandAux]
      rw [ih]
      simp
    · simp only [derandStep, hr, ↓reduceIte, derandAux]
      rw [ih]
      simp

theorem derandomise_eq (xs : List UInt8) : Spec.Format.derandomise xs = derandAux 0 0 xs := by
  unfold Spec.Format.derandomise
  simp only [Id.run]
  rw [Rle.Split.forIn_eq_foldl xs _ _ derandStep (fun a b => by
    simp only [derandStep]
    split <;> rfl)]
  have := foldl_derandStep xs 0 0 []
  simp only [List.reverse_nil, List.nil_append] at this
  exact this

/-- The bytes of the walk of a block that is not randomised depend only on where it starts. -/
theorem walkBytes_false_congr (tt : Array UInt32) : ∀ (n : Nat) (w w' : Walk),
    w.tPos = w'.tPos → walkBytes tt false w n = walkBytes tt false w' n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro w w' h
    simp only [walkBytes, Walk.next, Bool.false_eq_true, ↓reduceIte, h]
    congr 1
    exact ih _ _ rfl

/-- `BZ2_rNums` (`randtable.c:27-79`) as the oracle and the specification write it. -/
theorem rNums_get (p : Nat) : Rand.rNums[p]! = Spec.Format.randomNumbers.getD p 0 := by
  have h : Rand.rNums.toList = Spec.Format.randomNumbers := rfl
  rw [← Array.getElem!_toList, h]
  by_cases hp : p < Spec.Format.randomNumbers.length
  · rw [getElem!_pos _ p hp, List.getD_eq_getElem _ _ hp]
  · rw [getElem!_neg _ p hp, List.getD_eq_default _ _ (by omega)]
    rfl

/-- The walk of a randomised block yields the walk's bytes with the low bit flipped where the
specification's `derandomise` flips it, from the same state of the mask. -/
theorem walkBytes_true (tt : Array UInt32) : ∀ (n : Nat) (w : Walk), w.rand.rTPos < 512 →
    walkBytes tt true w n = derandAux w.rand.rNToGo w.rand.rTPos (walkBytes tt false w n) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro w hw
    obtain ⟨tPos, used, ⟨r, p⟩⟩ := w
    simp only at hw
    by_cases hr : r = 0
    · subst hr
      have hp : (if p + 1 == 512 then 0 else p + 1) = (p + 1) % 512 := by
        by_cases h512 : p + 1 = 512
        · simp [h512]
        · have : (p + 1 == 512) = false := by simpa using h512
          rw [this]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      simp only [walkBytes, Walk.next, Rand.next, ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, derandAux, rNums_get, hp]
      congr 1
      · simp only [beq_iff_eq]
      · rw [ih _ (by simp only; omega)]
        congr 1
        exact walkBytes_false_congr tt n _ _ rfl
    · have hr' : (r == 0) = false := by simpa using hr
      simp only [walkBytes, Walk.next, Rand.next, hr', Bool.false_eq_true, ↓reduceIte,
        derandAux, hr]
      congr 1
      · simp only [beq_iff_eq]
      · rw [ih _ (by simp only; omega)]
        congr 1
        exact walkBytes_false_congr tt n _ _ rfl

/-- The bytes of a randomised block, once the oracle's walk is done, are the specification's
`derandomise` of the bytes the same walk yields without the mask. -/
theorem walkFrom_true (tt : Array UInt32) (origPtr nblock : Nat) :
    walkFrom tt true origPtr nblock =
      Spec.Format.derandomise (walkFrom tt false origPtr nblock) := by
  rw [derandomise_eq, walkFrom, walkFrom, walkBytes_true tt nblock _ (by simp [start, Rand.init])]
  rfl

/-! ### The block's bytes and CRC -/

/-- The block CRC of decoded bytes, as the oracle computes it, is the specification's
(`bzlib.c:824-831` compares it with the stored one). -/
theorem crc_eq (l : List UInt8) :
    (Crc.finalise (l.foldl Crc.updateByte Crc.init)).toBitVec =
      Spec.Crc.blockCrc (l.map fun b => BitVec.ofNat 8 b.toNat) := by
  have hfold : ∀ (l : List UInt8) (c : UInt32), (l.foldl Crc.updateByte c).toBitVec =
      (l.map UInt8.toBitVec).foldl Spec.Crc.crcUpdate c.toBitVec := by
    intro l
    induction l with
    | nil => intro c; rfl
    | cons b bs ih =>
      intro c
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, Proofs.Crc.updateByte_eq_spec]
  have hmap : (l.map fun b => BitVec.ofNat 8 b.toNat) = l.map UInt8.toBitVec := by
    apply List.map_congr_left
    intro b _
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hmap]
  unfold Crc.finalise Spec.Crc.blockCrc Spec.Crc.crc32
  rw [UInt32.toBitVec_not, hfold]
  rfl

/-- The bytes the specification's `readBlock` hands to RLE1 decoding: the inverse transform of
the last column `L` from `origPtr`, derandomised if the block is randomised. -/
def rleOf (randomised : Bool) (L : List UInt8) (origPtr : Nat) : List UInt8 :=
  if randomised then Spec.Format.derandomise (Spec.Bwt.decodeBwt L origPtr)
  else Spec.Bwt.decodeBwt L origPtr

/-- `Block.output` on the block that `Symbols.decode` builds from the last column `L`, once
`origPtr` is below its length (`decompress.c:497-498`): the RLE1 decoding of `rleOf`, an error
when it ends right after four equal bytes, and the CRC check. -/
theorem output_spec (h : Decompress.Header.Header) (L : List UInt8) (hL : L.length < 2 ^ 24)
    (hp : h.origPtr < L.length) :
    output h (Rle.Symbols.blockOf L) =
      if cut (rleOf h.blockRandomised L h.origPtr) then
        .error (.data "Block: run cut off by the block end")
      else if Crc.finalise ((Spec.Rle1.decodeRle1 (rleOf h.blockRandomised L h.origPtr)).foldl
          Crc.updateByte Crc.init) != h.storedBlockCRC
      then .error (.data "Block: block CRC mismatch")
      else .ok { bytes := ⟨(Spec.Rle1.decodeRle1 (rleOf h.blockRandomised L h.origPtr)).toArray⟩,
                 blockCRC := Crc.finalise ((Spec.Rle1.decodeRle1
                   (rleOf h.blockRandomised L h.origPtr)).foldl Crc.updateByte Crc.init) } := by
  have hsize : (Rle.Symbols.blockOf L).tt.size = L.length := by simp [Rle.Symbols.blockOf]
  have hc : cftab (Rle.Symbols.blockOf L).unzftab (Rle.Symbols.blockOf L).tt.size =
      .ok (Bwt.Links.cumArr L) := by
    have hu : (Rle.Symbols.blockOf L).unzftab = Rle.Symbols.unzOf L := by
      simp only [Rle.Symbols.blockOf]
    have h32 : L.length < 2 ^ 32 := Nat.lt_trans hL (by norm_num)
    rw [hsize, hu]
    exact Bwt.Links.cftab_blockOf L h32
  have hw : walkFrom (links (Rle.Symbols.blockOf L).tt (Bwt.Links.cumArr L)) h.blockRandomised
      h.origPtr (Rle.Symbols.blockOf L).tt.size = rleOf h.blockRandomised L h.origPtr := by
    rw [hsize]
    cases hr : h.blockRandomised
    · rw [Bwt.Links.walkFrom_blockOf L _ hL hp]
      rfl
    · rw [walkFrom_true, Bwt.Links.walkFrom_blockOf L _ hL hp]
      rfl
  rw [Rle.Output.output_eq h _ _ (by rw [hsize]; exact hp) hc]
  simp only [hw]

end Bzip2.Proofs.Decompress.Output

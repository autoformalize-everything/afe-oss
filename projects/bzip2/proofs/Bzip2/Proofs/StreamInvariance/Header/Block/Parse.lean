import Bzip2.Proofs.StreamInvariance.Header.Block.Defs

/-!
# Stream invariance, block header: what `Header.parse` returns

`parse_eq` says what `Header.parse` returns, given what each of its steps does: the loops
(`flagBody`, `mapBody`, `selBody`, `tableBody`, the bodies `Header.Block.Defs` writes out) and the
reads of the fixed-size fields. It is about the oracle only: the proofs of the other modules of
`Header.Block` say that the parser's arms make each of those steps, and
`Header.block_header_of_size` puts the two together.
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Parse

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress
  Bzip2.Proofs.StreamInvariance.Header.Block.Defs

/-- `Header.parse level ra` returns the header of the fields it reads, when its reads of the block
CRC, the randomisation bit and `origPtr` take what they do, `origPtr` is in range, and each of its
loops returns what it does (the number of tables is two to six, there is at least one selector and
one byte in use, and the selectors are below the number of tables). -/
theorem parse_eq (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) {ra rA rB r₃ : BitReader}
    {crc ptr : UInt32} {b : Bool}
    (hcrc : ra.readBits 32 = .ok (crc, rA)) (hb : rA.readBit = .ok (b, rB))
    (hptr : rB.readBits 24 = .ok (ptr, r₃)) (hle : ptr.toNat ≤ 10 + 100000 * level)
    {r₄ r₅ : BitReader} {ax : Array Bool} {ux : Array UInt8}
    (hflags : forIn [:16] (r₃, Array.replicate 16 false) flagBody = .ok (r₄, ax))
    (hmap : forIn [:16] (r₄, (#[] : Array UInt8)) (mapBody ax) = .ok (r₅, ux))
    (hne : ux ≠ #[])
    {g cnt : UInt32} {r₆ r₇ r₈ : BitReader} {sel : Array Nat}
    (hg : r₅.readBits 3 = .ok (g, r₆)) (hg2 : 2 ≤ g.toNat) (hg6 : g.toNat ≤ 6)
    (hcnt : r₆.readBits 15 = .ok (cnt, r₇)) (hc1 : 1 ≤ cnt.toNat)
    (hsel : forIn [:cnt.toNat] (r₇, (#[] : Array Nat)) (selBody g.toNat) = .ok (r₈, sel))
    (hlt : ∀ c ∈ sel.toList, c < g.toNat)
    {r₉ : BitReader} {tbls : Array Huffman.Tables}
    (htab : forIn [:g.toNat] (r₈, (#[] : Array Huffman.Tables)) (tableBody (ux.size + 2)) =
      .ok (r₉, tbls)) :
    Header.parse level ra = .ok
      ({ storedBlockCRC := crc
         blockRandomised := b
         origPtr := ptr.toNat
         usedBytes := ux
         alphaSize := ux.size + 2
         selectors := (Spec.Format.undoSelectors g.toNat sel.toList).toArray
         tables := tbls }, r₉) := by
  unfold Header.parse
  have h1 : ¬ level < 1 := by omega
  have h2 : ¬ level > 9 := by omega
  simp only [h1, h2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine ok_bind (a := (crc, rA)) hcrc ?_
  dsimp only
  refine ok_bind (a := (b, rB)) hb ?_
  dsimp only
  refine ok_bind (a := (ptr, r₃)) hptr ?_
  dsimp only
  have hp : ¬ ptr.toNat > 10 + 100000 * level := by omega
  simp only [hp, ↓reduceIte]
  refine ok_bind (a := (r₄, ax)) hflags ?_
  dsimp only
  refine ok_bind (a := (r₅, ux)) hmap ?_
  dsimp only
  have hE : ux.isEmpty = false := by
    cases ux with
    | mk l =>
      cases l with
      | nil => exact absurd rfl hne
      | cons x l => rfl
  simp only [hE, Bool.false_eq_true, ↓reduceIte]
  refine ok_bind (a := (g, r₆)) hg ?_
  dsimp only
  have hg1 : (decide (g.toNat < 2) || decide (g.toNat > 6)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [hg1, Bool.false_eq_true, ↓reduceIte]
  refine ok_bind (a := (cnt, r₇)) hcnt ?_
  dsimp only
  have hn1 : (cnt.toNat == 0) = false := by simp; omega
  simp only [hn1, Bool.false_eq_true, ↓reduceIte]
  refine ok_bind (a := (r₈, sel)) hsel ?_
  dsimp only
  obtain ⟨pos, hpos⟩ := Bzip2.Proofs.Decompress.Header.mtf_eq g.toNat sel hlt
  refine ok_bind (a := (pos, (Spec.Format.undoSelectors g.toNat sel.toList).toArray)) hpos ?_
  dsimp only
  refine ok_bind (a := (r₉, tbls)) htab ?_
  rfl

end Bzip2.Proofs.StreamInvariance.Header.Block.Parse

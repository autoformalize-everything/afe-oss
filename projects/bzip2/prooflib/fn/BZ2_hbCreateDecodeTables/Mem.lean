module

public import ProofLib
public import fn.BZ2_hbCreateDecodeTables.Bytes
import ProofLib.IPM
import ProofLib.VDec.IR.Focus

/-!
# Separation-logic views of `limit` and `base` for `BZ2_hbCreateDecodeTables`

* `ptsTo_intBytes23`: an `Int32[23]` array as `base[0]` and the eleven pairs
  `base[2k-1], base[2k]` that clang's `stp`/`ldp` of `huffman.c:188` touch
  (`0x128`..`0x1a0`), from `base + 4` to `base + 84`;
* `limit_mid`, `limit_merge`: the four stores of `q0 = 0` that zero `limit` (`huffman.c:190`,
  `0x1a4`..`0x1b0`): `stur q0` to bytes `76 ..< 92`, `stp q0, q0` to `16 ..< 48` and to
  `48 ..< 80` (overlapping the `stur` in bytes `76 ..< 80`), `str q0` to `0 ..< 16`; the same
  pattern zeroes `base` (`huffman.c:185`, `0x1c`..`0x28`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 AtomSep AtomSep.IPM

/-- An `Int32[23]` array as its entry 0 and the eleven pairs at `+4`, `+12`, ..., `+84`. -/
theorem ptsTo_intBytes23 (a : BitVec 64) (X : Array Int) (hX : X.size = 23) :
    ptsTo a .full (intBytes X) =
      (ptsTo a .full (leBytes32 (BitVec.ofInt 32 X[0]!)) ∗
        ptsTo (a + 4#64) .full (leBytes32 (BitVec.ofInt 32 X[1]!) ++ leBytes32 (BitVec.ofInt 32 X[2]!)) ∗
        ptsTo (a + 12#64) .full (leBytes32 (BitVec.ofInt 32 X[3]!) ++ leBytes32 (BitVec.ofInt 32 X[4]!)) ∗
        ptsTo (a + 20#64) .full (leBytes32 (BitVec.ofInt 32 X[5]!) ++ leBytes32 (BitVec.ofInt 32 X[6]!)) ∗
        ptsTo (a + 28#64) .full (leBytes32 (BitVec.ofInt 32 X[7]!) ++ leBytes32 (BitVec.ofInt 32 X[8]!)) ∗
        ptsTo (a + 36#64) .full (leBytes32 (BitVec.ofInt 32 X[9]!) ++ leBytes32 (BitVec.ofInt 32 X[10]!)) ∗
        ptsTo (a + 44#64) .full (leBytes32 (BitVec.ofInt 32 X[11]!) ++ leBytes32 (BitVec.ofInt 32 X[12]!)) ∗
        ptsTo (a + 52#64) .full (leBytes32 (BitVec.ofInt 32 X[13]!) ++ leBytes32 (BitVec.ofInt 32 X[14]!)) ∗
        ptsTo (a + 60#64) .full (leBytes32 (BitVec.ofInt 32 X[15]!) ++ leBytes32 (BitVec.ofInt 32 X[16]!)) ∗
        ptsTo (a + 68#64) .full (leBytes32 (BitVec.ofInt 32 X[17]!) ++ leBytes32 (BitVec.ofInt 32 X[18]!)) ∗
        ptsTo (a + 76#64) .full (leBytes32 (BitVec.ofInt 32 X[19]!) ++ leBytes32 (BitVec.ofInt 32 X[20]!)) ∗
        ptsTo (a + 84#64) .full (leBytes32 (BitVec.ofInt 32 X[21]!) ++ leBytes32 (BitVec.ofInt 32 X[22]!))) := by
  have hl : intBytes X =
      leBytes32 (BitVec.ofInt 32 X[0]!) ++
        ((leBytes32 (BitVec.ofInt 32 X[1]!) ++ leBytes32 (BitVec.ofInt 32 X[2]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[3]!) ++ leBytes32 (BitVec.ofInt 32 X[4]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[5]!) ++ leBytes32 (BitVec.ofInt 32 X[6]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[7]!) ++ leBytes32 (BitVec.ofInt 32 X[8]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[9]!) ++ leBytes32 (BitVec.ofInt 32 X[10]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[11]!) ++ leBytes32 (BitVec.ofInt 32 X[12]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[13]!) ++ leBytes32 (BitVec.ofInt 32 X[14]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[15]!) ++ leBytes32 (BitVec.ofInt 32 X[16]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[17]!) ++ leBytes32 (BitVec.ofInt 32 X[18]!)) ++
          ((leBytes32 (BitVec.ofInt 32 X[19]!) ++ leBytes32 (BitVec.ofInt 32 X[20]!)) ++
          (leBytes32 (BitVec.ofInt 32 X[21]!) ++ leBytes32 (BitVec.ofInt 32 X[22]!)))))))))))) := by
    obtain ⟨l⟩ := X
    simp only [List.size_toArray] at hX
    rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19, _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hX; done)
    simp [intBytes, wordsBytes]
  conv =>
    lhs
    rw [hl,
      VDec.IR.ptsTo_append_eq (addr := a) (addr2 := a + 4#64) rfl (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 4#64) (addr2 := a + 12#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 12#64) (addr2 := a + 20#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 20#64) (addr2 := a + 28#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 28#64) (addr2 := a + 36#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 36#64) (addr2 := a + 44#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 44#64) (addr2 := a + 52#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 52#64) (addr2 := a + 60#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 60#64) (addr2 := a + 68#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 68#64) (addr2 := a + 76#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp),
      VDec.IR.ptsTo_append_eq (addr := a + 76#64) (addr2 := a + 84#64)
        (by rw [BitVec.add_assoc]; rfl) (by simp)]

/-- `stur q0, [x, #0x4c]` wrote bytes `76 ..< 92`; before `stp q0, q0, [x, #0x30]` the first four
of them are given back as uninitialised memory to make the 32 bytes from `48`. -/
theorem limit_mid (a : BitVec 64) :
    (ptsToUninit (a + BitVec.ofNat 64 (16 + 32)) (76 - (16 + 32)) ∗
      ptsTo (a + 76#64) .full (leBytes128 0#128)) ⊢
      |==> (ptsToUninit (a + 48#64) 32 ∗ ptsTo (a + 80#64) .full (List.replicate 12 0#8)) := by
  have hz : leBytes128 0#128 = List.replicate 4 0#8 ++ List.replicate 12 0#8 := by decide
  have ha : a + 76#64 + BitVec.ofNat 64 (List.replicate 4 0#8).length = a + 80#64 := by
    simp only [List.length_replicate]; rw [BitVec.add_assoc]; rfl
  rw [hz, ptsTo_append (by simp), ha]
  have hm : (ptsToUninit (a + BitVec.ofNat 64 (16 + 32)) (76 - (16 + 32)) ∗
      ptsToUninit (a + 76#64) 4) ⊢ ptsToUninit (a + 48#64) 32 :=
    EnvsEntails.ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) (by decide)
  have hu := ptsTo_uninit_of_full (a + 76#64) (List.replicate 4 0#8)
  simp only [List.length_replicate] at hu
  iStart as ⟨hu28, hz4, hz12⟩
  iMod (hu) as hu4
  iModIntro
  iDestruct (hm) with [hu28 hu4] as hu32
  iFrame

/-- The zeroed array after the four stores, in the form the store steps leave it in (the
empty remainder of the carving is dropped). -/
theorem limit_merge (a : BitVec 64) :
    (ptsTo a .full (leBytes128 0#128) ∗ ptsTo (a + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (a + BitVec.ofNat 64 (16 + 16)) .full (leBytes128 0#128) ∗
      ptsTo (a + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (a + BitVec.ofNat 64 (48 + 16)) .full (leBytes128 0#128) ∗
      ptsTo (a + 80#64) .full (List.replicate 12 0#8)) ⊢
      ptsTo a .full (intBytes (Array.replicate 23 0)) := by
  have hz : intBytes (Array.replicate 23 (0 : Int)) =
      leBytes128 0#128 ++ (leBytes128 0#128 ++ (leBytes128 0#128 ++ (leBytes128 0#128 ++
        (leBytes128 0#128 ++ List.replicate 12 0#8)))) := by decide
  rw [hz, VDec.IR.ptsTo_append_eq (addr2 := a + 16#64) rfl (by simp),
    VDec.IR.ptsTo_append_eq (addr2 := a + BitVec.ofNat 64 (16 + 16)) (by rw [BitVec.add_assoc]; rfl) (by simp),
    VDec.IR.ptsTo_append_eq (addr2 := a + 48#64) (by rw [BitVec.add_assoc]; rfl) (by simp),
    VDec.IR.ptsTo_append_eq (addr2 := a + BitVec.ofNat 64 (48 + 16)) (by rw [BitVec.add_assoc]; rfl)
      (by simp),
    VDec.IR.ptsTo_append_eq (addr2 := a + 80#64) (by rw [BitVec.add_assoc]; rfl) (by simp)]
  iStart as ⟨h0, h1, h2, h3, h4, h5⟩
  iFrame

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

import Bzip2.Proofs.Rle.MtfEncode

/-!
# How many symbols `generateMtf` writes

`generateMTFValues` (`compress.c:120-231`) writes at most one symbol per byte of the block, and
`EOB` (`compress.c:228`): a run of `n` equal bytes at the front of the move-to-front list is
written as the `runDigits n` digits of its bijective base-2 number, at most `n` of them, and any
other byte as one symbol. `size_syms_le` is that bound on `(generateMtf bwt inUse).syms.size`; the
number of selectors, one for each group of 50 symbols (`compress.c:404-405`), and the field that
holds it (`compress.c:520`) depend on it.
-/

namespace Bzip2.Proofs.Compress.MtfSize

open Bzip2.Spec.MtfRle2 Bzip2.Proofs.Rle.MtfEncode Bzip2.Oracle.Compress.Mtf

/-- A run of `n` zeros takes at most `n` digits. -/
theorem length_runDigits (n : Nat) : (runDigits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold runDigits
    split
    · simp
    · rename_i hn
      split
      · rename_i hodd
        have := ih ((n - 1) / 2) (by omega)
        simp only [List.length_cons]
        omega
      · rename_i heven
        have := ih ((n - 2) / 2) (by omega)
        simp only [List.length_cons]
        omega

/-- At most one symbol per pending zero and per index. -/
theorem length_rle2Aux (is : List Nat) : ∀ z, (rle2Aux z is).length ≤ z + is.length := by
  induction is with
  | nil => intro z; simpa [rle2Aux] using length_runDigits z
  | cons i is ih =>
    intro z
    cases i with
    | zero =>
      have := ih (z + 1)
      simp only [rle2Aux, List.length_cons]
      omega
    | succ i =>
      have := ih 0
      have h2 := length_runDigits z
      simp only [rle2Aux, List.length_append, List.length_cons]
      omega

theorem length_mtfIndices (order : List UInt8) (bs : List UInt8) :
    (mtfIndices order bs).length = bs.length := by
  induction bs generalizing order with
  | nil => rfl
  | cons b bs ih => simp [mtfIndices, ih]

/-- `generateMtf` writes at most one symbol per byte of the block, and `EOB`. -/
theorem size_syms_le (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) :
    (generateMtf bwt inUse).syms.size ≤ bwt.size + 1 := by
  have h := congrArg List.length (generateMtf_syms bwt inUse hin)
  simp only [List.length_map, Array.length_toList, List.length_append, List.length_cons,
    List.length_nil] at h
  have h1 := length_rle2Aux (mtfIndices (usedOf inUse) bwt.data.toList) 0
  rw [length_mtfIndices] at h1
  have h2 : bwt.data.toList.length = bwt.size := by simp
  omega

end Bzip2.Proofs.Compress.MtfSize

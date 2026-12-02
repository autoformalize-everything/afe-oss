import Bzip2.Oracle.Compress.Mtf
import Bzip2.Proofs.Rle.MtfEncode

/-!
# The symbols of `generateMtf`: where `EOB` is, and what they are below

`Bzip2.Oracle.Compress.Mtf.generateMtf` is `generateMTFValues` with `makeMaps_e`
(`compress.c:106-115`, `compress.c:120-231`). It writes the run digits RUNA and RUNB of a pending
zero run (`compress.c:174-188`, `compress.c:212-226`), the symbol `j + 1` for a move-to-front
position `j` (`compress.c:206`), and at the end `EOB` (`compress.c:228`), which is `nInUse + 1`
(`compress.c:155`), where `nInUse` is the number of used bytes (`makeMaps_e`,
`compress.c:109-114`, called at `compress.c:154`).

`generateMtf_facts` says what the later stages need beyond `MtfEncode.generateMtf_syms`: the
recorded `nInUse` is the number of used bytes, and the symbols are a list `P` followed by `EOB`
in which every symbol of `P` is below `EOB`. So `EOB` is the last symbol and nowhere else, and
every symbol is below `alphaSize = nInUse + 2` (`compress.c:266`), the size of the Huffman
alphabet.

Edge case: with no byte in use (`nInUse = 0`) the block, whose bytes are all in use, is empty,
and the symbols are `EOB = 1` alone; no run digit can occur, which is the `z = 0` case of
`lt_of_mem_rle2Aux`. A run digit is below `EOB` as soon as a byte is in use (`1 ≤ nInUse`).
-/

namespace Bzip2.Proofs.Compress.MtfFacts

open Bzip2.Oracle.Compress.Mtf Bzip2.Proofs.Rle.MtfEncode Bzip2.Spec.MtfRle2

/-- The `nInUse` that `generateMtf` records is that of `makeMaps` (`compress.c:154`). -/
theorem nInUse_eq (bwt : ByteArray) (inUse : Array Bool) :
    (generateMtf bwt inUse).nInUse = (makeMaps inUse).2 := by
  unfold generateMtf
  simp only [Id.run]
  rw [id_bind]
  split <;> rfl

/-- The digits of a run are RUNA = 0 and RUNB = 1 (`bzlib_private.h:118-119`; the digit is
chosen at `compress.c:177-183`). -/
theorem le_one_of_mem_runDigits (n : Nat) : ∀ x ∈ runDigits n, x ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rw [runDigits] at hx
    split at hx
    · simp at hx
    · rename_i hn
      split at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · decide
        · exact ih _ (by omega) x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · decide
        · exact ih _ (by omega) x hx

/-- The symbols that `rle2Aux` writes for the move-to-front positions `is`, all below `N`, with
`z` zeros pending, are below `N + 1`; run digits need `1 ≤ N` unless nothing is pending. -/
theorem lt_of_mem_rle2Aux (N : Nat) :
    ∀ (is : List Nat) (z : Nat), (z = 0 ∨ 1 ≤ N) → (∀ i ∈ is, i < N) →
      ∀ x ∈ rle2Aux z is, x < N + 1 := by
  intro is
  induction is with
  | nil =>
    intro z hz _ x hx
    rw [rle2Aux] at hx
    have hx1 := le_one_of_mem_runDigits z x hx
    rcases hz with rfl | hN
    · simp [runDigits] at hx
    · omega
  | cons i is ih =>
    intro z hz his x hx
    have hi : i < N := his i (List.mem_cons_self ..)
    have his' : ∀ j ∈ is, j < N := fun j hj => his j (List.mem_cons_of_mem _ hj)
    cases i with
    | zero =>
      rw [rle2Aux] at hx
      exact ih (z + 1) (Or.inr (by omega)) his' x hx
    | succ i =>
      rw [rle2Aux] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have := le_one_of_mem_runDigits z x hx
        omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih 0 (Or.inl rfl) his' x hx

/-- The move-to-front positions of bytes that are all in the list are below its length. -/
theorem lt_length_of_mem_mtfIndices :
    ∀ (bs order : List UInt8), (∀ b ∈ bs, b ∈ order) → ∀ x ∈ mtfIndices order bs,
      x < order.length := by
  intro bs
  induction bs with
  | nil =>
    intro order _ x hx
    simp [mtfIndices] at hx
  | cons b bs ih =>
    intro order hsub x hx
    have hb : b ∈ order := hsub b (List.mem_cons_self ..)
    have hsub' : ∀ c ∈ bs, c ∈ b :: order.erase b := by
      intro c hc
      by_cases hcb : c = b
      · simp [hcb]
      · exact List.mem_cons_of_mem _
          ((List.mem_erase_of_ne hcb).2 (hsub c (List.mem_cons_of_mem _ hc)))
    simp only [mtfIndices, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact List.idxOf_lt_length_of_mem hb
    · have := ih _ hsub' x hx
      rwa [List.length_cons, List.length_erase_of_mem hb, Nat.sub_add_cancel
        (List.length_pos_of_mem hb)] at this

/-- `generateMtf` records `nInUse` used bytes, and its symbols are some symbols below `EOB`
followed by `EOB = nInUse + 1`, when every byte of the block is marked in `inUse`. -/
theorem generateMtf_facts (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.data.toList, inUse[b.toNat]! = true) :
    (generateMtf bwt inUse).nInUse = (usedOf inUse).length ∧
      ∃ P : List Nat, (generateMtf bwt inUse).syms.toList.map UInt16.toNat =
          P ++ [(usedOf inUse).length + 1] ∧ ∀ x ∈ P, x < (usedOf inUse).length + 1 := by
  refine ⟨by rw [nInUse_eq, (makeMaps_eq inUse).1], ?_⟩
  refine ⟨rle2Aux 0 (mtfIndices (usedOf inUse) bwt.data.toList),
    generateMtf_syms bwt inUse hin, ?_⟩
  exact lt_of_mem_rle2Aux _ _ 0 (Or.inl rfl)
    (lt_length_of_mem_mtfIndices _ _ fun b hb => mem_usedOf (hin b hb))

end Bzip2.Proofs.Compress.MtfFacts

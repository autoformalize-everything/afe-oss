import Bzip2.Proofs.Compress.Symbols
import Bzip2.Proofs.Compress.Writer
import Bzip2.Proofs.Huffman
import Bzip2.Proofs.Huffman.Choose
import Bzip2.Proofs.Huffman.Tables

/-!
# The coded symbols: the oracle's writing

`Stream.writeSymbols` writes each symbol of a block with the code of the table that the selector
of its group of 50 symbols names: `len` bits of `code`, through `bsW` (`compress.c:73-78`).
That is the loop at `compress.c:548-593`: the end of a group at `compress.c:550-551`, the symbols
of a full group of 50 with six tables at `compress.c:554-579` (the macro `BZ_ITAH`,
`compress.c:562-566`) and the symbols of any other group at `compress.c:583-587`. The oracle
writes every symbol as the general loop does; the fast track writes the same bits.

`writes_writeSymbols` says that, for the tables `choose` picks, the bits the oracle appends are
`Symbols.symBits`: the specification's `codeword` of each symbol in the table of its group. The
bits of a symbol are the low `len` bits of its `code`, most significant first, which is its
`codeword` (`Bzip2.Proofs.Huffman.Tables.choose_written`). `bsW` does not mask the code
(`compress.c:76`), the oracle's `writeBits` does, and both write the same bits because the code
is below `2 ^ len` (`Tables.choose_code_lt`); a length is at most 17 (`compress.c:449-451`,
`compress.c:488-489`; `Bzip2.Proofs.Huffman.choose_lengths`), within the 32 bits of one write.

Edge cases. The statement does not ask that `choose` gave one selector per group of 50 symbols
(`Selectors.choose_selector` proves it): if `selector` were too short, the writer and `symBits`
would both read the selector `0` for a group past its end (`selector[_]!` is `default`), a table
that exists, as `choose` always has two to six (`compress.c:273-277`).
-/

namespace Bzip2.Proofs.Compress.WriteSymbols

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.Symbols

/-- `writeSymbols` as a fold over the symbols' indices (`compress.c:548-593`; each symbol is the
`bsW` of `compress.c:584-586`). -/
private theorem writeSymbols_eq (w : BitWriter) (mtfv : Array UInt16) (T : Tables) :
    Compress.Stream.writeSymbols w mtfv T =
      (List.range mtfv.size).foldl (fun w i =>
        w.writeBits (T.len[T.selector[i / 50]!]![mtfv[i]!.toNat]!)
          (T.code[T.selector[i / 50]!]![mtfv[i]!.toNat]!).toUInt32) w := by
  unfold Compress.Stream.writeSymbols
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind,
    ← List.range_eq_range']
  rfl

/-- `choose` has at least one table (`compress.c:273-277`: two to six). -/
private theorem nGroups_pos (mtfv : Array UInt16) (alphaSize : Nat) :
    0 < (choose mtfv alphaSize).nGroups := by
  rw [Bzip2.Proofs.Huffman.Choose.choose_eq_copy, Bzip2.Proofs.Huffman.Choose.chooseCopy_eq]
  show 0 < numTables mtfv.size
  unfold numTables
  split_ifs <;> omega

/-- Indexing the list of a mapped array inside its bounds. -/
private theorem getElem!_map_toList {α β : Type} [Inhabited α] [Inhabited β] (a : Array α)
    (f : α → β) (t : Nat) (ht : t < a.size) : (a.toList.map f)[t]! = f a[t]! := by
  rw [getElem!_pos (a.toList.map f) t (by simpa using ht), getElem!_pos a t ht]
  simp

/-- The oracle's `writeSymbols` appends the codeword of each symbol in the table of its group
(`compress.c:548-593`). -/
theorem writes_writeSymbols (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (hsym : ∀ s ∈ mtfv.toList, s.toNat < alphaSize)
    (hsel : ∀ s ∈ (choose mtfv alphaSize).selector.toList, s < (choose mtfv alphaSize).nGroups) :
    Writes (fun w => Compress.Stream.writeSymbols w mtfv (choose mtfv alphaSize))
      (symBits ((choose mtfv alphaSize).len.toList.map Array.toList)
        (choose mtfv alphaSize).selector.toList (mtfv.toList.map UInt16.toNat)) := by
  obtain ⟨hlensz, hone⟩ := Bzip2.Proofs.Huffman.choose_lengths mtfv alphaSize h2 h258
  have hpos := nGroups_pos mtfv alphaSize
  set T := choose mtfv alphaSize with hT
  have hbits : ∀ i ∈ List.range mtfv.size,
      Writes (fun w => w.writeBits (T.len[T.selector[i / 50]!]![mtfv[i]!.toNat]!)
          (T.code[T.selector[i / 50]!]![mtfv[i]!.toNat]!).toUInt32)
        (Bzip2.Spec.Huffman.codeword
          ((T.len.toList.map Array.toList)[T.selector.toList[i / 50]!]!)
          ((mtfv.toList.map UInt16.toNat)[i]!)) := by
    intro i hi
    have hi' : i < mtfv.size := List.mem_range.1 hi
    have ht : T.selector[i / 50]! < T.nGroups := by
      by_cases h : i / 50 < T.selector.size
      · rw [getElem!_pos T.selector (i / 50) h]
        exact hsel _ (Array.mem_toList_iff.2 (Array.getElem_mem h))
      · rw [getElem!_neg T.selector (i / 50) h]
        exact hpos
    have hs : mtfv[i]!.toNat < alphaSize := by
      rw [getElem!_pos mtfv i hi']
      exact hsym _ (Array.mem_toList_iff.2 (Array.getElem_mem hi'))
    generalize hts : T.selector[i / 50]! = t at ht
    generalize hss : mtfv[i]!.toNat = s at hs
    have hw := Bzip2.Proofs.Huffman.Tables.choose_written mtfv alphaSize h2 h258 t ht s hs
    have hlt := Bzip2.Proofs.Huffman.Tables.choose_code_lt mtfv alphaSize h2 h258 t ht s hs
    obtain ⟨hsize, hrange, -⟩ := hone t ht
    have hs' : s < T.len[t]!.size := by rw [hsize]; exact hs
    have hle : T.len[t]![s]! ≤ 17 := by
      rw [getElem!_pos T.len[t]! s hs']
      exact (hrange _ (Array.getElem_mem hs')).2
    have hcode : (T.code[t]![s]!).toUInt32.toNat = T.code[t]![s]! := by
      rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt']
      calc T.code[t]![s]! < 2 ^ T.len[t]![s]! := hlt
        _ ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) hle
        _ < UInt32.size := by decide
    have hwb := writes_writeBits (T.len[t]![s]!) (by omega) (T.code[t]![s]!).toUInt32
    rw [hcode, hw] at hwb
    have hsel' : T.selector.toList[i / 50]! = t := by rw [Array.getElem!_toList, hts]
    have hlens : (T.len.toList.map Array.toList)[t]! = T.len[t]!.toList :=
      getElem!_map_toList T.len Array.toList t (by rw [hlensz]; exact ht)
    have hsyms : (mtfv.toList.map UInt16.toNat)[i]! = s := by
      rw [getElem!_map_toList mtfv UInt16.toNat i hi', hss]
    rw [hsel', hlens, hsyms]
    exact hwb
  have hfold := writes_foldl (List.range mtfv.size)
    (fun i w => w.writeBits (T.len[T.selector[i / 50]!]![mtfv[i]!.toNat]!)
      (T.code[T.selector[i / 50]!]![mtfv[i]!.toNat]!).toUInt32)
    (fun i => Bzip2.Spec.Huffman.codeword
      ((T.len.toList.map Array.toList)[T.selector.toList[i / 50]!]!)
      ((mtfv.toList.map UInt16.toNat)[i]!)) hbits
  rw [funext (writeSymbols_eq · mtfv T)]
  unfold symBits
  rw [List.length_map, Array.length_toList]
  exact hfold

end Bzip2.Proofs.Compress.WriteSymbols

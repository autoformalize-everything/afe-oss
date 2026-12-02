import Bzip2.Proofs.Compress.Writer
import Bzip2.Proofs.Compress.Parse
import Bzip2.Proofs.Huffman.Canonical

/-!
# The coded symbols: what the specification reads

The compressor writes the symbols of a block one after the other, each with the code of the
table that the selector of its group of 50 symbols names (`compress.c:548-593`; the write of
one symbol, `bsW (len, code)`, is at `compress.c:583-587`, and at `compress.c:562-566` for the
symbols of a full group in the fast track). `symBits` is those bits, with the
codeword of each symbol taken from the specification's canonical code (`Spec.Huffman.codeword`).
The specification's `Spec.Format.readSymbols` reads them back as `BZ2_decompress` does: one symbol
at a time with `GET_MTF_VAL` (`decompress.c:74-102`), which takes the selector of a new group of
50 before the first bit of its first symbol (`decompress.c:76-86`), and after each symbol it
runs `MtfRle2.decode` on the symbols read so far, as the loop over the symbols does
(`decompress.c:379-490`), until `EOB` (`decompress.c:383`, `EOB = nInUse + 1`,
`decompress.c:357`) completes the block.

`reads_readSymbols` says that on the bits of the symbols `P ++ [EOB]` of a block, followed by any
bits `rest`, `readSymbols` returns the block that `MtfRle2.decode` gives for them and leaves
`rest`. Edge cases it settles:

* The reader needs a selector for every symbol it reads, and a table for the selector
  (`hsel`). A missing selector is a data error (`decompress.c:77-79`); `BZ2_decompress` cannot
  have a selector without a table: it rejects a unary code of `nGroups` or more ones
  (`decompress.c:297`) and builds a table for each of the `nGroups` (`decompress.c:338-353`).
* No symbol of `P` is `EOB`, so the reader stops exactly at the last symbol: the symbols read so
  far are a prefix of `P` after each of the others, and `MtfRle2.decode` of a prefix of `P` needs
  more input (`decodeAux_prefix`, `decode_prefix`).
* The fuel of `readSymbols` is the number of bits left. The codeword of every symbol has at
  least one bit, since the lengths are legal (at least 1), so the fuel lasts until the last
  symbol (`length_symBitsFrom_ge`).
* The tables are asked to be complete codes with legal lengths, as the ones `choose` makes are
  (`Canonical.decodeAssigned`). The decoder reads back what `codeword` writes for any legal
  table that is not over-subscribed, complete or not; in an over-subscribed table the assigned
  values do not fit their lengths and the decoder never stops at some of them (see the module
  doc of `Bzip2.Proofs.Huffman.Canonical`).

Choices. `symBitsFrom` is `symBits` from a symbol on, the form the induction over the symbols
needs. The `!` reads of `symBits` (`selectors[i / 50]!`, `tables[...]!`, `syms[i]!`) agree with
the reader's lookups on every index the block has (`index_facts`).
-/

namespace Bzip2.Proofs.Compress.Symbols

open Bzip2.Spec Bzip2.Spec.Format Bzip2.Proofs.Compress.Parse

/-- The bits of the symbols `syms`: the codeword of each in the table that the selector of its
group of 50 names. -/
def symBits (tables : List (List Nat)) (selectors : List Nat) (syms : List Nat) : List Bool :=
  (List.range syms.length).flatMap fun i =>
    Huffman.codeword tables[selectors[i / 50]!]! syms[i]!

/-- The bits of the `m` symbols of `syms` from index `k` on, written as `symBits` writes them. -/
def symBitsFrom (tables : List (List Nat)) (selectors : List Nat) (syms : List Nat) (k m : Nat) :
    List Bool :=
  (List.range' k m).flatMap fun i => Huffman.codeword tables[selectors[i / 50]!]! syms[i]!

/-- `symBits` is `symBitsFrom` the first symbol on. -/
theorem symBits_eq (tables : List (List Nat)) (selectors : List Nat) (syms : List Nat) :
    symBits tables selectors syms = symBitsFrom tables selectors syms 0 syms.length := by
  simp [symBits, symBitsFrom, List.range_eq_range']

/-- No symbols, no bits. -/
theorem symBitsFrom_zero (tables : List (List Nat)) (selectors : List Nat) (syms : List Nat)
    (k : Nat) : symBitsFrom tables selectors syms k 0 = [] := by
  simp [symBitsFrom]

/-- The bits from symbol `k` on are its codeword and the bits from symbol `k + 1` on. -/
theorem symBitsFrom_succ (tables : List (List Nat)) (selectors : List Nat) (syms : List Nat)
    (k m : Nat) : symBitsFrom tables selectors syms k (m + 1) =
      Huffman.codeword tables[selectors[k / 50]!]! syms[k]! ++
        symBitsFrom tables selectors syms (k + 1) m := by
  simp [symBitsFrom, List.range'_succ]

/-- The codeword of symbol `i` has as many bits as the symbol's length. -/
theorem length_codeword (lens : List Nat) (i : Nat) :
    (Huffman.codeword lens i).length = lens.getD i 0 := by
  simp [Huffman.codeword]

/-- The reader of one symbol reads the codeword of symbol `i` in a legal complete table and
leaves the bits after it (`decompress.c:88-101`). -/
theorem reads_readSymbol (lens : Huffman.Lens) (hlegal : Huffman.Legal lens)
    (hlen : lens.length ≤ 258) (hc : Huffman.Complete lens) (i : Nat) (hi : i < lens.length)
    (rest : List Bool) :
    Reads (readSymbol lens) (Huffman.codeword lens i ++ rest) i rest := by
  have hd := Bzip2.Proofs.Huffman.Canonical.decodeAssigned lens hlegal hlen hc i hi rest
  unfold readSymbol
  apply Reads.get
  rw [hd]
  rfl

/-! ### The symbols read so far need more input, until `EOB` -/

/-- If the symbols `P ++ [eob]` decode to a block and `eob` is not in `P`, then the loop of
`MtfRle2.decodeAux`, from any state, runs out of symbols on every prefix `Q` of `P`: each symbol
of `P` passes the checks that it passes in the whole list, and none ends the block
(`decompress.c:383`). -/
theorem decodeAux_prefix (limit eob : Nat) :
    ∀ (P : List Nat) (order : List UInt8) (acc : List UInt8) (es N : Nat) (block : List UInt8),
      (∀ x ∈ P, x ≠ eob) →
      MtfRle2.decodeAux limit eob order acc es N (P ++ [eob]) = .ok block →
      ∀ Q, Q <+: P → MtfRle2.decodeAux limit eob order acc es N Q = .error .needMoreInput := by
  intro P
  induction P with
  | nil =>
    intro order acc es N block _ _ Q hQ
    rw [List.prefix_nil.1 hQ]
    rfl
  | cons s P ih =>
    intro order acc es N block hne h Q hQ
    cases Q with
    | nil => rfl
    | cons q Q' =>
      obtain ⟨rfl, hQ'⟩ := List.cons_prefix_cons.1 hQ
      have hne' : ∀ x ∈ P, x ≠ eob := fun x hx => hne x (List.mem_cons_of_mem _ hx)
      have hs : q ≠ eob := hne q (List.mem_cons_self ..)
      rw [List.cons_append, MtfRle2.decodeAux.eq_2] at h
      rw [MtfRle2.decodeAux.eq_2]
      by_cases hrun : q = MtfRle2.RUNA ∨ q = MtfRle2.RUNB
      · rw [ite_eq_left hrun] at h ⊢
        by_cases hN : N ≥ MtfRle2.runLimit
        · rw [ite_eq_left hN] at h
          cases h
        · rw [ite_eq_right hN] at h ⊢
          exact ih _ _ _ _ _ hne' h Q' hQ'
      · rw [ite_eq_right hrun] at h ⊢
        cases hf : MtfRle2.flushRun limit order acc es with
        | error e =>
          rw [hf] at h
          cases h
        | ok acc' =>
          rw [hf] at h
          simp only [bind, Except.bind] at h ⊢
          rw [ite_eq_right hs] at h ⊢
          by_cases hl : limit ≤ acc'.length
          · rw [ite_eq_left hl] at h
            cases h
          · rw [ite_eq_right hl] at h ⊢
            by_cases ho : q - 1 < order.length
            · rw [dite_eq_left ho] at h ⊢
              exact ih _ _ _ _ _ hne' h Q' hQ'
            · rw [dite_eq_right ho] at h
              cases h

/-- The symbols of a block, `P ++ [EOB]`, decode to the block, and `EOB = used.length + 1` is not
in `P`: `MtfRle2.decode` of every prefix of `P` is `.needMoreInput`. -/
theorem decode_prefix (level : Nat) (used : List UInt8) (P : List Nat) (block : List UInt8)
    (hP : ∀ x ∈ P, x < used.length + 1)
    (hdec : MtfRle2.decode level used (P ++ [used.length + 1]) = .ok block)
    (Q : List Nat) (hQ : Q <+: P) :
    MtfRle2.decode level used Q = .error .needMoreInput := by
  have hne : used ≠ [] := by
    intro h
    rw [h] at hdec
    simp [MtfRle2.decode] at hdec
  unfold MtfRle2.decode at hdec ⊢
  rw [ite_eq_right hne] at hdec ⊢
  exact decodeAux_prefix _ _ P _ _ _ _ _ (fun x hx => Nat.ne_of_lt (hP x hx)) hdec Q hQ

/-! ### One symbol of the block -/

/-- The symbols of a block, `P ++ [EOB]`, are all below the alphabet size `used.length + 2`. -/
theorem lt_alpha (used : List UInt8) (P : List Nat) (hP : ∀ x ∈ P, x < used.length + 1) :
    ∀ x ∈ P ++ [used.length + 1], x < used.length + 2 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · have := hP x hx
    omega
  · rw [List.mem_singleton.1 hx]
    omega

/-- For every symbol index `k` of the block, the reader's lookups (`selectors[k / 50]?`, then
`tables[s]?`) find the table that `symBits` takes its codeword from, and that table is legal,
complete and has a code for the symbol. -/
theorem index_facts (used : List UInt8) (selectors : List Nat) (tables : List Huffman.Lens)
    (S : List Nat) (hused : used.length ≤ 256) (hS : ∀ x ∈ S, x < used.length + 2)
    (htab : ∀ t ∈ tables, Huffman.Legal t ∧ t.length = used.length + 2 ∧ Huffman.Complete t)
    (hsel : ∀ i < S.length, ∃ s, selectors[i / 50]? = some s ∧ s < tables.length)
    (k : Nat) (hk : k < S.length) :
    ∃ s lens, selectors[k / 50]? = some s ∧ tables[s]? = some lens ∧
      tables[selectors[k / 50]!]! = lens ∧ Huffman.Legal lens ∧ lens.length ≤ 258 ∧
      Huffman.Complete lens ∧ S[k]! < lens.length := by
  obtain ⟨s, hs1, hs2⟩ := hsel k hk
  have hs3 : selectors[k / 50]! = s := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hs1
    rw [getElem!_pos selectors (k / 50) hlt, heq]
  refine ⟨s, tables[s], hs1, List.getElem?_eq_getElem hs2, ?_, ?_⟩
  · rw [hs3, getElem!_pos tables s hs2]
  · obtain ⟨hl, hlen2, hc⟩ := htab _ (List.getElem_mem hs2)
    refine ⟨hl, by omega, hc, ?_⟩
    rw [getElem!_pos S k hk, hlen2]
    exact hS _ (List.getElem_mem hk)

/-- The symbols read so far, followed by the symbol at index `k`, are the first `k + 1`. -/
theorem take_append_get (S : List Nat) (k : Nat) (hk : k < S.length) :
    S.take k ++ [S[k]!] = S.take (k + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, getElem!_pos S k hk]
  rfl

/-- The `m` symbols from index `k` on have at least `m` bits: every codeword has a bit. -/
theorem length_symBitsFrom_ge (used : List UInt8) (selectors : List Nat)
    (tables : List Huffman.Lens) (S : List Nat) (hused : used.length ≤ 256)
    (hS : ∀ x ∈ S, x < used.length + 2)
    (htab : ∀ t ∈ tables, Huffman.Legal t ∧ t.length = used.length + 2 ∧ Huffman.Complete t)
    (hsel : ∀ i < S.length, ∃ s, selectors[i / 50]? = some s ∧ s < tables.length) :
    ∀ m k, k + m ≤ S.length → m ≤ (symBitsFrom tables selectors S k m).length := by
  intro m
  induction m with
  | zero =>
    intro k _
    simp
  | succ m ih =>
    intro k hk
    obtain ⟨s, lens, hs1, hs2, hs3, hlegal, hlen, hcomp, hlt⟩ :=
      index_facts used selectors tables S hused hS htab hsel k (by omega)
    rw [symBitsFrom_succ, List.length_append, hs3, length_codeword]
    have h1 : 1 ≤ lens.getD S[k]! 0 := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hlegal _ (List.getElem_mem hlt)).1
    have := ih (k + 1) (by omega)
    omega

/-! ### The loop over the symbols -/

/-- The loop of `readSymbols`, from symbol `k` with `m + 1` symbols of the block left and at
least `m` fuel, reads the bits of those symbols, gets the block at the last of them, and leaves
what follows. The symbols read so far are the first `k` of the block. -/
theorem reads_readSymbols_from (level : Nat) (used : List UInt8) (selectors : List Nat)
    (tables : List Huffman.Lens) (P : List Nat) (block : List UInt8)
    (hused : used.length ≤ 256) (hP : ∀ x ∈ P, x < used.length + 1)
    (hdec : MtfRle2.decode level used (P ++ [used.length + 1]) = .ok block)
    (htab : ∀ t ∈ tables, Huffman.Legal t ∧ t.length = used.length + 2 ∧ Huffman.Complete t)
    (hsel : ∀ i < P.length + 1, ∃ s, selectors[i / 50]? = some s ∧ s < tables.length)
    (rest : List Bool) :
    ∀ m k fuel, k + m + 1 = P.length + 1 → m ≤ fuel →
      Reads (readSymbols level used selectors tables fuel k ((P ++ [used.length + 1]).take k))
        (symBitsFrom tables selectors (P ++ [used.length + 1]) k (m + 1) ++ rest) block rest := by
  have hS := lt_alpha used P hP
  have hlenS : (P ++ [used.length + 1]).length = P.length + 1 := by simp
  intro m
  induction m with
  | zero =>
    intro k fuel hk _
    obtain ⟨s, lens, hs1, hs2, hs3, hlegal, hlen, hcomp, hlt⟩ :=
      index_facts used selectors tables _ hused hS htab
        (fun i hi => hsel i (by rw [hlenS] at hi; exact hi)) k (by rw [hlenS]; omega)
    rw [symBitsFrom_succ, symBitsFrom_zero, hs3, List.append_nil, readSymbols.eq_1]
    simp only [hs1, hs2]
    refine Reads.bind (reads_readSymbol lens hlegal hlen hcomp _ hlt rest) ?_
    rw [take_append_get _ k (by rw [hlenS]; omega)]
    have hfull : (P ++ [used.length + 1]).take (k + 1) = P ++ [used.length + 1] := by
      apply List.take_of_length_le
      rw [hlenS]
      omega
    rw [hfull, hdec]
    exact Reads.pure block rest
  | succ m ih =>
    intro k fuel hk hfuel
    obtain ⟨s, lens, hs1, hs2, hs3, hlegal, hlen, hcomp, hlt⟩ :=
      index_facts used selectors tables _ hused hS htab
        (fun i hi => hsel i (by rw [hlenS] at hi; exact hi)) k (by rw [hlenS]; omega)
    rw [symBitsFrom_succ, hs3, List.append_assoc, readSymbols.eq_1]
    simp only [hs1, hs2]
    refine Reads.bind (reads_readSymbol lens hlegal hlen hcomp _ hlt _) ?_
    rw [take_append_get _ k (by rw [hlenS]; omega)]
    have hpre : (P ++ [used.length + 1]).take (k + 1) <+: P := by
      rw [List.take_append_of_le_length (by omega)]
      exact List.take_prefix _ _
    rw [decode_prefix level used P block hP hdec _ hpre]
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    exact ih (k + 1) f' (by omega) (by omega)

/-- Reading the symbols of a block, `P` followed by `EOB`, from the codewords in the tables
that the selectors name: the symbol reader gives the block that `MtfRle2.decode` gives for them,
and leaves the bits after the codewords. The tables are complete codes with legal lengths. -/
theorem reads_readSymbols (level : Nat) (used : List UInt8) (selectors : List Nat)
    (tables : List Huffman.Lens) (P : List Nat) (block : List UInt8)
    (hused : used.length ≤ 256) (hP : ∀ x ∈ P, x < used.length + 1)
    (hdec : MtfRle2.decode level used (P ++ [used.length + 1]) = .ok block)
    (htab : ∀ t ∈ tables, Huffman.Legal t ∧ t.length = used.length + 2 ∧ Huffman.Complete t)
    (hsel : ∀ i < P.length + 1, ∃ s, selectors[i / 50]? = some s ∧ s < tables.length)
    (rest : List Bool) :
    Reads (readSymbols level used selectors tables
        (symBits tables selectors (P ++ [used.length + 1]) ++ rest).length 0 [])
      (symBits tables selectors (P ++ [used.length + 1]) ++ rest) block rest := by
  have hlenS : (P ++ [used.length + 1]).length = P.length + 1 := by simp
  have hsel' : ∀ i < (P ++ [used.length + 1]).length,
      ∃ s, selectors[i / 50]? = some s ∧ s < tables.length :=
    fun i hi => hsel i (by rw [hlenS] at hi; exact hi)
  have hge := length_symBitsFrom_ge used selectors tables _ hused (lt_alpha used P hP) htab hsel'
    (P.length + 1) 0 (by omega)
  rw [symBits_eq, hlenS]
  exact reads_readSymbols_from level used selectors tables P block hused hP hdec htab hsel rest
    P.length 0 _ (by omega) (by rw [List.length_append]; omega)

end Bzip2.Proofs.Compress.Symbols

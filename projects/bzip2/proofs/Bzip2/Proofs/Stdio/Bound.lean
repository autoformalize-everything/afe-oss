import Bzip2.Proofs.StreamInvariance.Closing

/-!
# Stdio proofs: how much one closing of a block can put out

The loops of `BZ2_bzWrite` and `BZ2_bzWriteClose64` (`bzlib.c:987-1004`, `bzlib.c:1049-1065`)
write the compressor's output a buffer at a time. The oracle gives them `outputFuel` passes, so
that a proof that they do not run out needs a bound on the output. This module gives one, for
one closing (`BZ2_compressBlock`, `compress.c:602-667`): a good block has fewer than `2 ^ 24`
bits (`length_blockBitsW`), so a closing puts out at most `zmax` bytes and keeps at most 32 bits
for later (`closeBlock_bound`). The bound is coarse on purpose; the fuel is far larger.
-/

namespace Bzip2.Proofs.Stdio.Bound

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.StreamBits Bzip2.Proofs.Compress.Map Bzip2.Proofs.Compress.Selectors
  Bzip2.Proofs.Compress.Lengths Bzip2.Proofs.Compress.Symbols Bzip2.Proofs.Huffman.Tables
  Bzip2.Proofs.StreamInvariance.BlockBits Bzip2.Proofs.StreamInvariance.Closing
  Bzip2.Oracle.Stream.Compress.Block

/-- The most bytes one closing of a block puts out, in this coarse bound. -/
def zmax : Nat := 2 ^ 22

/-- A sum of lengths of at most `c` each is at most `c` per element. -/
theorem length_flatMap_le {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length ≤ c) → (l.flatMap f).length ≤ c * l.length := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- The symbol map takes at most 272 bits (`compress.c:494-515`). -/
theorem length_mapBits (inUse : Array Bool) : (mapBits inUse).length ≤ 272 := by
  have h := length_flatMap_le (fun i => if groupUsed inUse i then
    (List.range 16).map fun j => inUse[i * 16 + j]! else []) 16 (List.range 16) fun i _ => by
      split <;> simp
  simp only [List.length_range] at h
  simp only [mapBits, List.length_append, List.length_map, List.length_range]
  omega

/-- A number written in `n` bits takes `n` bits. -/
theorem length_written' (n v : Nat) : (written n v).length = n := by
  simp [written]

/-- The bits of a table of at most 258 code lengths from 1 to 17 (`compress.c:531-539`). -/
theorem length_tableBits (lens : List Nat) (hlen : lens.length ≤ 258)
    (h : ∀ l ∈ lens, l ≤ 17) : (tableBits lens).length ≤ 9035 := by
  have hb : ∀ (ls : List Nat) (c : Nat), c ≤ 17 → (∀ l ∈ ls, l ≤ 17) →
      (lensBits c ls).length ≤ 35 * ls.length := by
    intro ls
    induction ls with
    | nil => simp [lensBits]
    | cons x ls ih =>
      intro c hc hx
      have h1 := hx x List.mem_cons_self
      have h2 := ih x h1 fun y hy => hx y (List.mem_cons_of_mem _ hy)
      simp only [lensBits, List.length_append, length_deltaBits, List.length_cons,
        List.length_nil]
      split <;> omega
  have hhead : lens.headD 0 ≤ 17 := by
    cases lens with
    | nil => simp
    | cons x ls => exact h x List.mem_cons_self
  have := hb lens _ hhead h
  simp only [tableBits, List.length_append, length_written']
  omega

/-- A codeword is as long as its symbol's code length. -/
theorem length_codeword (lens : List Nat) (i : Nat) (h : ∀ l ∈ lens, l ≤ 17) :
    (Spec.Huffman.codeword lens i).length ≤ 17 := by
  simp only [Spec.Huffman.codeword, List.length_map, List.length_reverse, List.length_range,
    List.getD_eq_getElem?_getD]
  cases hi : lens[i]? with
  | none => simp
  | some l => exact h l (List.mem_of_getElem? hi)

/-- The bits of a good block are fewer than `2 ^ 24`. -/
theorem length_blockBitsW {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b) :
    (blockBitsW wf b).length ≤ 2 ^ 24 := by
  have hg := good_of_goodW hb
  have hmagic : Bzip2.Proofs.Compress.Block.blockMagic.length = 48 := by decide
  have hmap := length_mapBits b.inUse
  have hgroups := Bzip2.Proofs.Compress.Block.nGroups_bounds b
  have hsel := Bzip2.Proofs.Compress.Block.selector_size_bounds hg
  have hselLt := (Bzip2.Proofs.Compress.Block.selector_facts hg).2
  have hsyms := Bzip2.Proofs.Compress.Block.syms_size_le hg
  have hsize : b.data.size ≤ 900000 := by
    have := hb.size
    have := hb.levelOk.2
    omega
  have halpha := Bzip2.Proofs.Compress.Block.alphaSize_bounds hg
  have htables : ∀ t ∈ (Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map Array.toList,
      t.length ≤ 258 ∧ ∀ l ∈ t, l ≤ 17 := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    obtain ⟨i, hi, rfl⟩ := Bzip2.Proofs.Compress.Block.mem_len a ha
    rw [Bzip2.Proofs.Compress.Block.len_size hg] at hi
    obtain ⟨h1, h2, -⟩ := Bzip2.Proofs.Compress.Block.tables_facts hg i hi
    refine ⟨?_, fun l hl => (h2 l (Array.mem_toList_iff.1 hl)).2⟩
    rw [Array.length_toList, h1]
    omega
  have hsb : (selBits (Bzip2.Proofs.Compress.Block.tablesOf b).nGroups
      (Bzip2.Proofs.Compress.Block.tablesOf b).selector.toList).length ≤ 108030 := by
    have h := length_flatMap_le unary 6 (positions
      (List.range (Bzip2.Proofs.Compress.Block.tablesOf b).nGroups)
      (Bzip2.Proofs.Compress.Block.tablesOf b).selector.toList) fun p hp => by
        have := positions_lt _ (List.range (Bzip2.Proofs.Compress.Block.tablesOf b).nGroups)
          (fun x hx => List.mem_range.2 (hselLt x hx)) p hp
        rw [List.length_range] at this
        simp only [unary, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil]
        omega
    have hn : (positions (List.range (Bzip2.Proofs.Compress.Block.tablesOf b).nGroups)
        (Bzip2.Proofs.Compress.Block.tablesOf b).selector.toList).length =
        (Bzip2.Proofs.Compress.Block.tablesOf b).selector.size := by
      rw [length_positions, Array.length_toList]
    rw [hn] at h
    simp only [selBits, List.length_append, length_written']
    omega
  have htb : (tablesBits ((Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map
      Array.toList)).length ≤ 54210 := by
    have h := length_flatMap_le tableBits 9035
      ((Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map Array.toList) fun t ht =>
        length_tableBits t (htables t ht).1 (htables t ht).2
    have hn : ((Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map Array.toList).length =
        (Bzip2.Proofs.Compress.Block.tablesOf b).nGroups := by
      rw [List.length_map, Array.length_toList, Bzip2.Proofs.Compress.Block.len_size hg]
    rw [hn] at h
    unfold tablesBits
    rw [← List.flatMap_def]
    omega
  have hsym : (symBits ((Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map Array.toList)
      (Bzip2.Proofs.Compress.Block.tablesOf b).selector.toList
      ((Bzip2.Proofs.Compress.Block.mtfOf b).syms.toList.map UInt16.toNat)).length ≤
        15300017 := by
    have h := length_flatMap_le (fun i => Spec.Huffman.codeword
      (((Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map Array.toList)[
        (Bzip2.Proofs.Compress.Block.tablesOf b).selector.toList[i / 50]!]!)
      (((Bzip2.Proofs.Compress.Block.mtfOf b).syms.toList.map UInt16.toNat)[i]!)) 17
      (List.range ((Bzip2.Proofs.Compress.Block.mtfOf b).syms.toList.map UInt16.toNat).length)
      fun i _ => by
        refine length_codeword _ _ fun l hl => ?_
        generalize (Bzip2.Proofs.Compress.Block.tablesOf b).selector.toList[i / 50]! = k at hl
        rw [List.getElem!_eq_getElem?_getD] at hl
        cases hk : ((Bzip2.Proofs.Compress.Block.tablesOf b).len.toList.map Array.toList)[k]? with
        | none =>
          rw [hk] at hl
          exact absurd hl List.not_mem_nil
        | some t =>
          rw [hk] at hl
          exact (htables t (List.mem_of_getElem? hk)).2 l hl
    have hn : ((Bzip2.Proofs.Compress.Block.mtfOf b).syms.toList.map UInt16.toNat).length =
        (Bzip2.Proofs.Compress.Block.mtfOf b).syms.size := by
      rw [List.length_map, Array.length_toList]
    unfold symBits
    rw [hn]
    rw [List.length_range, hn] at h
    omega
  unfold blockBitsW blockBodyW
  rw [tablesOfW_eq, mtfOfW_eq]
  simp only [List.length_append, length_written', hmagic, List.length_cons, List.length_nil]
  omega

/-- The bits one closing appends, header and trailer included. -/
theorem length_appended {wf level blockNo : Nat} {combined : UInt32} {rl : Blocks.State}
    {isLast : Bool} (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) :
    (appended wf level blockNo combined rl isLast).length ≤ 2 ^ 24 + 112 := by
  have hh : (headerBits level).length = 32 := by
    simp [headerBits, bytesBits, written]
  have ht : trailerMagic.length = 48 := by decide
  have hb : (if 0 < rl.block.size then blockBitsW wf rl.toBlock else []).length ≤ 2 ^ 24 := by
    split
    · exact length_blockBitsW (hgood ‹_›)
    · simp
  unfold appended
  generalize (if 0 < rl.block.size then blockBitsW wf rl.toBlock else []) = body at hb ⊢
  simp only [List.length_append]
  split <;> split <;> simp only [List.length_append, List.length_nil, length_written', hh, ht] <;>
    omega

/-- The writer's bits are its whole bytes and its pending bits. -/
theorem length_view (w : BitWriter) : (view w).length = 8 * w.buf.size + w.nbits := by
  have h : ∀ l : List UInt8, (Spec.Format.bits l).length = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [Spec.Format.bits, List.flatMap_cons, List.length_append, List.length_cons]
      simp only [Spec.Format.bits] at ih
      rw [ih]
      have : (Spec.Format.byteBits x).length = 8 := by simp [Spec.Format.byteBits]
      omega
  simp [view, h, length_written']

/-- The last `bsW` of a block writes the code of the end of block, from 1 to 17 bits
(`compress.c:554-588`). -/
theorem lastBits_writeBlock {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b)
    (w : BitWriter) : 1 ≤ (writeBlock wf w b).2 ∧ (writeBlock wf w b).2 ≤ 17 := by
  have hg := good_of_goodW hb
  have h : (writeBlock wf w b).2 =
      (tablesOfW wf b).len[(tablesOfW wf b).selector[((mtfOfW wf b).syms.size - 1) /
        Huffman.groupSize]!]![(mtfOfW wf b).syms[(mtfOfW wf b).syms.size - 1]!.toNat]! := rfl
  rw [h, tablesOfW_eq, mtfOfW_eq]
  have hpos := Bzip2.Proofs.Compress.Block.syms_size_pos hg
  have hlt : (Bzip2.Proofs.Compress.Block.mtfOf b).syms.size - 1 <
      (Bzip2.Proofs.Compress.Block.mtfOf b).syms.size := by omega
  have hsel := Bzip2.Proofs.Compress.Block.selector_facts hg
  have hsl : ((Bzip2.Proofs.Compress.Block.mtfOf b).syms.size - 1) / Huffman.groupSize <
      (Bzip2.Proofs.Compress.Block.tablesOf b).selector.size := by
    rw [hsel.1]
    simp only [Huffman.groupSize]
    omega
  have hk : (Bzip2.Proofs.Compress.Block.tablesOf b).selector[
      ((Bzip2.Proofs.Compress.Block.mtfOf b).syms.size - 1) / Huffman.groupSize]! <
      (Bzip2.Proofs.Compress.Block.tablesOf b).nGroups := by
    rw [getElem!_pos (Bzip2.Proofs.Compress.Block.tablesOf b).selector _ hsl]
    exact hsel.2 _ (Array.mem_toList_iff.2 (Array.getElem_mem hsl))
  have hj : (Bzip2.Proofs.Compress.Block.mtfOf b).syms[
      (Bzip2.Proofs.Compress.Block.mtfOf b).syms.size - 1]!.toNat <
      (Bzip2.Proofs.Compress.Block.mtfOf b).nInUse + 2 := by
    rw [getElem!_pos (Bzip2.Proofs.Compress.Block.mtfOf b).syms _ hlt]
    exact Bzip2.Proofs.Compress.Block.sym_lt hg _
      (Array.mem_toList_iff.2 (Array.getElem_mem hlt))
  generalize (Bzip2.Proofs.Compress.Block.tablesOf b).selector[
    ((Bzip2.Proofs.Compress.Block.mtfOf b).syms.size - 1) / Huffman.groupSize]! = k at hk ⊢
  generalize (Bzip2.Proofs.Compress.Block.mtfOf b).syms[
    (Bzip2.Proofs.Compress.Block.mtfOf b).syms.size - 1]!.toNat = j at hj ⊢
  obtain ⟨h1, h2, -⟩ := Bzip2.Proofs.Compress.Block.tables_facts hg k hk
  generalize (Bzip2.Proofs.Compress.Block.tablesOf b).len[k]! = a at h1 h2 ⊢
  rw [← h1] at hj
  rw [getElem!_pos a j hj]
  exact h2 _ (Array.getElem_mem hj)

/-- The beginning of a closing leaves at most 17 bits in its last `bsW`, and if it has none it
has written nothing. -/
theorem lastBits_beforeTail {wf level blockNo : Nat} (bits : BitWriter) {rl : Blocks.State}
    (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) :
    (beforeTail level wf blockNo bits rl).2 ≤ 17 ∧
      ((beforeTail level wf blockNo bits rl).2 = 0 →
        (beforeTail level wf blockNo bits rl).1 = bits) := by
  unfold beforeTail
  split
  · rename_i hn
    have h := lastBits_writeBlock (hgood hn) (if blockNo = 1 then
      Stream.writeBytes bits #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8] else bits)
    exact ⟨h.2, fun h0 => absurd h0 (Nat.ne_of_gt h.1)⟩
  · split
    · exact ⟨show 8 ≤ 17 by omega, fun h0 => by cases h0⟩
    · exact ⟨Nat.zero_le _, fun _ => rfl⟩

/-- The bit buffer after a closing that is not the last holds at most 32 bits, if it did
before. -/
theorem keptBits_le {wf level blockNo : Nat} {combined : UInt32} {bits : BitWriter}
    (hbits : WF bits) (hv : (view bits).length ≤ 32) {rl : Blocks.State}
    (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) (hl : level ≤ 9) :
    (view (closeBlock level wf blockNo combined bits rl false).bits).length ≤ 32 := by
  have hw : WF (beforeTail level wf blockNo bits rl).1 :=
    (writes_beforeTail level wf blockNo hl rl hgood bits hbits).1
  have hlast := lastBits_beforeTail (blockNo := blockNo) bits hgood
  rw [closeBlock_eq]
  generalize (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined) = cc
  generalize beforeTail level wf blockNo bits rl = p at hw hlast ⊢
  obtain ⟨w, n⟩ := p
  simp only at hw hlast ⊢
  unfold closeTail
  by_cases h0 : n = 0
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [hlast.2 h0]
    exact hv
  · have h0' : (n == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    rw [length_view]
    have hnb := hw.1
    have h17 := hlast.1
    simp only [ByteArray.size_extract, BitWriter.bitLen]
    omega

/-- A closing puts out at most `zmax` bytes; one that is not the last keeps at most 32 bits. -/
theorem closeBlock_bound {wf level blockNo : Nat} (hl : 1 ≤ level ∧ level ≤ 9)
    {combined : UInt32} {bits : BitWriter} (hbits : WF bits) (hv : (view bits).length ≤ 32)
    {rl : Blocks.State} (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) (isLast : Bool) :
    (closeBlock level wf blockNo combined bits rl isLast).zbits.size ≤ zmax ∧
      (view (closeBlock level wf blockNo combined bits rl isLast).bits).length ≤ 32 := by
  have hc := closeBlock_spec level wf blockNo hl combined bits hbits rl isLast hgood
  have hsize : ∀ z : ByteArray, (Spec.Format.bits z.data.toList).length = 8 * z.size := by
    intro z
    have h := length_view { buf := z }
    simpa [view, written] using h
  cases isLast with
  | false =>
    have hk := keptBits_le (blockNo := blockNo) (combined := combined) hbits hv hgood hl.2
    refine ⟨?_, hk⟩
    obtain ⟨-, h, -⟩ := hc
    have h' := congrArg List.length (h rfl).2
    simp only [List.length_append, hsize] at h'
    have := length_appended (blockNo := blockNo)
      (combined := (closeBlock level wf blockNo combined bits rl false).combinedCRC)
      (isLast := false) hgood
    unfold zmax
    omega
  | true =>
    obtain ⟨-, -, h⟩ := hc
    obtain ⟨h0, pad, hpad, h'⟩ := h rfl
    have h'' := congrArg List.length h'
    simp only [List.length_append, List.length_replicate, hsize] at h''
    have := length_appended (blockNo := blockNo)
      (combined := (closeBlock level wf blockNo combined bits rl true).combinedCRC)
      (isLast := true) hgood
    refine ⟨by unfold zmax; omega, ?_⟩
    rw [h0]
    decide

end Bzip2.Proofs.Stdio.Bound

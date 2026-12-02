import Bzip2.Proofs.Decompress.Header
import Bzip2.Proofs.Rle.Symbols
import Bzip2.Proofs.Huffman.Decode

/-!
# Decompression proofs: the block's symbols

`sim_symbols` says that the oracle's `Symbols.decode` and the specification's `readSymbols` agree
on the Huffman-coded symbols of a block, from just after its header: both fail with the same class
of error, or both succeed with the same block (laid out as `Rle.Symbols.blockOf` lays out the
specification's bytes, at most `maxBlock level` long) and the oracle's reader at the same bit,
just after the end-of-block symbol. It follows the symbol loop of `BZ2_decompress`
(`decompress.c:355-492`):
* A symbol is read with the table of its group of 50, and each new group takes the next selector
  (`GET_MTF_VAL`, `decompress.c:74-102`; `CursorAt` says where the oracle's cursor is after `i`
  symbols). A symbol with no selector left is `Error.data`, and no bit of it is read first
  (`decompress.c:78-79`, `nextSym_none`). What one table decodes is
  `Huffman.Decode.decode_eq_spec` (`Bzip2.Proofs.Huffman`).
* The run-length and move-to-front decoding, and its checks (a run digit with place value
  `N ≥ 2 * 1024 * 1024`, `decompress.c:396`; a byte past the block size, `decompress.c:410`,
  `decompress.c:417`, `decompress.c:427`), are `Rle.Symbols.decode_agrees`
  (`Bzip2.Proofs.Rle`), applied to the symbols read so far. The specification runs them as soon as
  the symbol that triggers them is read, before it reads any further symbol, so a failure of
  theirs is reported before a later failure of the Huffman code, as in the oracle.
* Input that ends before the end-of-block symbol is `Error.eof` on both sides. The
  specification's fuel is the number of bits left, which is enough because every symbol takes at
  least one bit (`decodeSym_sym`: every code length is in 1 to 20, as `Header.parse` checks).
-/

namespace Bzip2.Proofs.Decompress.Symbols

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Header
  Bzip2.Oracle.Decompress.Symbols Bzip2.Proofs.Huffman.Bits Bzip2.Proofs.Decompress.Read
  Bzip2.Proofs.Decompress.Header

/-! ### Facts about the specification's decoders -/

theorem loop_sym (lens : Spec.Huffman.Lens) : ∀ fuel zn zvec bits s rest,
    Spec.Huffman.loop lens fuel zn zvec bits = .sym s rest →
      s < lens.length ∧ rest.length ≤ bits.length := by
  intro fuel
  induction fuel with
  | zero => intro zn zvec bits s rest h; simp [Spec.Huffman.loop] at h
  | succ fuel ih =>
    intro zn zvec bits s rest h
    simp only [Spec.Huffman.loop] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · rename_i s' hs
            cases h
            refine ⟨?_, le_rfl⟩
            have hm := List.mem_of_getElem? hs
            simp only [Spec.Huffman.perm, List.mem_flatMap, List.mem_filter,
              List.mem_range] at hm
            obtain ⟨_, _, hm, _⟩ := hm
            exact hm
          · cases h
      · split at h
        · cases h
        · have := ih _ _ _ _ _ h
          simp only [List.length_cons]
          omega

/-- A symbol the specification decodes is a symbol of the table, and takes at least one bit
when the shortest code is at least one bit long. -/
theorem decodeSym_sym (lens : Spec.Huffman.Lens) (bits : List Bool) (s : Nat)
    (rest : List Bool) (h : Spec.Huffman.decodeSym lens bits = .sym s rest)
    (hmin : 1 ≤ Spec.Huffman.minLen lens) : s < lens.length ∧ rest.length < bits.length := by
  unfold Spec.Huffman.decodeSym at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hlen
    have := loop_sym lens _ _ _ _ _ _ h
    simp only [List.length_drop] at this
    omega

theorem flushRun_length (limit : Nat) (order acc : List UInt8) (es : Nat) (acc' : List UInt8)
    (h : Spec.MtfRle2.flushRun limit order acc es = .ok acc') (hacc : acc.length ≤ limit) :
    acc'.length ≤ limit := by
  unfold Spec.MtfRle2.flushRun at h
  split at h
  · cases h; exact hacc
  · split at h
    · cases h
    · split at h
      · cases h; simp; omega
      · cases h

theorem decodeAux_length (limit eobSym : Nat) : ∀ (syms : List Nat) (order acc : List UInt8)
    (es N : Nat) (block : List UInt8),
    Spec.MtfRle2.decodeAux limit eobSym order acc es N syms = .ok block → acc.length ≤ limit →
      block.length ≤ limit := by
  intro syms
  induction syms with
  | nil => intro order acc es N block h; simp [Spec.MtfRle2.decodeAux] at h
  | cons s ss ih =>
    intro order acc es N block h hacc
    rw [Spec.MtfRle2.decodeAux] at h
    split at h
    · split at h
      · cases h
      · exact ih _ _ _ _ _ h hacc
    · cases hf : Spec.MtfRle2.flushRun limit order acc es with
      | error e => rw [hf] at h; cases h
      | ok acc' =>
        rw [hf] at h
        have hl := flushRun_length limit order acc es acc' hf hacc
        simp only [bind, Except.bind] at h
        split at h
        · cases h; exact hl
        · split at h
          · cases h
          · split at h
            · exact ih _ _ _ _ _ h (by simp; omega)
            · cases h

/-- A block the specification decodes fits in `maxBlock level` bytes (`decompress.c:410`,
`decompress.c:417`, `decompress.c:427`). -/
theorem decode_length (level : Nat) (used : List UInt8) (syms : List Nat) (block : List UInt8)
    (h : Spec.MtfRle2.decode level used syms = .ok block) :
    block.length ≤ Spec.MtfRle2.maxBlock level := by
  unfold Spec.MtfRle2.decode at h
  split at h
  · cases h
  · exact decodeAux_length _ _ _ _ _ _ _ _ h (by simp)

/-! ### The oracle's cursor -/

/-- The cursor after `i` symbols: the selectors used (`groupNo + 1`) and the symbols left of the
group (`groupPos`, `decompress.c:76-87`), with no more selectors used than there are. -/
def CursorAt (h : Header) (i : Nat) (c : Cursor) : Prop :=
  c.groupsUsed = (i + 49) / 50 ∧ c.groupPos = (50 - i % 50) % 50 ∧
    c.groupsUsed ≤ h.selectors.size

theorem cursorAt_zero (h : Header) (r : BitReader) :
    CursorAt h 0 { reader := r, groupsUsed := 0, groupPos := 0 } :=
  ⟨rfl, rfl, Nat.zero_le _⟩

/-- With no selector for the `i`-th symbol's group, `nextSym` fails (`decompress.c:78-79`). -/
theorem nextSym_none (h : Header) (i : Nat) (c : Cursor) (hc : CursorAt h i c)
    (hs : h.selectors.toList[i / 50]? = none) :
    nextSym h c = .error (.data "Symbols: out of selectors") := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hsz : h.selectors.size ≤ i / 50 := by
    rw [List.getElem?_eq_none_iff] at hs
    simpa using hs
  have hp : c.groupPos = 0 := by
    rw [h2]
    by_contra hne
    have : c.groupsUsed = i / 50 + 1 := by rw [h1]; omega
    omega
  have hg : c.groupsUsed = i / 50 := by rw [h1]; omega
  unfold nextSym
  have hcond : (c.groupPos == 0 && decide (c.groupsUsed ≥ h.selectors.size)) = true := by
    simp only [hp, beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hg]
    omega
  simp only [hcond, ↓reduceIte]

/-- With a selector `sel` for the `i`-th symbol's group, `nextSym` reads the symbol with its
table and moves the cursor on (`decompress.c:76-87`). -/
theorem nextSym_some (h : Header) (i : Nat) (c : Cursor) (hc : CursorAt h i c) (sel : Nat)
    (hs : h.selectors.toList[i / 50]? = some sel) :
    nextSym h c = match Oracle.Decompress.Huffman.decodeSym h.tables[sel]! c.reader with
      | .error e => .error e
      | .ok (s, r) => .ok (s, ⟨r, (i + 50) / 50, (50 - (i + 1) % 50) % 50⟩) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hlt : i / 50 < h.selectors.size := by
    have := (List.getElem?_eq_some_iff.1 hs).1
    simpa using this
  have hsel : h.selectors[i / 50]! = sel := by
    rw [getElem!_pos h.selectors (i / 50) hlt]
    have := (List.getElem?_eq_some_iff.1 hs).2
    simpa using this
  unfold nextSym
  by_cases hi : i % 50 = 0
  · have hp : c.groupPos = 0 := by rw [h2, hi]
    have hg : c.groupsUsed = i / 50 := by rw [h1]; omega
    have hc2 : ¬ (i / 50 ≥ h.selectors.size) := by omega
    simp only [↓reduceIte, hp, beq_self_eq_true, hg,
      Nat.add_sub_cancel, hsel, Bool.true_and, decide_eq_true_eq, hc2]
    have e1 : i / 50 + 1 = (i + 50) / 50 := by omega
    have e2 : groupSize - 1 = (50 - (i + 1) % 50) % 50 := by unfold groupSize; omega
    rw [e1, e2]
    rfl
  · have hp : c.groupPos ≠ 0 := by rw [h2]; omega
    have hg : c.groupsUsed = i / 50 + 1 := by rw [h1]; omega
    have hp' : (c.groupPos == 0) = false := by simpa using hp
    simp only [hp', Bool.false_and, Bool.false_eq_true, ↓reduceIte, hg, Nat.add_sub_cancel,
      hsel]
    have e1 : i / 50 + 1 = (i + 50) / 50 := by omega
    have e2 : c.groupPos - 1 = (50 - (i + 1) % 50) % 50 := by rw [h2]; omega
    rw [e1, e2]
    rfl

theorem cursorAt_succ (h : Header) (i : Nat) (sel : Nat)
    (hs : h.selectors.toList[i / 50]? = some sel) (r : BitReader) :
    CursorAt h (i + 1) ⟨r, (i + 50) / 50, (50 - (i + 1) % 50) % 50⟩ := by
  have hlt : i / 50 < h.selectors.size := by
    have := (List.getElem?_eq_some_iff.1 hs).1
    simpa using this
  refine ⟨?_, rfl, ?_⟩
  · show (i + 50) / 50 = (i + 1 + 49) / 50
    omega
  · show (i + 50) / 50 ≤ h.selectors.size
    omega

/-- `nextSym` reads the symbols `syms` and then `s`. -/
theorem reads_append (h : Header) : ∀ (syms : List Nat) (c c' c'' : Cursor) (s : Nat),
    Rle.Symbols.Reads h c syms c' → nextSym h c' = .ok (s, c'') →
      Rle.Symbols.Reads h c (syms ++ [s]) c'' := by
  intro syms
  induction syms with
  | nil =>
    intro c c' c'' s hr hn
    simp only [Rle.Symbols.Reads] at hr
    subst hr
    exact ⟨c'', hn, rfl⟩
  | cons x xs ih =>
    intro c c' c'' s hr hn
    obtain ⟨c₁, h1, h2⟩ := hr
    exact ⟨c₁, h1, ih c₁ c' c'' s h2 hn⟩

/-! ### The symbol loop -/

/-- The specification's `readSymbol`, followed by `K`: the symbol and the bits after it, or the
error of a symbol that cannot be read. -/
theorem spec_readSymbol_bind {β : Type} (lens : Spec.Huffman.Lens)
    (K : Nat → Spec.Format.Parser β) (bs : List Bool) :
    (Spec.Format.readSymbol lens >>= K) bs = match Spec.Huffman.decodeSym lens bs with
      | .sym s rest => K s rest
      | .needMoreInput => .error .eof
      | .dataError => .error .data
      | .staleEntry => .error .data := by
  unfold Spec.Format.readSymbol
  rw [bind_assoc, spec_get_bind]
  cases Spec.Huffman.decodeSym lens bs <;> rfl

/-- The specification's symbol loop against `Symbols.decode`, from the symbols `syms` read so
far (the cursor `c` after them), on which the specification still needs more input. -/
theorem symbols_loop (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (h : Header) (f : Fields)
    (hrel : HeaderRel h f) (r : BitReader) (data : ByteArray) :
    ∀ fuel (syms : List Nat) (c : Cursor),
      Rle.Symbols.Reads h ⟨r, 0, 0⟩ syms c → CursorAt h syms.length c →
      (∀ s ∈ syms, s < h.alphaSize) →
      Spec.MtfRle2.decode level f.used syms.dropLast = .error .needMoreInput →
      Spec.MtfRle2.decode level f.used syms = .error .needMoreInput →
      c.reader.data = data → (bits c.reader).length ≤ fuel →
      Sim Prod.snd (fun s block => s.1 = Rle.Symbols.blockOf block ∧
          block.length ≤ Spec.MtfRle2.maxBlock level) data
        (Oracle.Decompress.Symbols.decode level h r)
        (Spec.Format.readSymbols level f.used f.selectors f.tables fuel syms.length syms
          (bits c.reader)) := by
  have hused := hrel.used
  have hpos : 0 < h.usedBytes.size := by
    rw [← Array.length_toList, hused]
    exact List.length_pos_iff.2 hrel.used_ne
  have hu : h.usedBytes.size ≤ 256 := by
    rw [← Array.length_toList, hused]
    exact hrel.used_le
  have halpha : h.alphaSize = h.usedBytes.size + 2 := by
    rw [hrel.alphaSize, ← hused, Array.length_toList]
  obtain ⟨ls, hts, hfs, hls⟩ := hrel.tables
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro syms c hread hcur hlt hmin hneed hd hlen
  rw [Spec.Format.readSymbols]
  have agrees : ∀ (syms' : List Nat) (c' : Cursor),
      Rle.Symbols.Reads h ⟨r, 0, 0⟩ syms' c' → (∀ s ∈ syms', s < h.alphaSize) →
      Spec.MtfRle2.decode level f.used syms'.dropLast = .error .needMoreInput →
      Rle.Symbols.Agrees h (Oracle.Decompress.Symbols.decode level h r)
        (Spec.MtfRle2.decode level f.used syms') c' := by
    intro syms' c' hread' hlt' hmin'
    rw [← hused] at hmin' ⊢
    exact Rle.Symbols.decode_agrees level h r syms' c' hl hpos hu halpha hread' hlt' hmin'
  have hsel := hrel.selectors
  have ha := agrees syms c hread hlt hmin
  rw [hneed] at ha
  cases hs : f.selectors[syms.length / 50]? with
  | none =>
    have hn := nextSym_none h syms.length c hcur (by rw [hsel]; exact hs)
    rw [ha _ hn]
    rfl
  | some sel =>
    have hselt : sel < f.groups := hrel.selectors_lt sel (List.mem_of_getElem? hs)
    have hlsl : ls.length = f.groups := by rw [← hrel.tables_length, hfs, List.length_map]
    have hsl : sel < ls.length := by omega
    have htab : f.tables[sel]? = some (Huffman.DecodeTables.lensOf ls[sel]) := by
      rw [hfs, List.getElem?_map, List.getElem?_eq_getElem hsl]
      rfl
    have htab' : h.tables[sel]! = Huffman.DecodeTables.tablesOf ls[sel] := by
      have hsz : sel < h.tables.size := by
        rw [← Array.length_toList, hts, List.length_map]; exact hsl
      rw [getElem!_pos h.tables sel hsz, ← Array.getElem_toList]
      simp only [hts, List.getElem_map]
    simp only [htab]
    rw [spec_readSymbol_bind]
    obtain ⟨hlsize, hlegal⟩ := hls ls[sel] (List.getElem_mem _)
    have hm := Huffman.Decode.decode_eq_spec ls[sel] (by omega)
      (by unfold Oracle.Decompress.Huffman.maxAlphaSize; have := hrel.used_le; omega)
      hlegal c.reader
    have hn := nextSym_some h syms.length c hcur sel (by rw [hsel]; exact hs)
    rw [htab'] at hn
    cases hdec : Spec.Huffman.decodeSym (Huffman.DecodeTables.lensOf ls[sel]) (bits c.reader) with
    | staleEntry => rw [hdec] at hm; exact hm.elim
    | needMoreInput =>
      rw [hdec] at hm
      simp only [Huffman.Decode.Matches] at hm
      rw [hm] at hn
      rw [ha _ hn]
      rfl
    | dataError =>
      rw [hdec] at hm
      obtain ⟨d, hm⟩ := hm
      rw [hm] at hn
      rw [ha _ hn]
      rfl
    | sym s rest =>
      rw [hdec] at hm
      obtain ⟨r', hm1, hm2, hm3⟩ := hm
      rw [hm1] at hn
      simp only at hn
      have hmin1 : 1 ≤ Spec.Huffman.minLen (Huffman.DecodeTables.lensOf ls[sel]) := by
        have hne : Huffman.DecodeTables.lensOf ls[sel] ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp only [Huffman.DecodeTables.lensOf_length, List.length_nil] at this
          omega
        exact (Huffman.DecodeTables.minLen_maxLen _ hne (fun x hx => by
          simp only [Huffman.DecodeTables.lensOf, List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact hlegal y (by simpa using hy))).1
      obtain ⟨hslt, hrest⟩ := decodeSym_sym _ _ s rest hdec hmin1
      rw [Huffman.DecodeTables.lensOf_length, hlsize] at hslt
      have hsa : s < h.alphaSize := by rw [hrel.alphaSize]; exact hslt
      have hread' := reads_append h syms ⟨r, 0, 0⟩ c _ s hread hn
      have hcur' := cursorAt_succ h syms.length sel (by rw [hsel]; exact hs) r'
      have hlt' : ∀ x ∈ syms ++ [s], x < h.alphaSize := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hlt x hx
        · simp only [List.mem_singleton] at hx
          exact hx ▸ hsa
      have hmin' : Spec.MtfRle2.decode level f.used (syms ++ [s]).dropLast =
          .error .needMoreInput := by
        rw [List.dropLast_concat]; exact hneed
      have ha' := agrees (syms ++ [s]) _ hread' hlt' hmin'
      simp only
      cases hdec2 : Spec.MtfRle2.decode level f.used (syms ++ [s]) with
      | ok block =>
        rw [hdec2] at ha'
        simp only [Rle.Symbols.Agrees] at ha'
        rw [ha']
        exact ⟨⟨rfl, decode_length level f.used _ block hdec2⟩, by rw [← hd]; exact hm2, hm3⟩
      | error e =>
        cases e with
        | dataError =>
          rw [hdec2] at ha'
          obtain ⟨msg, ha'⟩ := ha'
          rw [ha']
          rfl
        | needMoreInput =>
          cases fuel with
          | zero => omega
          | succ m =>
            have := ih m (by omega) (syms ++ [s]) _ hread' (by simpa using hcur') hlt' hmin'
              hdec2 (by rw [← hd]; exact hm2) (by simp only; rw [hm3]; omega)
            simp only [List.length_append, List.length_singleton] at this
            rw [hm3] at this
            exact this

/-- `Symbols.decode` against the specification's `readSymbols`, from the end of the header: the
same block (as `Rle.Symbols.blockOf` lays it out), at most `maxBlock level` bytes long, or the
same class of error. -/
theorem sim_symbols (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (h : Header) (f : Fields)
    (hrel : HeaderRel h f) (r : BitReader) (data : ByteArray) (hd : r.data = data) :
    Sim Prod.snd (fun s block => s.1 = Rle.Symbols.blockOf block ∧
        block.length ≤ Spec.MtfRle2.maxBlock level) data
      (Oracle.Decompress.Symbols.decode level h r)
      (Spec.Format.readSymbols level f.used f.selectors f.tables (bits r).length 0 []
        (bits r)) := by
  have hnil : Spec.MtfRle2.decode level f.used [] = .error .needMoreInput := by
    unfold Spec.MtfRle2.decode
    rw [ite_eq_right hrel.used_ne]
    rfl
  exact symbols_loop level hl h f hrel r data (bits r).length [] ⟨r, 0, 0⟩ rfl
    (cursorAt_zero h r) (by simp) hnil hnil hd le_rfl

end Bzip2.Proofs.Decompress.Symbols

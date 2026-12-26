import fn.sendMTFValues.WriteMap
import fn.sendMTFValues.WriteSel
import fn.sendMTFValues.WriteLen
import fn.sendMTFValues.WriteSym

/-!
# `sendMTFValues`, the third section: writing the bits (`compress.c:494-598`)

`write_sect : WriteSect E (fun c _ m => Written m c)`: from the cut `Coded` (`compress.c:494`),
for every call and every memory that meets `AtCoded`, the run reaches the return within a number
of blocks that does not depend on the call, changes only `writeWrites` (`numZ`, `bsBuff`,
`bsLive`, `zbits` from `numZ` on, `inUse16`), and leaves `Written`:

* the bit writer the memory holds is the Oracle's `oracleWrite` of the one at the cut:
  `writeMap`, `writeSelectors`, `writeLengths` and `writeSymbols` of `Compress.Stream`, in turn;
* `zbits[0..numZ)` is exactly the whole bytes before the last `bsW` call, the code of the last
  symbol, of width `lastBits` (what `Stream.Compress.Block.writeBlock` returns).

The only thing assumed of a callee is `bsW.Spec E (E.call "bsW")`; `AssertH` 3006 and 3007 are
never reached.

The pieces: `WriteMap.lean` (`compress.c:497-515`), `WriteSel.lean` (`518-526`),
`WriteLen.lean` (`529-542`), `WriteSym.lean` (`545-597`), on `WriteBase.lean`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.BitIO
open Bzip2.Oracle.Compress.Stream (writeSelectors writeLengths writeSymbols)
open Bzip2.Proofs.Compress.Writer (view WF Writes)
open Bzip2.Proofs.Compress.Lengths (deltaBits lensBits tableBits tablesBits)
open Bzip2.Proofs.Compress.Selectors (selBits)
open Bzip2.Proofs.Compress.Symbols (symBits)

/-- What the Oracle writes for the call's map, selectors, code lengths and symbols after `w`, as
`Stream.Compress.Block.writeBlock` calls its writers. -/
def oracleWrite (c : Call) (w : BitWriter) : BitWriter :=
  writeSymbols (writeLengths (writeSelectors
    (Bzip2.Oracle.Compress.Stream.writeMap w (inUseArr c)) c.tables) c.tables) c.mtfv c.tables

/-- The width of the last `bsW` call, the code of the last symbol, as
`Stream.Compress.Block.writeBlock` returns it. -/
def lastBits (c : Call) : Nat :=
  let table := c.tables.selector[(c.mtfv.size - 1) / Bzip2.Oracle.Compress.Huffman.groupSize]!
  (c.tables.len[table]!)[(c.mtfv[c.mtfv.size - 1]!).toNat]!

/-- **What is written** when `sendMTFValues` returns: the memory holds the bit writer
`(Z, buff, live)`, which is the Oracle's after the four writers, with as many bytes out of the
buffer as the last `bsW` call leaves. -/
def Written (m : Mem) (c : Call) : Prop :=
  ∃ (Z : List UInt8) (buff : BitVec 32) (live : Nat),
    bsW.Holds m c.sb c.so c.zb c.zo Z buff live ∧ live ≤ 32 ∧ buff.toNat % 2 ^ (32 - live) = 0 ∧
    bsW.writer Z buff live = oracleWrite c (bsW.writer c.Z c.buff c.live) ∧
    Z.length = ((oracleWrite c (bsW.writer c.Z c.buff c.live)).bitLen - lastBits c) / 8

/-- The bits of the section. -/
def writeBitsOf (c : Call) : List Bool :=
  mapBits c ++ selBits c.nGroups c.tables.selector.toList ++
    tablesBits (c.tables.len.toList.map Array.toList) ++
    symBits (c.tables.len.toList.map Array.toList) c.tables.selector.toList
      (c.mtfv.toList.map UInt16.toNat)

/-- The Oracle's four writers append `writeBitsOf`, for every call that meets `Inputs`. -/
theorem writes_oracleWrite {c : Call} {m1 : Mem} (h : Inputs m1 c) :
    Writes (oracleWrite c) (writeBitsOf c) := by
  have hin := h.nInUse_le
  have h2 : 2 ≤ c.alpha := by unfold Call.alpha; omega
  have h258 : c.alpha ≤ 258 := by unfold Call.alpha; omega
  have ab := assert_bounds h
  have hg : c.tables.nGroups = c.nGroups :=
    Bzip2.Proofs.Compress.Selectors.choose_nGroups_eq _ _
  have hs : c.tables.selector.size = c.nSelectors := ab.2.2.2.2.2
  have hg6 := nGroups_bounds c
  have hn : c.nSelectors ≤ 18002 := ab.2.2.1.2
  have hsel : ∀ s ∈ c.tables.selector.toList, s < c.tables.nGroups := by
    intro s hs'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs'
    rw [Array.length_toList] at hj
    rw [hg, Array.getElem_toList, ← getElem!_pos c.tables.selector j hj]
    exact ab.2.2.2.2.1 j (by omega)
  have hsym : ∀ s ∈ c.mtfv.toList, s.toNat < c.alpha := by
    intro s hs'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs'
    rw [Array.length_toList] at hj
    rw [Array.getElem_toList, ← getElem!_pos c.mtfv j hj]
    exact h.sym_lt j hj
  have hlen : ∀ a ∈ c.tables.len.toList, ∀ x ∈ a.toList, x < 32 := by
    obtain ⟨hsz, hone⟩ := Bzip2.Proofs.Huffman.Tables.choose_lengths c.mtfv c.alpha h2 h258
    change c.tables.len.size = c.tables.nGroups at hsz
    intro a ha x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 ha
    rw [Array.length_toList] at ht
    have := (hone t (by change t < c.tables.nGroups; omega)).2.1 x (by
      change x ∈ c.tables.len[t]!
      rw [getElem!_pos c.tables.len t ht]
      exact Array.mem_toList_iff.1 hx)
    omega
  have w1 := Bzip2.Proofs.Compress.Map.writes_writeMap (inUseArr c)
  rw [mapBits_eq] at w1
  have w2 := Bzip2.Proofs.Compress.WriteSelectors.writes_writeSelectors c.tables (by omega)
    (by omega) hsel
  rw [hg] at w2
  have w3 := Bzip2.Proofs.Compress.WriteLengths.writes_writeLengths c.tables hlen
  have w4 := Bzip2.Proofs.Compress.WriteSymbols.writes_writeSymbols c.mtfv c.alpha h2 h258 hsym
    hsel
  exact ((w1.comp w2).comp w3).comp w4

/-! ## The bits fit in `writeBound` -/

private theorem length_lensBits : ∀ (lens : List Nat) (curr : Nat), 1 ≤ curr → curr ≤ 17 →
    (∀ l ∈ lens, 1 ≤ l ∧ l ≤ 17) → (lensBits curr lens).length ≤ 33 * lens.length := by
  intro lens
  induction lens with
  | nil => simp [lensBits]
  | cons a l ih =>
    intro curr h1 h2 h
    have ha := h a (by simp)
    have := ih a ha.1 ha.2 fun x hx => h x (by simp [hx])
    have hd : (deltaBits curr a).length ≤ 32 := by
      unfold deltaBits
      split <;> simp <;> omega
    simp only [lensBits, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem length_tablesBits {E : Env} {c : Call} {st : Nat} {m1 : Mem}
    (h : Start E c st m1) :
    (tablesBits (c.tables.len.toList.map Array.toList)).length ≤
      c.nGroups * (5 + c.alpha * 33) := by
  obtain ⟨h2, -⟩ := start_alpha_bounds h
  have one : ∀ t < c.nGroups, (tableBits (lensOf c t)).length ≤ 5 + c.alpha * 33 := by
    intro t ht
    have hall : ∀ l ∈ lensOf c t, 1 ≤ l ∧ l ≤ 17 := by
      intro l hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
      exact lenOf_bounds h ht (by have := (List.mem_range'_1.1 hv).2; omega)
    have hhead : (lensOf c t).headD 0 ∈ lensOf c t := by
      obtain ⟨a, ha⟩ : ∃ a, c.alpha = a + 1 := ⟨c.alpha - 1, by omega⟩
      simp [lensOf, ha, List.range'_succ]
    have hf := hall _ hhead
    have := length_lensBits (lensOf c t) _ hf.1 hf.2 hall
    have hl : (lensOf c t).length = c.alpha := by simp [lensOf]
    unfold tableBits
    rw [List.length_append, Bzip2.Bridge.Fn.bsW.length_written]
    omega
  have all : ∀ n t, t + n ≤ c.nGroups →
      (tablesBits ((List.range' t n).map (lensOf c))).length ≤ n * (5 + c.alpha * 33) := by
    intro n
    induction n with
    | zero => simp [tablesBits]
    | succ n ih =>
      intro t ht
      have h1 := one t (by omega)
      have h3 := ih (t + 1) (by omega)
      unfold tablesBits at h3 ⊢
      rw [List.range'_succ, List.map_cons, List.map_cons, List.flatten_cons, List.length_append,
        Nat.succ_mul]
      omega
  rw [tables_lens h]
  exact all c.nGroups 0 (by omega)

private theorem length_symBits_le {E : Env} {c : Call} {st : Nat} {m1 : Mem}
    (h : Start E c st m1) :
    (symBits (c.tables.len.toList.map Array.toList) c.tables.selector.toList
      (c.mtfv.toList.map UInt16.toNat)).length ≤ 17 * c.nMTF := by
  rw [symBits_block h]
  have all : ∀ n p, p + n ≤ c.nMTF → (symBitsAt c p n).length ≤ 17 * n := by
    intro n
    induction n with
    | zero => simp [symBitsAt]
    | succ n ih =>
      intro p hp
      have h1 := (symFacts h (i := p) (by omega)).L_le
      have h2 := ih (p + 1) (by omega)
      rw [symBitsAt_succ, List.length_append, symW, Bzip2.Bridge.Fn.bsW.length_written]
      omega
  exact all c.nMTF 0 (by omega)

theorem length_writeBitsOf_le {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    (writeBitsOf c).length ≤ writeBound c := by
  have h1 := length_mapBits_le c
  have h2 := length_selBits_le h
  have h3 := length_tablesBits h
  have h4 := length_symBits_le h
  unfold writeBitsOf writeBound
  simp only [List.length_append]
  omega

/-! ## `inUse16` keeps the facts of the cut -/

/-- The first loop writes only the stack object `inUse16`, so `AtCoded` still holds. -/
private theorem start_after {E : Env} {c : Call} {st : Nat} {m m1 : Mem} (h : Start E c st m)
    (u : Unchanged (fun b _ => b = st + 3) m m1) : Start E c st m1 := by
  have hs := h.1.locals.s_lt
  have hv := h.1.locals.v_lt
  have hz := h.1.locals.z_lt
  have hsb := h.1.hyps.s_obj.lt
  have hg := nGroups_bounds c
  have ha : c.alpha ≤ 258 := (start_alpha_bounds h).2
  refine ⟨h.1.unchanged u (fun _ _ => by omega) (fun _ => by omega) (fun _ _ _ => by omega),
    { h.2 with len_bytes := ?_, selector_bytes := ?_, code_words := ?_, selectorMtf_bytes := ?_ }⟩
  · intro t ht v hv'
    rw [u.byte hsb (by omega)]
    exact h.2.len_bytes t ht v hv'
  · intro i hi
    rw [u.byte hsb (by omega)]
    exact h.2.selector_bytes i hi
  · intro t ht v hv'
    rw [u.read hsb fun _ _ _ => by omega]
    exact h.2.code_words t ht v hv'
  · intro i hi
    rw [u.byte hsb (by omega)]
    exact h.2.selectorMtf_bytes i hi

/-! ## The section -/

/-- **The third section** (`compress.c:494-598`): for every call, from a memory that meets
`AtCoded` the run reaches the return, writes only `writeWrites`, and leaves `Written`: the bits
of the Oracle's `writeMap`, `writeSelectors`, `writeLengths` and `writeSymbols`, in `zbits` and
the bit buffer as the last `bsW` call leaves them. -/
theorem write_sectK (E : Env) (hb : bsW.Spec E (E.call "bsW")) :
    SectK E 3000000 (AtCoded E) codedCut (fun _ _ => returnCut) writeWrites
      (fun c _ m => Written m c) := by
  intro c st m h
  have hn : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  obtain ⟨k1, hk1, m1, r1, u1, h16⟩ := inUse16_goes E c st m h
  have h1 : Start E c st m1 := start_after h u1
  have hall := length_writeBitsOf_le h1
  unfold writeBitsOf at hall
  have hall' := hall
  simp only [List.length_append] at hall'
  have hmap : (mapBits c).length ≤ 272 := length_mapBits_le c
  have hsel := length_selBits_le h1
  -- the map
  have g2 := map_goes E c st hb m1 h1 h16 m1 [] none (Out.start h1) (by
    simp only [List.length_nil, writeBound]
    omega)
  rw [List.nil_append] at g2
  obtain ⟨k2, hk2, m2, r2, l2, o2⟩ := g2
  -- the selectors
  obtain ⟨k3, hk3, m3, r3, l3, o3⟩ := sel_goes E c st m1 hb h1 m2 _ _ o2 (by
    unfold writeBound at *
    have hz := Bzip2.Bridge.Fn.bsW.length_written 3 c.nGroups
    have : (selBits c.nGroups c.tables.selector.toList).length =
        18 + ((List.range' 0 c.nSelectors).flatMap fun i =>
          Bzip2.Proofs.Compress.Selectors.unary (selPos c i)).length := by
      rw [selBits_block h1]
      simp only [List.length_append, Bzip2.Bridge.Fn.bsW.length_written]
    have hm : (mapBits c).length ≤ 272 := hmap
    omega)
  -- the code lengths
  obtain ⟨k4, hk4, m4, r4, l4, o4⟩ := len_goes E c st m1 hb h1 m3 _ _ o3 (by
    simp only [List.length_append]
    omega)
  -- the symbols
  obtain ⟨k5, hk5, m5, r5, o5⟩ := sym_goes E c st m1 hb h1 m4 _ _ o4 (by
    simp only [List.length_append]
    omega)
  refine ⟨k1 + k2 + k3 + k4 + k5, by omega, m5,
    (((r1.trans r2).trans r3).trans r4).trans r5, ?_, ?_⟩
  · refine (u1.mono fun _ _ x => Or.inr (Or.inr (Or.inr x))).trans (o5.frame.mono ?_)
    rintro b i (x | x | x)
    · exact Or.inl x
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inr (Or.inl x))
  · obtain ⟨-, Z, buff, live, w, hview, -, -, hlast⟩ := o5
    have hW := writes_oracleWrite h1.1.hyps.toInputs (bsW.writer c.Z c.buff c.live) (bsW.wf_writer _ _ _)
    have e : bsW.writer Z buff live = oracleWrite c (bsW.writer c.Z c.buff c.live) := by
      refine bsW.view_inj _ _ (bsW.wf_writer _ _ _) hW.1 ?_
      rw [hview, hW.2, writeBitsOf, view0]
    refine ⟨Z, buff, live, w.holds, w.live_le, w.buff_low, e, ?_⟩
    have hbit : (bsW.writer Z buff live).bitLen = 8 * Z.length + live := by
      have : (bsW.writer Z buff live).buf.size = Z.length + live / 8 := by
        simp [bsW.writer, ByteArray.size, bsW.length_topBytes]
      unfold BitWriter.bitLen
      rw [this]
      simp only [bsW.writer]
      omega
    have hl : lastBits c = symL c (c.nMTF - 1) := by
      unfold lastBits symL symT symS Call.nMTF
      rfl
    obtain ⟨a, b⟩ := hlast _ rfl
    rw [← e, hbit, hl]
    omega

/-- `write_sectK` as `State.lean` states the third section, `WriteSect`. -/
theorem write_sect (E : Env) (hb : bsW.Spec E (E.call "bsW")) :
    WriteSect E (fun c _ m => Written m c) :=
  (write_sectK E hb).sect

end Bzip2.Bridge.Fn.sendMTFValues

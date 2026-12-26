import fn.sendMTFValues.WriteBase
import Bzip2.Proofs.Compress.WriteSelectors

/-!
# `sendMTFValues`: the selectors (`compress.c:518-526`)

`sel_goes`: the number of tables in 3 bits, the number of selectors in 15 and each selector's
move-to-front position in unary, one `bsW` each: the bits `Selectors.selBits` of the Oracle's
selectors, which are those of the Oracle's `writeSelectors` (`writes_writeSelectors`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Tables (written)
open Bzip2.Proofs.Compress.Selectors (unary selBits)

/-- The position of selector `i` (`s->selectorMtf[i]`). -/
def selPos (c : Call) (i : Nat) : Nat := (selectorPositions c)[i]!

theorem length_selectorPositions {E : Env} {c : Call} {st : Nat} {m1 : Mem}
    (h : Start E c st m1) : (selectorPositions c).length = c.nSelectors := by
  unfold selectorPositions
  rw [Bzip2.Proofs.Compress.Selectors.length_positions, Array.length_toList]
  exact (sizes_of_hyps h.1.hyps).2

theorem selPos_lt {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) {i : Nat}
    (hi : i < c.nSelectors) : selPos c i < c.nGroups := by
  have hlen := length_selectorPositions h
  have hs := (assert_bounds h.1.hyps.toInputs).2.2.2.2.1
  have hsz := (sizes_of_hyps h.1.hyps).2
  have hall : ∀ x ∈ c.tables.selector.toList, x ∈ List.range c.nGroups := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [Array.length_toList] at hj
    rw [List.mem_range, Array.getElem_toList, ← getElem!_pos c.tables.selector j hj]
    exact hs j (by omega)
  have := Bzip2.Proofs.Compress.Selectors.positions_lt _ _ hall (selPos c i) (by
    unfold selPos
    rw [getElem!_pos (selectorPositions c) i (by omega)]
    exact List.getElem_mem _)
  simpa using this

private theorem flatMap_by_index (l : List Nat) (f : Nat → List Bool) :
    l.flatMap f = (List.range' 0 l.length).flatMap fun i => f l[i]! := by
  have e : (List.range' 0 l.length).map (fun i => l[i]!) = l := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [getElem!_pos l i h2, List.getElem?_eq_getElem h2]
  conv => lhs; rw [← e]
  rw [List.flatMap_map]

/-- `selBits` of the block's selectors, selector by selector. -/
theorem selBits_block {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    selBits c.nGroups c.tables.selector.toList =
      written 3 c.nGroups ++ written 15 c.nSelectors ++
        (List.range' 0 c.nSelectors).flatMap fun i => unary (selPos c i) := by
  unfold selBits
  rw [Array.length_toList, (sizes_of_hyps h.1.hyps).2]
  congr 1
  change (selectorPositions c).flatMap unary = _
  rw [flatMap_by_index, length_selectorPositions h]
  rfl

private theorem written_true : written 1 1 = [true] := rfl

private theorem written_false : written 1 0 = [false] := rfl

theorem length_selBits_le {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    (selBits c.nGroups c.tables.selector.toList).length ≤ 18 + 6 * c.nSelectors := by
  have hg := nGroups_bounds c
  have hl : ∀ n i, i + n ≤ c.nSelectors →
      ((List.range' i n).flatMap fun k => unary (selPos c k)).length ≤ 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      have := selPos_lt h (i := i) (by omega)
      have := ih (i + 1) (by omega)
      have : (unary (selPos c i)).length = selPos c i + 1 := by simp [unary]
      rw [List.range'_succ, List.flatMap_cons, List.length_append]
      omega
  have := hl c.nSelectors 0 (by omega)
  rw [selBits_block h]
  simp only [List.length_append, written, List.length_map, List.length_reverse,
    List.length_range]
  omega

section
variable (E : Env) (c : Call) (st : Nat) (m1 : Mem)

private abbrev S : Ptr := .mem c.sb c.so
private abbrev V : Ptr := .mem c.vb c.vo
private abbrev A : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.alpha)
private abbrev G : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nGroups)
private abbrev N : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors)
/-- A number as an `i32`. -/
local notation "w32 " n => Bits.ofBitVec (BitVec.ofNat 32 n)

variable (hb : bsW.Spec E (E.call "bsW")) (h : Start E c st m1) (nB : BitVec 32)
include hb h

/-- The test of the loop over the selectors (`compress.c:521`). -/
private def headI (i : Nat) : Label :=
  .bb2298 (w32 i) (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)

/-- The test of the loop over one selector's ones (`compress.c:522`). -/
private def headJ (i j : Nat) : Label :=
  .bb2301 (w32 j) (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)

/-- `j < s->selectorMtf[i]` (`compress.c:522`). -/
private theorem testJ {bits : List Bool} {last : Option Nat} {m : Mem}
    (o : Out c m1 bits last m) (i j : Nat) (hi : i < c.nSelectors) (hj : j ≤ selPos c i) :
    (step E (headJ c nB i j)).run m = .ok (.jump
      (if j < selPos c i then
        .bb2308 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i) (w32 j)
      else .bb2311 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m) := by
  have hg := nGroups_bounds c
  have hp := selPos_lt h hi
  have hn : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  have g1 : (gep (.mem c.sb c.so) [19706]).run m = .ok (.mem c.sb (c.so + 19706 : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  have g2 : (gep (.mem c.sb (c.so + 19706 : Nat)) [(i : Int)]).run m =
      .ok (.mem c.sb (c.so + 19706 + i : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  have l1 : (load 8 (.mem c.sb (c.so + 19706 + i : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 (selPos c i)), m) := by
    refine load_8 o.s_obj _ _ (by omega) ?_
    rw [o.s_byte h (by unfold NotWriter; omega)]
    exact h.2.selectorMtf_bytes i hi
  simp only [step, headJ, bb2301, run_bind, bits_simp, g1, idx32 i (by omega), g2, l1,
    setWidth32_byte (selPos c i) (by omega), Bits.slt_ofBitVec, Bits.run_branch,
    slt_ofNat32 j (selPos c i) (by omega) (by omega)]
  by_cases hlt : j < selPos c i <;> simp [hlt] <;> rfl

/-- The unary code of one selector (`compress.c:522-523`). -/
private theorem loopJ (i : Nat) (hi : i < c.nSelectors) :
    ∀ n j, j + n = selPos c i → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m → bits.length + n + 1 ≤ writeBound c →
      Goes E (2 * n + 2) (headJ c nB i j) m (headI c nB (i + 1)) fun m' =>
        ∃ last', Out c m1 (bits ++ (List.replicate n true ++ [false])) last' m' := by
  have hn : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  have hg := nGroups_bounds c
  have hp := selPos_lt h hi
  intro n
  induction n with
  | zero =>
    intro j hj m bits last o hbound
    have b1 := testJ E c st m1 hb h nB o i j hi (by omega)
    rw [if_neg (by omega)] at b1
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 1 0 (by omega) (by omega) (by omega) (by omega)
    rw [written_false] at o'
    have b2 : (step E (.bb2311 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
        .ok (.jump (headI c nB (i + 1)), m') := by
      simp only [step, bb2311, run_bind,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl]
      rw [hrun]
      simp only [bits_simp, run_bind, run_pure, addn i 1 (by omega)]
      rfl
    exact Goes.block b1 (Goes.block b2 (Goes.done ⟨_, o'⟩))
  | succ n ih =>
    intro j hj m bits last o hbound
    have b1 := testJ E c st m1 hb h nB o i j hi (by omega)
    rw [if_pos (by omega)] at b1
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 1 1 (by omega) (by omega) (by omega) (by omega)
    rw [written_true] at o'
    have b2 : (step E (.bb2308 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)
        (w32 j))).run m = .ok (.jump (headJ c nB i (j + 1)), m') := by
      simp only [step, bb2308, run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
      rw [hrun]
      simp only [bits_simp, run_bind, run_pure, addn j 1 (by omega)]
      rfl
    have rest := ih (j + 1) (by omega) m' _ _ o' (by simp; omega)
    rw [List.append_assoc] at rest
    have e : [true] ++ (List.replicate n true ++ [false]) =
        List.replicate (n + 1) true ++ [false] := by
      rw [List.replicate_succ]; rfl
    rw [e] at rest
    exact (Goes.block b1 (Goes.block b2 rest)).mono (by omega)

/-- The loop over the selectors (`compress.c:521-524`). -/
private theorem loopI :
    ∀ n i, i + n = c.nSelectors → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m → bits.length + 6 * n ≤ writeBound c →
      Goes E (20 * n + 1) (headI c nB i) m
        (.bb2314 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)) fun m' =>
        ∃ last', Out c m1 (bits ++ (List.range' i n).flatMap fun k => unary (selPos c k))
          last' m' := by
  have hn : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  have hg := nGroups_bounds c
  intro n
  induction n with
  | zero =>
    intro i hi m bits last o _
    have e : i = c.nSelectors := by omega
    subst e
    refine Goes.block (l' := .bb2314 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)) (m' := m)
      ?_ (Goes.done ⟨last, by simpa using o⟩)
    simp only [step, headI, bb2298, run_bind,
      br_slt c.nSelectors c.nSelectors (by omega) (by omega), Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro i hi m bits last o hbound
    have hlt : i < c.nSelectors := by omega
    have hp := selPos_lt h hlt
    have b1 : (step E (headI c nB i)).run m = .ok (.jump (headJ c nB i 0), m) := by
      simp only [step, headI, headJ, bb2298, run_bind,
        br_slt i c.nSelectors (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
      rfl
    have r1 := loopJ E c st m1 hb h nB i hlt (selPos c i) 0 (by omega) m bits last o (by omega)
    have hlen : (List.replicate (selPos c i) true ++ [false]).length ≤ 6 := by
      simp; omega
    have r := Goes.trans r1 (Q := fun m' => ∃ last', Out c m1
        ((bits ++ (List.replicate (selPos c i) true ++ [false])) ++
          (List.range' (i + 1) n).flatMap fun k => unary (selPos c k)) last' m')
      (l2 := .bb2314 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB))
      (K2 := 20 * n + 1) (fun m2 ⟨last2, o2⟩ =>
        ih (i + 1) (by omega) m2 _ _ o2 (by rw [List.length_append]; omega))
    rw [List.append_assoc] at r
    rw [show (List.range' i (n + 1)).flatMap (fun k => unary (selPos c k)) =
      (List.replicate (selPos c i) true ++ [false]) ++
        (List.range' (i + 1) n).flatMap (fun k => unary (selPos c k)) by
        simp [List.range'_succ, unary]]
    exact (Goes.block b1 r).mono (by omega)

omit nB in
/-- **The selectors** (`compress.c:518-526`): from `compress.c:518` (`bb2295`) the run writes
`selBits` through `bsW.Spec` and reaches `compress.c:529` (`bb2324`). -/
theorem sel_goes (m : Mem) (bits : List Bool) (last : Option Nat) (o : Out c m1 bits last m)
    (hbound : bits.length + 18 + 6 * c.nSelectors ≤ writeBound c) :
    Goes E (20 * c.nSelectors + 3) (.bb2295 (S c) (V c) (A c) (G c) (N c)) m
      (.bb2324 (S c) (V c) (A c) (G c) (N c)) fun m' =>
        ∃ last', Out c m1 (bits ++ selBits c.nGroups c.tables.selector.toList) last' m' := by
  have hn : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  have hg := nGroups_bounds c
  obtain ⟨x, lx⟩ := o.numZ
  have g : (gep (.mem c.sb c.so) [116]).run m = .ok (.mem c.sb (c.so + 116 : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  obtain ⟨m2, run2, o2⟩ := o.emit hb h 3 c.nGroups (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m3, run3, o3⟩ := o2.emit hb h 15 c.nSelectors (by omega) (by omega) (by omega)
    (by simp [written]; omega)
  have b1 : (step E (.bb2295 (S c) (V c) (A c) (G c) (N c))).run m =
      .ok (.jump (headI c x 0), m3) := by
    simp only [step, bb2295, headI, run_bind, g, lx,
      show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
      show (15 : BitVec 32) = BitVec.ofNat 32 15 from rfl]
    rw [run2]
    simp only [bits_simp]
    rw [run3]
    rfl
  have r1 := loopI E c st m1 hb h x c.nSelectors 0 (by omega) m3 _ _ o3
    (by simp [written]; omega)
  have r2 := Goes.trans r1 (Q := fun m' => ∃ last',
      Out c m1 (bits ++ selBits c.nGroups c.tables.selector.toList) last' m')
    (l2 := .bb2324 (S c) (V c) (A c) (G c) (N c)) (K2 := 1) (fun m4 ⟨last4, o4⟩ => by
      have g6 : (gep (.mem c.sb c.so) [656]).run m4 = .ok (.mem c.sb (c.so + 656 : Nat), m4) :=
        gepn o4.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
      have e : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
        have := h.1.hyps.verbosity_lt
        rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]
        exact decide_eq_false (by omega)
      refine Goes.block (l' := .bb2324 (S c) (V c) (A c) (G c) (N c)) (m' := m4) ?_
        (Goes.done ⟨last4, ?_⟩)
      · simp only [step, bb2314, run_bind, g6, o4.verbosity h, Bits.sle_ofBitVec, e,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      · rw [selBits_block h, ← List.append_assoc, ← List.append_assoc]
        exact o4)
  exact (Goes.block b1 r2).mono (by omega)

end

end Bzip2.Bridge.Fn.sendMTFValues

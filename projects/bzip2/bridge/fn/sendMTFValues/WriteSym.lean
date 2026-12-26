import fn.sendMTFValues.WriteBase
import Bzip2.Proofs.Compress.WriteSymbols

/-!
# `sendMTFValues`: the symbols (`compress.c:545-597`)

`sym_goes`: the loop over the groups of 50 symbols writes each symbol's code in its group's table,
one `bsW` each, the checks 3006 (`compress.c:552`) and 3007 (`compress.c:594`) holding: the bits
`Symbols.symBits` of the Oracle's tables, which are those of the Oracle's `writeSymbols`
(`writes_writeSymbols`).

The fast track (`compress.c:554-579`, 50 calls in the one block `bb2410`) and the slow version
(`compress.c:583-588`) write the same bits: both are `symBitsAt` of the group's symbols
(`group_goes`). `bb2410` is read as `fastHead`, then `itahs` of the 50 offsets (`bb2410_eq`,
by `rfl`), and `itah_run` is one `BZ_ITAH`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Tables (written)
open Bzip2.Proofs.Compress.Symbols (symBits)

/-! ## The symbols -/

/-- The table of symbol `i`'s group. -/
def symT (c : Call) (i : Nat) : Nat := c.tables.selector[i / 50]!

/-- Symbol `i`. -/
def symS (c : Call) (i : Nat) : Nat := (c.mtfv[i]!).toNat

/-- The length of symbol `i`'s code. -/
def symL (c : Call) (i : Nat) : Nat := (c.tables.len[symT c i]!)[symS c i]!

/-- Symbol `i`'s code. -/
def symC (c : Call) (i : Nat) : Nat := (c.tables.code[symT c i]!)[symS c i]!

/-- The bits of symbol `i`. -/
def symW (c : Call) (i : Nat) : List Bool := written (symL c i) (symC c i)

/-- The bits of the `n` symbols from `p` on. -/
def symBitsAt (c : Call) (p n : Nat) : List Bool := (List.range' p n).flatMap (symW c)

theorem symBitsAt_succ (c : Call) (p n : Nat) :
    symBitsAt c p (n + 1) = symW c p ++ symBitsAt c (p + 1) n := by
  simp [symBitsAt, List.range'_succ]

theorem symBitsAt_add (c : Call) (p a b : Nat) :
    symBitsAt c p (a + b) = symBitsAt c p a ++ symBitsAt c (p + a) b := by
  unfold symBitsAt
  rw [← List.flatMap_append, List.range'_append_1]

/-- What holds of symbol `i < nMTF`. -/
structure SymFacts (c : Call) (i : Nat) : Prop where
  t_lt : symT c i < c.nGroups
  s_lt : symS c i < c.alpha
  L_pos : 1 ≤ symL c i
  L_le : symL c i ≤ 17
  C_lt : symC c i < 2 ^ symL c i

theorem symFacts {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) {i : Nat}
    (hi : i < c.nMTF) : SymFacts c i := by
  have H := h.1.hyps
  have ha2 : 2 ≤ c.alpha := by unfold Call.alpha; omega
  have ha : c.alpha ≤ 258 := by have := H.nInUse_le; unfold Call.alpha; omega
  have ab := assert_bounds H.toInputs
  have ht : symT c i < c.nGroups := by
    refine ab.2.2.2.2.1 (i / 50) ?_
    unfold Call.nSelectors
    omega
  have hs : symS c i < c.alpha := H.sym_lt i hi
  have hl := ab.2.2.2.1 (symT c i) ht (symS c i) hs
  refine ⟨ht, hs, hl.1, hl.2, ?_⟩
  exact Bzip2.Proofs.Huffman.Tables.choose_code_lt c.mtfv c.alpha ha2 ha (symT c i)
    (by change symT c i < c.tables.nGroups; rw [(sizes_of_hyps H).1]; exact ht) (symS c i) hs

/-- The Oracle's symbols' bits are `symBitsAt` of all of them. -/
theorem symBits_block {E : Env} {c : Call} {st : Nat} {m1 : Mem} (h : Start E c st m1) :
    symBits (c.tables.len.toList.map Array.toList) c.tables.selector.toList
      (c.mtfv.toList.map UInt16.toNat) = symBitsAt c 0 c.nMTF := by
  have H := h.1.hyps
  have ha2 : 2 ≤ c.alpha := by unfold Call.alpha; omega
  have ha : c.alpha ≤ 258 := by have := H.nInUse_le; unfold Call.alpha; omega
  have hsz : c.tables.len.size = c.nGroups := by
    rw [← (sizes_of_hyps H).1]
    exact (Bzip2.Proofs.Huffman.Tables.choose_lengths c.mtfv c.alpha ha2 ha).1
  unfold symBits symBitsAt
  rw [List.length_map, Array.length_toList, List.range_eq_range']
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < c.nMTF := by
    have := (List.mem_range'_1.1 hi).2
    unfold Call.nMTF
    omega
  have f := symFacts h hi'
  have hmt : i < c.mtfv.size := hi'
  have e1 : c.tables.selector.toList[i / 50]! = symT c i := by
    rw [Array.getElem!_toList]
    rfl
  have htl : symT c i < c.tables.len.size := by rw [hsz]; exact f.t_lt
  have e2 : (c.tables.len.toList.map Array.toList)[symT c i]! =
      (c.tables.len[symT c i]!).toList := by
    rw [getElem!_pos _ _ (by simpa using htl), getElem!_pos c.tables.len _ htl]
    simp
  have e3 : (c.mtfv.toList.map UInt16.toNat)[i]! = symS c i := by
    unfold symS
    rw [getElem!_pos _ i (by simpa using hmt), getElem!_pos c.mtfv i hmt]
    simp
  rw [e1, e2, e3]
  exact (Bzip2.Proofs.Huffman.Tables.choose_written c.mtfv c.alpha ha2 ha (symT c i)
    (by change symT c i < c.tables.nGroups; rw [(sizes_of_hyps H).1]; exact f.t_lt)
    (symS c i) f.s_lt).symm

/-! ## One `BZ_ITAH` -/

/-- The instructions of `BZ_ITAH(nn)` (`compress.c:562-566`), then `k`. -/
def itah {α : Type} (E : Env) (arg mtfv lenp codep : Ptr) (gs : Bits 32) (nn : BitVec 32)
    (k : M α) : M α := do
  let a ← add true false gs (Bits.ofBitVec nn)
  let b := (a.signExtend 64)
  let ix ← b.index
  let p ← gep mtfv [ix * 2]
  let v ← load 16 p 2
  let w := (v.setWidth 64)
  let ix2 ← w.index
  let q ← gep lenp [ix2]
  let l ← load 8 q 1
  let l32 := (l.setWidth 32)
  let w2 := (v.setWidth 64)
  let ix3 ← w2.index
  let r ← gep codep [ix3 * 4]
  let cd ← load 32 r 4
  let _ ← E.call "bsW" [.ptr arg, .int 32 l32, .int 32 cd]
  k

/-- `BZ_ITAH` for the offsets `ns`, then `k`. -/
def itahs {α : Type} (E : Env) (arg mtfv lenp codep : Ptr) (gs : Bits 32) : List Nat → M α → M α
  | [], k => k
  | n :: ns, k =>
    itah E arg mtfv lenp codep gs (BitVec.ofNat 32 n) (itahs E arg mtfv lenp codep gs ns k)

/-- The pointers of the fast track (`compress.c:556-560`), then `k`. -/
def fastHead {α : Type} (arg : Ptr) (selCtr : Bits 32) (k : Ptr → Ptr → M α) : M α := do
  let i2411 ← gep arg [37708]
  let i2412 ← gep arg [1704]
  let i2413 := (selCtr.signExtend 64)
  let ix1 ← i2413.index
  let i2414 ← gep i2412 [ix1]
  let i2415 ← load 8 i2414 1
  let i2416 := (i2415.setWidth 64)
  let ix2 ← i2416.index
  let i2417 ← gep i2411 [ix2 * 258]
  let i2418 ← gep i2417 []
  let i2419 ← gep arg [39256]
  let i2420 ← gep arg [1704]
  let i2421 := (selCtr.signExtend 64)
  let ix3 ← i2421.index
  let i2422 ← gep i2420 [ix3]
  let i2423 ← load 8 i2422 1
  let i2424 := (i2423.setWidth 64)
  let ix4 ← i2424.index
  let i2425 ← gep i2419 [ix4 * 1032]
  let i2426 ← gep i2425 []
  k i2418 i2426

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- The fast block is its pointers, the 50 `BZ_ITAH` and the jump. -/
theorem bb2410_eq (E : Env) (arg i55 : Ptr) (x_346 x_035 i2380 x_042 x_224 x_328 : Bits 32) :
    bb2410 E arg i55 x_346 x_035 i2380 x_042 x_224 x_328 =
      fastHead arg x_042 (fun lenp codep => itahs E arg i55 lenp codep x_224 (List.range' 0 50)
        (pure (.jump (.bb3011 arg i55 x_346 x_035 i2380 x_042 x_328)))) := by
  rfl

section
variable (E : Env) (c : Call) (st : Nat) (m1 : Mem)

private abbrev S : Ptr := .mem c.sb c.so
private abbrev V : Ptr := .mem c.vb c.vo
private abbrev G : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nGroups)
private abbrev N : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors)
/-- A number as an `i32`. -/
local notation "w32 " n => Bits.ofBitVec (BitVec.ofNat 32 n)

/-- `s->len[t]`. -/
private abbrev lenRow (t : Nat) : Ptr := .mem c.sb (c.so + 37708 + 258 * t : Nat)

/-- `s->code[t]`. -/
private abbrev codeRow (t : Nat) : Ptr := .mem c.sb (c.so + 39256 + 1032 * t : Nat)

variable (hb : bsW.Spec E (E.call "bsW")) (h : Start E c st m1)

omit hb in
/-- The loads of symbol `p`: `mtfv[p]`, its length and its code. -/
private theorem loads {bits : List Bool} {last : Option Nat} {m : Mem}
    (o : Out c m1 bits last m) (h : Start E c st m1) (p : Nat) (hp : p < c.nMTF) :
    (gep (.mem c.vb c.vo) [(p : Int) * 2]).run m = .ok (.mem c.vb (c.vo + 2 * p : Nat), m) ∧
    (load 16 (.mem c.vb (c.vo + 2 * p : Nat)) 2).run m =
      .ok (Bits.ofBitVec (c.mtfv[p]!).toBitVec, m) ∧
    (gep (lenRow c (symT c p)) [(symS c p : Int)]).run m =
      .ok (.mem c.sb (c.so + 37708 + 258 * symT c p + symS c p : Nat), m) ∧
    (load 8 (.mem c.sb (c.so + 37708 + 258 * symT c p + symS c p : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 (symL c p)), m) ∧
    (gep (codeRow c (symT c p)) [(symS c p : Int) * 4]).run m =
      .ok (.mem c.sb (c.so + 39256 + 1032 * symT c p + 4 * symS c p : Nat), m) ∧
    (load 32 (.mem c.sb (c.so + 39256 + 1032 * symT c p + 4 * symS c p : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (symC c p)), m) := by
  have f := symFacts h hp
  have hg := nGroups_bounds c
  have ha : c.alpha ≤ 258 := by have := h.1.hyps.nInUse_le; unfold Call.alpha; omega
  have t6 := f.t_lt
  have s258 := f.s_lt
  have so8 := h.1.hyps.s_align
  have vo2 := h.1.hyps.v_align
  refine ⟨gepn (o.v_obj h) _ _ _ (by push_cast; ring) (by omega) (by omega),
    load_16 (o.v_obj h) _ _ _ (by omega) (by omega) (o.mtfv h hp),
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega),
    load_8 o.s_obj _ _ (by omega) ?_,
    gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega),
    load_32 o.s_obj _ _ _ (by omega) (by omega) ?_⟩
  · rw [o.s_byte h (by unfold NotWriter; omega)]
    exact h.2.len_bytes _ f.t_lt _ f.s_lt
  · rw [o.s_read h fun i _ _ => by unfold NotWriter; omega]
    exact h.2.code_words _ f.t_lt _ f.s_lt

omit hb in
/-- `s->selector[g]`, as `compress.c:552`, `558` and `585` load it. -/
private theorem loadSel {bits : List Bool} {last : Option Nat} {m : Mem}
    (o : Out c m1 bits last m) (h : Start E c st m1) (g : Nat) (hg : g < c.nSelectors) :
    (gep (.mem c.sb c.so) [1704]).run m = .ok (.mem c.sb (c.so + 1704 : Nat), m) ∧
    (gep (.mem c.sb (c.so + 1704 : Nat)) [(g : Int)]).run m =
      .ok (.mem c.sb (c.so + 1704 + g : Nat), m) ∧
    (load 8 (.mem c.sb (c.so + 1704 + g : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 (c.tables.selector[g]!)), m) := by
  have hn : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  refine ⟨gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega),
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega),
    load_8 o.s_obj _ _ (by omega) ?_⟩
  rw [o.s_byte h (by unfold NotWriter; omega)]
  exact h.2.selector_bytes g hg

include hb h

/-- **One `BZ_ITAH`** (`compress.c:562-566`): symbol `p = gs + nn`, in the table of its group. -/
private theorem itah_run {α : Type} (k : M α) (gs nn p : Nat) (hp : p < c.nMTF)
    (e : gs + nn = p) (t : Nat) (ht : symT c p = t) {m : Mem} {bits : List Bool}
    {last : Option Nat} (o : Out c m1 bits last m) (hbound : bits.length ≤ writeBound c) :
    ∃ m', (itah E (S c) (V c) (lenRow c t) (codeRow c t) (w32 gs) (BitVec.ofNat 32 nn) k).run m =
        k.run m' ∧ Out c m1 (bits ++ symW c p) (some (symL c p)) m' := by
  subst ht
  have f := symFacts h hp
  have hn := h.1.hyps.nMTF_le
  have L17 := f.L_le
  obtain ⟨g1, l1, g2, l2, g3, l3⟩ := loads E c st m1 o h p hp
  have hs : (c.mtfv[p]!).toBitVec.toNat = symS c p := rfl
  obtain ⟨m', hrun, o'⟩ := o.emit hb h (symL c p) (symC c p) f.L_pos (by omega) f.C_lt hbound
  refine ⟨m', ?_, o'⟩
  unfold itah
  simp only [run_bind, addn gs nn (by omega), e, bits_simp, idx32 p (by omega), g1, l1, idx16,
    hs, g2, l2, g3, l3, setWidth32_byte (symL c p) (by omega)]
  rw [hrun]

/-- `BZ_ITAH(j) .. BZ_ITAH(j + n - 1)`. -/
private theorem itahs_run {α : Type} (k : M α) (g : Nat) :
    ∀ n j, j + n ≤ 50 → 50 * g + j + n ≤ c.nMTF → ∀ (m : Mem) (bits : List Bool)
      (last : Option Nat), Out c m1 bits last m →
      (bits ++ symBitsAt c (50 * g + j) n).length ≤ writeBound c →
      ∃ m', (itahs E (S c) (V c) (lenRow c (c.tables.selector[g]!))
          (codeRow c (c.tables.selector[g]!)) (w32 (50 * g)) (List.range' j n) k).run m =
          k.run m' ∧
        Out c m1 (bits ++ symBitsAt c (50 * g + j) n)
          (if n = 0 then last else some (symL c (50 * g + j + n - 1))) m' := by
  intro n
  induction n with
  | zero =>
    intro j _ _ m bits last o _
    exact ⟨m, rfl, by simpa [symBitsAt] using o⟩
  | succ n ih =>
    intro j hj hp m bits last o hbound
    rw [symBitsAt_succ, ← List.append_assoc] at hbound
    have ht : symT c (50 * g + j) = c.tables.selector[g]! := by
      unfold symT
      rw [show (50 * g + j) / 50 = g by omega]
    obtain ⟨m2, r2, o2⟩ := itah_run E c st m1 hb h
      (itahs E (S c) (V c) (lenRow c (c.tables.selector[g]!))
        (codeRow c (c.tables.selector[g]!)) (w32 (50 * g)) (List.range' (j + 1) n) k)
      (50 * g) j (50 * g + j) (by omega) rfl _ ht o
      (by simp only [List.length_append] at hbound; omega)
    obtain ⟨m3, r3, o3⟩ := ih (j + 1) (by omega) (by omega) m2 _ _ o2 hbound
    refine ⟨m3, ?_, ?_⟩
    · rw [List.range'_succ]
      exact r2.trans r3
    · rw [symBitsAt_succ, ← List.append_assoc]
      have e : (if n = 0 then some (symL c (50 * g + j))
          else some (symL c (50 * g + (j + 1) + n - 1))) =
          some (symL c (50 * g + j + (n + 1) - 1)) := by
        split
        · next hn0 => subst hn0; rfl
        · rw [show 50 * g + (j + 1) + n - 1 = 50 * g + j + (n + 1) - 1 by omega]
      rw [e] at o3
      simpa [Nat.add_assoc] using o3

variable (nB : BitVec 32)

/-- The test of the loop over the groups (`compress.c:548`). -/
private def headG (g gs : Nat) : Label :=
  .bb2381 (w32 g) (w32 gs) (S c) (V c) (G c) (N c) (Bits.ofBitVec nB)

/-- The test of the slow version's loop (`compress.c:583`). -/
private def headS (g ge i : Nat) : Label :=
  .bb2978 (w32 i) (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 ge)

/-- The end of a group (`compress.c:591`). -/
private def endG (g ge : Nat) : Label :=
  .bb3011 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 ge)

/-- **The slow version** (`compress.c:583-588`), from symbol `i` to the group's last. -/
private theorem slow_goes (g ge : Nat) (hg : g < c.nSelectors) (hge : ge < c.nMTF)
    (hge' : ge ≤ 50 * g + 49) :
    ∀ n i, i + n = ge + 1 → 50 * g ≤ i → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m → (bits ++ symBitsAt c i n).length ≤ writeBound c →
      Goes E (2 * n + 1) (headS c nB g ge i) m (endG c nB g ge) fun m' =>
        Out c m1 (bits ++ symBitsAt c i n)
          (if n = 0 then last else some (symL c (i + n - 1))) m' := by
  have hn := h.1.hyps.nMTF_le
  have hns : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  intro n
  induction n with
  | zero =>
    intro i hi _ m bits last o _
    refine Goes.block (l' := endG c nB g ge) (m' := m) ?_
      (Goes.done (by simpa [symBitsAt] using o))
    simp only [step, headS, endG, bb2978, run_bind,
      br_sle i ge (by omega) (by omega), show ¬ i ≤ ge by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro i hi hgi m bits last o hbound
    have hp : i < c.nMTF := by omega
    have f := symFacts h hp
    have L17 := f.L_le
    have t6 := f.t_lt
    have hg6 := nGroups_bounds c
    rw [symBitsAt_succ, ← List.append_assoc] at hbound
    have ht : c.tables.selector[g]! = symT c i := by
      unfold symT
      rw [show i / 50 = g by omega]
    have b1 : (step E (headS c nB g ge i)).run m = .ok (.jump
        (.bb2980 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 ge) (w32 i)), m) := by
      simp only [step, headS, bb2978, run_bind,
        br_sle i ge (by omega) (by omega), show i ≤ ge by omega, decide_true, ↓reduceIte,
        run_pure]
    obtain ⟨g1, l1, g2, l2, g3, l3⟩ := loads E c st m1 o h i hp
    obtain ⟨s1, s2, s3⟩ := loadSel E c st m1 o h g hg
    rw [ht] at s3
    have r1 : (gep (.mem c.sb c.so) [37708]).run m = .ok (.mem c.sb (c.so + 37708 : Nat), m) :=
      gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
    have r2 : (gep (.mem c.sb (c.so + 37708 : Nat)) [(symT c i : Int) * 258]).run m =
        .ok (lenRow c (symT c i), m) :=
      gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega)
    have r3 : (gep (.mem c.sb c.so) [39256]).run m = .ok (.mem c.sb (c.so + 39256 : Nat), m) :=
      gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
    have r4 : (gep (.mem c.sb (c.so + 39256 : Nat)) [(symT c i : Int) * 1032]).run m =
        .ok (codeRow c (symT c i), m) :=
      gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega)
    have hs : (c.mtfv[i]!).toBitVec.toNat = symS c i := rfl
    obtain ⟨m', hrun, o'⟩ := o.emit hb h (symL c i) (symC c i) f.L_pos (by omega) f.C_lt
      (by simp only [List.length_append] at hbound; omega)
    have b2 : (step E (.bb2980 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 ge)
        (w32 i))).run m = .ok (.jump (headS c nB g ge (i + 1)), m') := by
      simp only [step, bb2980, run_bind, r1, s1, bits_simp, idx32 g (by omega), s2, s3,
        idx8 (symT c i) (by omega), r2, idx32 i (by omega), g1, l1, idx16, hs, g2, l2,
        setWidth32_byte (symL c i) (by omega), r3, r4, g3, l3]
      rw [hrun]
      simp only [bits_simp, run_pure, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        addn i 1 (by omega)]
      rfl
    have rest := ih (i + 1) (by omega) (by omega) m' _ _ o' hbound
    have e : (if n = 0 then some (symL c i) else some (symL c (i + 1 + n - 1))) =
        some (symL c (i + (n + 1) - 1)) := by
      split
      · next hn0 => subst hn0; rfl
      · rw [show i + 1 + n - 1 = i + (n + 1) - 1 by omega]
    rw [e, List.append_assoc, show written (symL c i) (symC c i) = symW c i from rfl,
      ← symBitsAt_succ] at rest
    exact (Goes.block b1 (Goes.block b2 rest)).mono (by omega)

set_option maxRecDepth 100000 in
/-- **One group** (`compress.c:549-592`), by the fast track or the slow version: it writes the
group's symbols, from `50 * g` to `ge`. -/
private theorem group_goes (g : Nat) (hg : g < c.nSelectors) (m : Mem) (bits : List Bool)
    (last : Option Nat) (o : Out c m1 bits last m) (ge : Nat)
    (hge : ge = min (50 * g + 49) (c.nMTF - 1))
    (hbound : (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g)).length ≤ writeBound c) :
    Goes E 120 (headG c nB g (50 * g)) m (headG c nB (g + 1) (ge + 1)) fun m' =>
      Out c m1 (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g)) (some (symL c ge)) m' := by
  have hn := h.1.hyps.nMTF_le
  have hns : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  have hsel : 50 * g < c.nMTF := by unfold Call.nSelectors at hg; omega
  have hg6 := nGroups_bounds c
  have ht : c.tables.selector[g]! < c.nGroups :=
    (assert_bounds h.1.hyps.toInputs).2.2.2.2.1 g hg
  have hge1 : ge < c.nMTF := by omega
  have hge2 : ge ≤ 50 * g + 49 := by omega
  have hge3 : 50 * g ≤ ge := by omega
  have g6 : (gep (.mem c.sb c.so) [668]).run m = .ok (.mem c.sb (c.so + 668 : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  have b1 : (step E (headG c nB g (50 * g))).run m = .ok (.jump
      (.bb2386 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 (50 * g))), m) := by
    simp only [step, headG, bb2381, run_bind, g6, o.nMTF h,
      br_sle c.nMTF (50 * g) (by omega) (by omega), show ¬ c.nMTF ≤ 50 * g by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  have a1 : (add true false (w32 (50 * g)) (Bits.ofBitVec (50 : BitVec 32))).run m =
      .ok ((w32 (50 * g + 50)), m) := addn (50 * g) 50 (by omega) m
  have a2 : (sub true false (w32 (50 * g + 50)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok ((w32 (50 * g + 49)), m) := by
    have e1 : BitVec.ssubOverflow (BitVec.ofNat 32 (50 * g + 50)) 1 = false := by
      rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 _ (by omega),
        show (1 : BitVec 32).toInt = 1 from rfl]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    have e2 : BitVec.ofNat 32 (50 * g + 50) - 1 = BitVec.ofNat 32 (50 * g + 49) := by
      apply BitVec.eq_of_toNat_eq
      simp
      omega
    rw [run_sub_nsw (by rw [e1]; decide), e2]
  -- the block that tests the group's number against `nGroups`
  have mid : Goes E 4 (headG c nB g (50 * g)) m
      (.bb2396 (w32 ge) (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 (50 * g)))
      fun m' => m' = m := by
    by_cases hlast : c.nMTF ≤ 50 * g + 49
    · have b2 : (step E (.bb2386 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
          (w32 (50 * g)))).run m = .ok (.jump (.bb2392 (S c) (V c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 g) (w32 (50 * g))), m) := by
        simp only [step, bb2386, run_bind, a1, a2, g6, o.nMTF h,
          Bits.sle_ofBitVec, Bits.run_branch,
          bsW.sle_ofNat32 c.nMTF (50 * g + 49) (by omega) (by omega), hlast, decide_true,
            ↓reduceIte,
          run_pure]
      have a3 : (sub true false (w32 c.nMTF) (Bits.ofBitVec (1 : BitVec 32))).run m =
          .ok ((w32 ge), m) := by
        have e1 : BitVec.ssubOverflow (BitVec.ofNat 32 c.nMTF) 1 = false := by
          rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 _ (by omega),
            show (1 : BitVec 32).toInt = 1 from rfl]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          omega
        have e2 : BitVec.ofNat 32 c.nMTF - 1 = BitVec.ofNat 32 ge := by
          apply BitVec.eq_of_toNat_eq
          simp
          omega
        rw [run_sub_nsw (by rw [e1]; decide), e2]
      have b3 : (step E (.bb2392 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
          (w32 (50 * g)))).run m = .ok (.jump (.bb2396 (w32 ge) (S c) (V c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 g) (w32 (50 * g))), m) := by
        simp only [step, bb2392, run_bind, g6, o.nMTF h, a3, run_pure, bits_simp]
      exact (Goes.block b1 (Goes.block b2 (Goes.block b3 (Goes.done (K := 0) (P := fun m' => m' =
        m) rfl)))).mono
        (show 0 + 1 + 1 + 1 ≤ 4 by omega)
    · have e : ge = 50 * g + 49 := by omega
      have b2 : (step E (.bb2386 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
          (w32 (50 * g)))).run m = .ok (.jump (.bb2396 (w32 ge) (S c) (V c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 g) (w32 (50 * g))), m) := by
        simp only [step, bb2386, run_bind, a1, a2, g6, o.nMTF h,
          bits_simp, Bits.sle_ofBitVec, Bits.run_branch,
          bsW.sle_ofNat32 c.nMTF (50 * g + 49) (by omega) (by omega), hlast, decide_false,
          Bool.false_eq_true, ↓reduceIte, run_pure, e]
      exact (Goes.block b1 (Goes.block b2 (Goes.done (K := 0) (P := fun m' => m' = m) rfl))).mono
        (show 0 + 1 + 1 ≤ 4 by omega)
  obtain ⟨s1, s2, s3⟩ := loadSel E c st m1 o h g hg
  -- `compress.c:552`: the check 3006 holds
  have b4 : (step E (.bb2396 (w32 ge) (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
      (w32 (50 * g)))).run m = .ok (.jump (.bb2404 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB)
        (w32 g) (w32 (50 * g)) (w32 ge)), m) := by
    simp only [step, bb2396, run_bind, s1, bits_simp, idx32 g (by omega), s2, s3,
      setWidth32_byte (c.tables.selector[g]!) (by omega), Bits.slt_ofBitVec, Bits.run_branch,
      slt_ofNat32 (c.tables.selector[g]!) c.nGroups (by omega) (by omega), ht, decide_true,
      ↓reduceIte]
    rfl
  have goal_end : ∀ m2, Out c m1 (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g))
      (some (symL c ge)) m2 → Goes E 1 (endG c nB g ge) m2 (headG c nB (g + 1) (ge + 1))
        fun m' => Out c m1 (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g))
          (some (symL c ge)) m' := by
    intro m2 o2
    refine Goes.block (l' := headG c nB (g + 1) (ge + 1)) (m' := m2) ?_ (Goes.done o2)
    simp only [step, endG, headG, bb3011, run_bind, run_pure, bits_simp,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn ge 1 (by omega),
      addn g 1 (by omega)]
  have hcount : ge + 1 - 50 * g ≠ 0 := by omega
  have hlastsym : 50 * g + (ge + 1 - 50 * g) - 1 = ge := by omega
  -- the slow version
  have slow : ∀ m0, m0 = m →
      (step E (.bb2977 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 (50 * g))
        (w32 ge))).run m0 = .ok (.jump (headS c nB g ge (50 * g)), m0) ∧
      Goes E 102 (headS c nB g ge (50 * g)) m0 (headG c nB (g + 1) (ge + 1)) fun m' =>
        Out c m1 (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g)) (some (symL c ge)) m' := by
    intro m0 e0
    subst e0
    refine ⟨?_, ?_⟩
    · simp only [step, headS, bb2977, run_pure, bits_simp]
    have r := slow_goes E c st m1 hb h nB g ge hg hge1 hge2 (ge + 1 - 50 * g) (50 * g)
      (by omega) le_rfl m0 bits last o hbound
    rw [ite_eq_right hcount, hlastsym] at r
    exact (Goes.trans r goal_end).mono (by omega)
  have rest : Goes E 115 (.bb2404 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
      (w32 (50 * g)) (w32 ge)) m (headG c nB (g + 1) (ge + 1)) fun m' =>
        Out c m1 (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g)) (some (symL c ge)) m' := by
    have eqG : BitVec.ofNat 32 c.nGroups = 6 ↔ c.nGroups = 6 := by
      have : c.nGroups = 2 ∨ c.nGroups = 3 ∨ c.nGroups = 4 ∨ c.nGroups = 5 ∨ c.nGroups = 6 := by
        omega
      rcases this with e | e | e | e | e <;> rw [e] <;> decide
    by_cases h6 : c.nGroups = 6
    · have b5 : (step E (.bb2404 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
          (w32 (50 * g)) (w32 ge))).run m = .ok (.jump (.bb2406 (S c) (V c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 g) (w32 (50 * g)) (w32 ge)), m) := by
        simp only [step, bb2404, run_bind, Bits.eq_ofBitVec, Bits.run_branch,
          show (BitVec.ofNat 32 c.nGroups == 6) = true by rw [beq_iff_eq]; exact eqG.2 h6,
          ↓reduceIte, run_pure]
      have a4 : (sub true false (w32 ge) (w32 (50 * g))).run m =
          .ok ((w32 (ge - 50 * g)), m) := by
        have e1 : BitVec.ssubOverflow (BitVec.ofNat 32 ge) (BitVec.ofNat 32 (50 * g)) = false := by
          rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 _ (by omega),
            bsW.toInt_ofNat32 _ (by omega)]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          omega
        have e2 : BitVec.ofNat 32 ge - BitVec.ofNat 32 (50 * g) =
            BitVec.ofNat 32 (ge - 50 * g) := by
          apply BitVec.eq_of_toNat_eq
          simp
          omega
        rw [run_sub_nsw (by rw [e1]; decide), e2]
      have eq50 : ((50 : BitVec 32) == BitVec.ofNat 32 (ge - 50 * g + 1)) =
          decide (ge = 50 * g + 49) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro e
          have := congrArg BitVec.toNat e
          simp at this
          omega
        · intro e
          rw [e, show 50 * g + 49 - 50 * g + 1 = 50 by omega]
          rfl
      have b6 : (step E (.bb2406 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
          (w32 (50 * g)) (w32 ge))).run m = .ok (.jump
            (if ge = 50 * g + 49 then
              .bb2410 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 (50 * g)) (w32 ge)
            else .bb2977 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g) (w32 (50 * g))
              (w32 ge)), m) := by
        simp only [step, bb2406, run_bind, a4, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          addn (ge - 50 * g) 1 (by omega), Bits.eq_ofBitVec, Bits.run_branch, eq50]
        by_cases e : ge = 50 * g + 49 <;> simp [e] <;> rfl
      by_cases hfull : ge = 50 * g + 49
      · rw [ite_eq_left hfull] at b6
        -- the fast track
        have hfifty : ge + 1 - 50 * g = 50 := by omega
        have t6 : c.tables.selector[g]! < 6 := by omega
        obtain ⟨m2, run2, o2⟩ := itahs_run E c st m1 hb h
          (pure (.jump (endG c nB g ge)) : M (Step Label Unit)) g 50 0 (by omega) (by omega)
          m bits last o (by rw [hfifty] at hbound; exact hbound)
        have b7 : (step E (.bb2410 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
            (w32 (50 * g)) (w32 ge))).run m = .ok (.jump (endG c nB g ge), m2) := by
          have r1 : (gep (.mem c.sb c.so) [37708]).run m =
              .ok (.mem c.sb (c.so + 37708 : Nat), m) :=
            gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
          have r2 : (gep (.mem c.sb (c.so + 37708 : Nat))
              [(c.tables.selector[g]! : Int) * 258]).run m =
              .ok (lenRow c (c.tables.selector[g]!), m) :=
            gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega)
          have r2' : (gep (lenRow c (c.tables.selector[g]!)) []).run m =
              .ok (lenRow c (c.tables.selector[g]!), m) :=
            gep0 o.s_obj _ (by omega) (by omega)
          have r3 : (gep (.mem c.sb c.so) [39256]).run m =
              .ok (.mem c.sb (c.so + 39256 : Nat), m) :=
            gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
          have r4 : (gep (.mem c.sb (c.so + 39256 : Nat))
              [(c.tables.selector[g]! : Int) * 1032]).run m =
              .ok (codeRow c (c.tables.selector[g]!), m) :=
            gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega)
          have r4' : (gep (codeRow c (c.tables.selector[g]!)) []).run m =
              .ok (codeRow c (c.tables.selector[g]!), m) :=
            gep0 o.s_obj _ (by omega) (by omega)
          change (bb2410 E _ _ _ _ _ _ _ _).run m = _
          rw [bb2410_eq]
          unfold fastHead
          simp only [run_bind, r1, s1, bits_simp, idx32 g (by omega), s2, s3,
            idx8 (c.tables.selector[g]!) (by omega), r2, r2', r3, r4, r4']
          exact run2
        rw [show 50 * g + 0 = 50 * g by omega, ite_eq_right (by omega),
          show 50 * g + 50 - 1 = ge by omega] at o2
        have o3 : Out c m1 (bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g))
            (some (symL c ge)) m2 := by
          rw [hfifty]; exact o2
        exact (Goes.block b5 (Goes.block b6 (Goes.block b7 (goal_end m2 o3)))).mono (by omega)
      · rw [ite_eq_right hfull] at b6
        obtain ⟨b7, r⟩ := slow m rfl
        exact (Goes.block b5 (Goes.block b6 (Goes.block b7 r))).mono (by omega)
    · have b5 : (step E (.bb2404 (S c) (V c) (G c) (N c) (Bits.ofBitVec nB) (w32 g)
          (w32 (50 * g)) (w32 ge))).run m = .ok (.jump (.bb2977 (S c) (V c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 g) (w32 (50 * g)) (w32 ge)), m) := by
        have : (BitVec.ofNat 32 c.nGroups == 6) = false := by
          rw [beq_eq_false_iff_ne]; exact fun e => h6 (eqG.1 e)
        simp only [step, bb2404, run_bind, Bits.eq_ofBitVec, Bits.run_branch, this,
          Bool.false_eq_true, ↓reduceIte, run_pure]
      obtain ⟨b7, r⟩ := slow m rfl
      exact (Goes.block b5 (Goes.block b7 r)).mono (by omega)
  obtain ⟨k, hk, m2, r, e⟩ := mid
  subst e
  have t := Goes.block b4 rest
  obtain ⟨k', hk', m3, r', o3⟩ := t
  exact ⟨k + k', by omega, m3, r.trans r', o3⟩

/-- **The loop over the groups** (`compress.c:548-593`), from group `g` on, and the check 3007
(`compress.c:594`). -/
private theorem groups_goes :
    ∀ n g, g + n = c.nSelectors → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m →
      (c.nMTF ≤ 50 * g → last = some (symL c (c.nMTF - 1))) →
      (bits ++ symBitsAt c (min (50 * g) c.nMTF) (c.nMTF - min (50 * g) c.nMTF)).length ≤
        writeBound c →
      Goes E (120 * n + 3) (headG c nB g (min (50 * g) c.nMTF)) m returnCut fun m' =>
        Out c m1 (bits ++ symBitsAt c (min (50 * g) c.nMTF) (c.nMTF - min (50 * g) c.nMTF))
          (some (symL c (c.nMTF - 1))) m' := by
  have hn := h.1.hyps.nMTF_le
  have hns : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  intro n
  induction n with
  | zero =>
    intro g hg m bits last o hlast _
    have e : g = c.nSelectors := by omega
    have hge : c.nMTF ≤ 50 * g := by rw [e]; unfold Call.nSelectors; omega
    have hmin : min (50 * g) c.nMTF = c.nMTF := by omega
    rw [hmin, Nat.sub_self]
    have g6 : (gep (.mem c.sb c.so) [668]).run m = .ok (.mem c.sb (c.so + 668 : Nat), m) :=
      gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
    have b1 : (step E (headG c nB g c.nMTF)).run m = .ok (.jump
        (.bb3014 (S c) (N c) (Bits.ofBitVec nB) (w32 g)), m) := by
      simp only [step, headG, bb2381, run_bind, g6, o.nMTF h,
        br_sle c.nMTF c.nMTF (by omega) (by omega), le_refl, decide_true, ↓reduceIte, run_pure]
    have b2 : (step E (.bb3014 (S c) (N c) (Bits.ofBitVec nB) (w32 g))).run m =
        .ok (.jump (.bb3017 (S c) (Bits.ofBitVec nB)), m) := by
      simp only [step, bb3014, run_bind, Bits.eq_ofBitVec, Bits.run_branch, e, beq_self_eq_true,
        ↓reduceIte, run_pure]
    have g7 : (gep (.mem c.sb c.so) [656]).run m = .ok (.mem c.sb (c.so + 656 : Nat), m) :=
      gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
    have b3 : (step E (.bb3017 (S c) (Bits.ofBitVec nB))).run m = .ok (.jump returnCut, m) := by
      have e : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
        have := h.1.hyps.verbosity_lt
        rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]
        exact decide_eq_false (by omega)
      simp only [step, returnCut, bb3017, run_bind, g7, o.verbosity h, Bits.sle_ofBitVec, e,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [hlast hge] at o
    exact Goes.block b1 (Goes.block b2 (Goes.block b3
      (Goes.done (by simpa [symBitsAt] using o))))
  | succ n ih =>
    intro g hg m bits last o _ hbound
    have hlt : g < c.nSelectors := by omega
    have h50 : 50 * g < c.nMTF := by unfold Call.nSelectors at hlt; omega
    have hmin : min (50 * g) c.nMTF = 50 * g := by omega
    rw [hmin] at hbound ⊢
    set ge := min (50 * g + 49) (c.nMTF - 1) with hge
    have hnext : min (50 * (g + 1)) c.nMTF = ge + 1 := by omega
    have hsplit : symBitsAt c (50 * g) (c.nMTF - 50 * g) =
        symBitsAt c (50 * g) (ge + 1 - 50 * g) ++ symBitsAt c (ge + 1) (c.nMTF - (ge + 1)) := by
      have := symBitsAt_add c (50 * g) (ge + 1 - 50 * g) (c.nMTF - (ge + 1))
      rw [show ge + 1 - 50 * g + (c.nMTF - (ge + 1)) = c.nMTF - 50 * g by omega,
        show 50 * g + (ge + 1 - 50 * g) = ge + 1 by omega] at this
      exact this
    rw [hsplit, ← List.append_assoc] at hbound
    rw [hsplit, ← List.append_assoc]
    have r1 := group_goes E c st m1 hb h nB g hlt m bits last o ge hge
      (by simp only [List.length_append] at hbound ⊢; omega)
    have r2 := Goes.trans r1 (Q := fun m' => Out c m1
        ((bits ++ symBitsAt c (50 * g) (ge + 1 - 50 * g)) ++
          symBitsAt c (ge + 1) (c.nMTF - (ge + 1))) (some (symL c (c.nMTF - 1))) m')
      (l2 := returnCut) (K2 := 120 * n + 3) (fun m2 o2 => by
        have r := ih (g + 1) (by omega) m2 _ _ o2 (fun hle => by
          rw [show ge = c.nMTF - 1 by omega]) (by
          rw [hnext]; exact hbound)
        rw [hnext] at r
        exact r)
    exact r2.mono (by omega)

omit nB in
/-- **The symbols** (`compress.c:545-597`): from `compress.c:545` (`bb2378`) the run writes
`symBits` through `bsW.Spec`, the last call being of the width of the last symbol's code, and
reaches the return. -/
theorem sym_goes (m : Mem) (bits : List Bool) (last : Option Nat) (o : Out c m1 bits last m)
    (hbound : (bits ++ symBits (c.tables.len.toList.map Array.toList) c.tables.selector.toList
      (c.mtfv.toList.map UInt16.toNat)).length ≤ writeBound c) :
    Goes E 2200000 (.bb2378 (S c) (V c) (G c) (N c)) m returnCut fun m' =>
      Out c m1 (bits ++ symBits (c.tables.len.toList.map Array.toList) c.tables.selector.toList
        (c.mtfv.toList.map UInt16.toNat)) (some (symL c (c.nMTF - 1))) m' := by
  have hns : c.nSelectors ≤ 18002 := (assert_bounds h.1.hyps.toInputs).2.2.1.2
  have hpos := h.1.hyps.nMTF_pos
  rw [symBits_block h] at hbound ⊢
  obtain ⟨x, lx⟩ := o.numZ
  have g : (gep (.mem c.sb c.so) [116]).run m = .ok (.mem c.sb (c.so + 116 : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  have b1 : (step E (.bb2378 (S c) (V c) (G c) (N c))).run m =
      .ok (.jump (headG c x 0 0), m) := by
    simp only [step, bb2378, headG, run_bind, run_pure, g, lx]
    rfl
  have r := groups_goes E c st m1 hb h x c.nSelectors 0 (by omega) m bits last o
    (fun hle => by omega)
    (by simpa using hbound)
  have e : min (50 * 0) c.nMTF = 0 := by omega
  rw [e, Nat.sub_zero] at r
  exact (Goes.block b1 r).mono (by omega)

end

end Bzip2.Bridge.Fn.sendMTFValues

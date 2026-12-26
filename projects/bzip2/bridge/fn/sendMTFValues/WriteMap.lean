import fn.sendMTFValues.WriteBase
import Bzip2.Proofs.Compress.Map

/-!
# `sendMTFValues`: the symbol map (`compress.c:494-515`)

* `inUse16_goes`: `compress.c:497-501` fill `inUse16`;
* `map_goes`: `compress.c:504-511` write the 16 group flags and the 16 flags of each used group,
  one `bsW` each: the bits `Bzip2.Proofs.Compress.Map.mapBits` of `inUse`, which are those of the
  Oracle's `writeMap` (`writes_writeMap`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Tables (written)

/-- Whether group `i` has a byte in use (`compress.c:498-500`). -/
def used16 (c : Call) (i : Nat) : Bool := (List.range 16).any fun j => c.inUse (i * 16 + j)

/-- `s->inUse` as the Oracle takes it. -/
def inUseArr (c : Call) : Array Bool := (Array.range 256).map c.inUse

theorem inUseArr_get (c : Call) (k : Nat) (hk : k < 256) : (inUseArr c)[k]! = c.inUse k := by
  rw [getElem!_pos _ k (by simpa [inUseArr] using hk)]
  simp [inUseArr]

private theorem written_one (b : Bool) : written 1 (if b then 1 else 0) = [b] := by
  cases b <;> rfl

/-- The bits of the 16 flags of group `i` (`compress.c:509-511`). -/
def groupFlags (c : Call) (i : Nat) : List Bool :=
  (List.range 16).map fun j => c.inUse (i * 16 + j)

/-- The bits of the map. -/
def mapBits (c : Call) : List Bool :=
  (List.range 16).map (used16 c) ++
    (List.range 16).flatMap fun i => if used16 c i then groupFlags c i else []

private theorem any_range_congr {p q : Nat → Bool} (h : ∀ j < 16, p j = q j) :
    (List.range 16).any p = (List.range 16).any q := by
  have e : ∀ l : List Nat, (∀ j ∈ l, p j = q j) → l.any p = l.any q := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      simp only [List.any_cons, hl a (by simp), ih fun j hj => hl j (by simp [hj])]
  exact e _ fun j hj => h j (List.mem_range.1 hj)

theorem mapBits_eq (c : Call) :
    Bzip2.Proofs.Compress.Map.mapBits (inUseArr c) = mapBits c := by
  have hg : ∀ i < 16, Bzip2.Proofs.Compress.Map.groupUsed (inUseArr c) i = used16 c i :=
    fun i hi => any_range_congr fun j hj => inUseArr_get c _ (by omega)
  unfold Bzip2.Proofs.Compress.Map.mapBits mapBits
  congr 1
  · exact List.map_congr_left fun i hi => hg i (List.mem_range.1 hi)
  · refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    rw [hg i hi', groupFlags]
    congr 1
    exact List.map_congr_left fun j hj =>
      inUseArr_get c _ (by have := List.mem_range.1 hj; omega)

theorem length_mapBits_le (c : Call) : (mapBits c).length ≤ 272 := by
  have h : ∀ l : List Nat,
      (l.flatMap fun i => if used16 c i then groupFlags c i else []).length ≤ 16 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have : (if used16 c a then groupFlags c a else []).length ≤ 16 := by
        split <;> simp [groupFlags]
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have := h (List.range 16)
  simp only [mapBits, List.length_append, List.length_map, List.length_range] at *
  omega

private theorem mul16 (i : Nat) (h : i < 16) (m : Mem) :
    (mul true false (Bits.ofBitVec (BitVec.ofNat 32 i))
      (Bits.ofBitVec (16 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (i * 16)), m) := by
  have h1 : BitVec.smulOverflow (BitVec.ofNat 32 i) 16 = false := by
    interval_cases i <;> decide
  have h2 : BitVec.ofNat 32 i * 16 = BitVec.ofNat 32 (i * 16) := by
    interval_cases i <;> decide
  rw [run_mul (by intro _; rw [h1]; decide) (by simp), h2]

private theorem ne00 : ((0 : BitVec 8) != 0) = false := rfl

private theorem ne10 : ((1 : BitVec 8) != 0) = true := rfl

section
variable (E : Env) (c : Call) (st : Nat)

private abbrev S : Ptr := .mem c.sb c.so
private abbrev I : Ptr := .mem (st + 3 : Nat) 0
private abbrev V : Ptr := .mem c.vb c.vo
private abbrev A : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.alpha)
private abbrev G : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nGroups)
private abbrev N : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors)
/-- A number as an `i32`. -/
local notation "w32 " n => Bits.ofBitVec (BitVec.ofNat 32 n)

/-- `compress.c:496`, the test of the outer loop at `i`. -/
private def head16 (i : Nat) : Label :=
  .bb2218 (w32 i) (S c) (I st) (V c) (A c) (G c) (N c)

/-- `compress.c:498`, the test of the inner loop at `i`, `j`. -/
private def in16 (i j : Nat) : Label :=
  .bb2223 (w32 j) (S c) (I st) (V c) (A c) (G c) (N c) (w32 i)

/-- What the inner loop reads. -/
private structure Reads16 (m : Mem) : Prop where
  s_obj : Obj8 m c.sb (c.so + 55768)
  i_obj : Obj8 m (st + 3) 16
  inUse : ∀ k < 256, (bytesOf m c.sb)[c.so + 128 + k]! = .val (if c.inUse k then 1 else 0)

private theorem Reads16.after {m m' : Mem} {i : Nat} (h : Reads16 c st m) (hs : c.sb < st)
    (u : Unchanged (fun b k => b = st + 3 ∧ k = i) m m') : Reads16 c st m' where
  s_obj := u.obj8 h.s_obj
  i_obj := u.obj8 h.i_obj
  inUse k hk := by
    rw [u.byte h.s_obj.lt (by omega)]
    exact h.inUse k hk

private theorem inner16 (hs : c.sb < st) (i : Nat) (hi : i < 16) :
    ∀ n j, j + n = 16 → ∀ m : Mem, Reads16 c st m →
      (bytesOf m (st + 3))[i]! =
        .val (if (List.range j).any (fun k => c.inUse (i * 16 + k)) then 1 else 0) →
      Goes E (4 * n + 2) (in16 c st i j) m (head16 c st (i + 1)) fun m' =>
        Unchanged (fun b k => b = st + 3 ∧ k = i) m m' ∧
        (bytesOf m' (st + 3))[i]! = .val (if used16 c i then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro j hj m _ hb
    have e : j = 16 := by omega
    subst e
    refine Goes.block (l' := .bb2240 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i)) (m' := m) ?_
      (Goes.block (l' := head16 c st (i + 1)) (m' := m) ?_
        (Goes.done ⟨Unchanged.refl _ _, hb⟩))
    · simp only [step, in16, bb2223, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt 16 16 (by omega) (by omega), Nat.lt_irrefl, decide_false, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · simp only [step, head16, bb2240, run_bind, run_pure, bits_simp,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn i 1 (by omega)]
  | succ n ih =>
    intro j hj m hm hb
    have hjlt : j < 16 := by omega
    have hany : (List.range (j + 1)).any (fun k => c.inUse (i * 16 + k)) =
        ((List.range j).any (fun k => c.inUse (i * 16 + k)) || c.inUse (i * 16 + j)) := by
      simp [List.range_succ]
    have hk : i * 16 + j < 256 := by omega
    have g1 : (gep (.mem c.sb c.so) [128]).run m = .ok (.mem c.sb (c.so + 128 : Nat), m) :=
      gepn hm.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
    have g2 : (gep (.mem c.sb (c.so + 128 : Nat)) [((i * 16 + j : Nat) : Int)]).run m =
        .ok (.mem c.sb (c.so + 128 + (i * 16 + j) : Nat), m) :=
      gepn hm.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega)
    have l1 : (load 8 (.mem c.sb (c.so + 128 + (i * 16 + j) : Nat)) 1).run m =
        .ok (Bits.ofBitVec (if c.inUse (i * 16 + j) then (1 : BitVec 8) else 0), m) :=
      load_8 hm.s_obj _ _ (by omega) (hm.inUse _ hk)
    have b1 : (step E (in16 c st i j)).run m = .ok (.jump
        (.bb2225 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j)), m) := by
      simp only [step, in16, bb2223, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt j 16 (by omega) (by omega), hjlt, decide_true, ↓reduceIte, run_pure]
    have next : ∀ m' : Mem, (step E
        (.bb2237 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j))).run m' =
          .ok (.jump (in16 c st i (j + 1)), m') := by
      intro m'
      simp only [step, in16, bb2237, run_bind, run_pure, bits_simp,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn j 1 (by omega)]
    cases hu : c.inUse (i * 16 + j) with
    | false =>
      rw [hu] at l1
      simp only [Bool.false_eq_true, ↓reduceIte] at l1
      have b2 : (step E (.bb2225 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j))).run m =
          .ok (.jump (.bb2237 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j)), m) := by
        simp only [step, bb2225, run_bind, g1, mul16 i hi, addn (i * 16) j (by omega),
          bits_simp, idx32 (i * 16 + j) (by omega), g2, l1, Bits.run_branch, ne00,
            Bool.false_eq_true,
          ↓reduceIte, run_pure]
      refine (Goes.block b1 (Goes.block b2 (Goes.block (next m)
        (ih (j + 1) (by omega) m hm ?_)))).mono (by omega)
      rw [hb, hany, hu, Bool.or_false]
    | true =>
      rw [hu] at l1
      simp only [↓reduceIte] at l1
      have b2 : (step E (.bb2225 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j))).run m =
          .ok (.jump (.bb2233 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j)), m) := by
        simp only [step, bb2225, run_bind, g1, mul16 i hi, addn (i * 16) j (by omega),
          bits_simp, idx32 (i * 16 + j) (by omega), g2, l1, Bits.run_branch, ne10, ↓reduceIte,
            run_pure]
      obtain ⟨m1, s1, u1, v1⟩ := store_8 hm.i_obj i (1 : BitVec 8) (by omega)
      have g3 : (gep (.mem (st + 3 : Nat) 0) [(i : Int)]).run m =
          .ok (.mem (st + 3) (i : Nat), m) :=
        gepn hm.i_obj 0 i _ (by simp) (by omega) (by omega)
      have b3 : (step E (.bb2233 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j))).run m =
          .ok (.jump (.bb2237 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i) (w32 j)), m1) := by
        simp only [step, bb2233, run_bind, bits_simp, idx32 i (by omega), g3, s1, run_pure]
      have r := ih (j + 1) (by omega) m1 (hm.after c st hs u1)
        (by rw [v1, hany, hu, Bool.or_true]; rfl)
      refine (Goes.block b1 (Goes.block b2 (Goes.block b3 (Goes.block (next m1) ?_)))).mono
        (show 4 * n + 2 + 1 + 1 + 1 + 1 ≤ 4 * (n + 1) + 2 by omega)
      obtain ⟨k, hk', m2, r', u2, f⟩ := r
      exact ⟨k, hk', m2, r', u1.trans u2, f⟩

private theorem outer16 (hs : c.sb < st) :
    ∀ n i, i + n = 16 → ∀ m : Mem, Reads16 c st m →
      (∀ k < i, (bytesOf m (st + 3))[k]! = .val (if used16 c k then 1 else 0)) →
      Goes E (68 * n + 1) (head16 c st i) m
        (.bb2242 (S c) (I st) (V c) (A c) (G c) (N c)) fun m' =>
        Unchanged (fun b _ => b = st + 3) m m' ∧
        ∀ k < 16, (bytesOf m' (st + 3))[k]! = .val (if used16 c k then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro i hi m _ hf
    have e : i = 16 := by omega
    subst e
    refine Goes.block (l' := .bb2242 (S c) (I st) (V c) (A c) (G c) (N c)) (m' := m) ?_
      (Goes.done ⟨Unchanged.refl _ _, hf⟩)
    simp only [step, head16, bb2218, run_bind,
      show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
      br_slt 16 16 (by omega) (by omega), Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  | succ n ih =>
    intro i hi m hm hf
    have hlt : i < 16 := by omega
    have b1 : (step E (head16 c st i)).run m =
        .ok (.jump (.bb2220 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i)), m) := by
      simp only [step, head16, bb2218, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt i 16 (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
    obtain ⟨m1, s1, u1, v1⟩ := store_8 hm.i_obj i (0 : BitVec 8) (by omega)
    have g3 : (gep (.mem (st + 3 : Nat) 0) [(i : Int)]).run m =
        .ok (.mem (st + 3) (i : Nat), m) :=
      gepn hm.i_obj 0 i _ (by simp) (by omega) (by omega)
    have b2 : (step E (.bb2220 (S c) (I st) (V c) (A c) (G c) (N c) (w32 i))).run m =
        .ok (.jump (in16 c st i 0), m1) := by
      simp only [step, bb2220, in16, run_bind, bits_simp, idx32 i (by omega), g3, s1, run_pure]
      rfl
    obtain ⟨k1, hk1, m2, r1, u2, v2⟩ := inner16 E c st hs i hlt 16 0 rfl m1
      (hm.after c st hs u1) (by rw [v1]; rfl)
    have u12 := u1.trans u2
    have hm2 : Reads16 c st m2 := hm.after c st hs u12
    obtain ⟨k2, hk2, m3, r2, u3, f⟩ := ih (i + 1) (by omega) m2 hm2 (by
      intro k hk
      rcases Nat.lt_or_ge k i with hki | hki
      · rw [u12.byte hm.i_obj.lt (by omega)]
        exact hf k hki
      · have e : k = i := by omega
        subst e
        exact v2)
    have hb : Goes E (k1 + k2) (in16 c st i 0) m1
        (.bb2242 (S c) (I st) (V c) (A c) (G c) (N c)) fun m' =>
          Unchanged (fun b _ => b = st + 3) m m' ∧
          ∀ k < 16, (bytesOf m' (st + 3))[k]! = .val (if used16 c k then 1 else 0) :=
      ⟨k1 + k2, le_rfl, m3, r1.trans r2,
        (u12.mono fun _ _ h => h.1).trans u3, f⟩
    exact (Goes.block b1 (Goes.block b2 hb)).mono (by omega)

/-- **`inUse16`** (`compress.c:497-501`): from the cut at `compress.c:494` the run reaches
`compress.c:503` (`bb2242`) with `inUse16[i]` telling whether group `i` has a byte in use, and
only `inUse16` changed. -/
theorem inUse16_goes (m : Mem) (h : Start E c st m) :
    Goes E 1089 (codedCut c st) m (.bb2242 (S c) (I st) (V c) (A c) (G c) (N c)) fun m' =>
      Unchanged (fun b _ => b = st + 3) m m' ∧
      ∀ k < 16, (bytesOf m' (st + 3))[k]! = .val (if used16 c k then 1 else 0) := by
  have hi : Obj8 m (st + 3) 16 := by
    obtain ⟨o, ho, hl, hw, -, hs⟩ := h.1.locals.inUse16
    exact ⟨o, ho, hl, hw, by omega⟩
  exact outer16 E c st h.1.locals.s_lt 16 0 rfl m
    ⟨h.1.hyps.s_obj, hi, h.1.hyps.inUse_bytes⟩ (fun k hk => by omega)

/-! ## The bits -/

variable (hb : bsW.Spec E (E.call "bsW")) (m1 : Mem) (h : Start E c st m1)
  (h16 : ∀ k < 16, (bytesOf m1 (st + 3))[k]! = .val (if used16 c k then 1 else 0))
  (nB : BitVec 32)
include hb h h16

/-- The test of the first loop of the map (`compress.c:504`). -/
private def head1 (i : Nat) : Label :=
  .bb2245 (w32 i) (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)

/-- The test of the second loop of the map (`compress.c:507`). -/
private def head2 (i : Nat) : Label :=
  .bb2258 (w32 i) (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)

/-- The test of the loop over a group's flags (`compress.c:509`). -/
private def head3 (i j : Nat) : Label :=
  .bb2266 (w32 j) (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)

omit hb in
/-- `inUse16[i]`, as `compress.c:505` and `508` load it. -/
private theorem load16 {bits : List Bool} {last : Option Nat} {m : Mem}
    (o : Out c m1 bits last m) (i : Nat) (hi : i < 16) :
    (gep (.mem (st + 3 : Nat) 0) [(i : Int)]).run m = .ok (.mem (st + 3) (i : Nat), m) ∧
    (load 8 (.mem (st + 3) (i : Nat)) 1).run m =
      .ok (Bits.ofBitVec (if used16 c i then (1 : BitVec 8) else 0), m) := by
  have hio : Obj8 m1 (st + 3) 16 := by
    obtain ⟨o, ho, hl, hw, -, hs⟩ := h.1.locals.inUse16
    exact ⟨o, ho, hl, hw, by omega⟩
  have hi' : Obj8 m (st + 3) 16 := o.frame.obj8 hio
  refine ⟨gepn hi' 0 i _ (by simp) (by omega) (by omega), load_8 hi' _ _ (by omega) ?_⟩
  rw [o.stack_byte h (by omega) hio.lt]
  exact h16 i hi

private theorem loop1 :
    ∀ n i, i + n = 16 → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m → bits.length + n ≤ writeBound c →
      Goes E (4 * n + 1) (head1 c st nB i) m (head2 c st nB 0) fun m' =>
        ∃ last', Out c m1 (bits ++ (List.range' i n).map (used16 c)) last' m' := by
  intro n
  induction n with
  | zero =>
    intro i hi m bits last o _
    have e : i = 16 := by omega
    subst e
    refine Goes.block (l' := head2 c st nB 0) (m' := m) ?_ (Goes.done ⟨last, by simpa using o⟩)
    simp only [step, head1, head2, bb2245, run_bind,
      show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
      br_slt 16 16 (by omega) (by omega), Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, run_pure]
    rfl
  | succ n ih =>
    intro i hi m bits last o hbound
    have hlt : i < 16 := by omega
    have b1 : (step E (head1 c st nB i)).run m = .ok (.jump
        (.bb2247 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m) := by
      simp only [step, head1, bb2245, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt i 16 (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
    obtain ⟨g, l⟩ := load16 E c st m1 h h16 o i hlt
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 1 (if used16 c i then 1 else 0) (by omega) (by omega)
      (by split <;> omega) (by omega)
    rw [written_one] at o'
    have next : ∀ m'' : Mem, (step E
        (.bb2255 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m'' =
          .ok (.jump (head1 c st nB (i + 1)), m'') := by
      intro m''
      simp only [step, head1, bb2255, run_bind, run_pure, bits_simp,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn i 1 (by omega)]
    have rest := ih (i + 1) (by omega) m' _ _ o' (by simp; omega)
    rw [List.append_assoc] at rest
    have rest' := Goes.block (next m') rest
    rw [show (List.range' i (n + 1)).map (used16 c) =
      [used16 c i] ++ (List.range' (i + 1) n).map (used16 c) by simp [List.range'_succ]]
    cases hu : used16 c i with
    | false =>
      rw [hu] at l hrun rest'
      simp only [Bool.false_eq_true, ↓reduceIte] at l hrun
      have b2 : (step E
          (.bb2247 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump
            (.bb2253 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m) := by
        simp only [step, bb2247, run_bind, bits_simp, idx32 i (by omega), g, l, Bits.run_branch,
          ne00,
          Bool.false_eq_true, ↓reduceIte, run_pure]
      have b3 : (step E
          (.bb2253 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump
            (.bb2255 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m') := by
        simp only [step, bb2253, run_bind,
          show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl]
        rw [hrun]
        rfl
      exact (Goes.block b1 (Goes.block b2 (Goes.block b3 rest'))).mono (by omega)
    | true =>
      rw [hu] at l hrun rest'
      simp only [↓reduceIte] at l hrun
      have b2 : (step E
          (.bb2247 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump
            (.bb2252 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m) := by
        simp only [step, bb2247, run_bind, bits_simp, idx32 i (by omega), g, l, Bits.run_branch,
          ne10,
          ↓reduceIte, run_pure]
      have b3 : (step E
          (.bb2252 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump
            (.bb2255 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m') := by
        simp only [step, bb2252, run_bind,
          show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
        rw [hrun]
        rfl
      exact (Goes.block b1 (Goes.block b2 (Goes.block b3 rest'))).mono (by omega)

omit h16 in
/-- The 16 flags of a used group (`compress.c:509-511`). -/
private theorem loop3 (i : Nat) (hi : i < 16) :
    ∀ n j, j + n = 16 → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m → bits.length + n ≤ writeBound c →
      Goes E (4 * n + 2) (head3 c st nB i j) m (head2 c st nB (i + 1)) fun m' =>
        ∃ last', Out c m1 (bits ++ (List.range' j n).map fun k => c.inUse (i * 16 + k))
          last' m' := by
  intro n
  induction n with
  | zero =>
    intro j hj m bits last o _
    have e : j = 16 := by omega
    subst e
    refine Goes.block (l' := .bb2283 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)
      (w32 i)) (m' := m) ?_ (Goes.block (l' := head2 c st nB (i + 1)) (m' := m) ?_
        (Goes.done ⟨last, by simpa using o⟩))
    · simp only [step, head3, bb2266, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt 16 16 (by omega) (by omega), Nat.lt_irrefl, decide_false, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · simp only [step, head2, bb2283, run_bind, run_pure, bits_simp,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn i 1 (by omega)]
  | succ n ih =>
    intro j hj m bits last o hbound
    have hlt : j < 16 := by omega
    have hk : i * 16 + j < 256 := by omega
    have b1 : (step E (head3 c st nB i j)).run m = .ok (.jump
        (.bb2268 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i) (w32 j)), m) := by
      simp only [step, head3, bb2266, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt j 16 (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
    have g1 : (gep (.mem c.sb c.so) [128]).run m = .ok (.mem c.sb (c.so + 128 : Nat), m) :=
      gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
    have g2 : (gep (.mem c.sb (c.so + 128 : Nat)) [((i * 16 + j : Nat) : Int)]).run m =
        .ok (.mem c.sb (c.so + 128 + (i * 16 + j) : Nat), m) :=
      gepn o.s_obj _ _ _ (by push_cast; ring) (by omega) (by omega)
    have l1 : (load 8 (.mem c.sb (c.so + 128 + (i * 16 + j) : Nat)) 1).run m =
        .ok (Bits.ofBitVec (if c.inUse (i * 16 + j) then (1 : BitVec 8) else 0), m) := by
      refine load_8 o.s_obj _ _ (by omega) ?_
      rw [o.s_byte h (by unfold NotWriter; omega)]
      exact h.1.hyps.inUse_bytes _ hk
    obtain ⟨m', hrun, o'⟩ := o.emit hb h 1 (if c.inUse (i * 16 + j) then 1 else 0) (by omega)
      (by omega) (by split <;> omega) (by omega)
    rw [written_one] at o'
    have next : ∀ m'' : Mem, (step E
        (.bb2279 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i) (w32 j))).run m'' =
          .ok (.jump (head3 c st nB i (j + 1)), m'') := by
      intro m''
      simp only [step, head3, bb2279, run_bind, run_pure, bits_simp,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn j 1 (by omega)]
    have rest := ih (j + 1) (by omega) m' _ _ o' (by simp; omega)
    rw [List.append_assoc] at rest
    have rest' := Goes.block (next m') rest
    rw [show (List.range' j (n + 1)).map (fun k => c.inUse (i * 16 + k)) =
      [c.inUse (i * 16 + j)] ++ (List.range' (j + 1) n).map (fun k => c.inUse (i * 16 + k)) by
        simp [List.range'_succ]]
    cases hu : c.inUse (i * 16 + j) with
    | false =>
      rw [hu] at l1 hrun rest'
      simp only [Bool.false_eq_true, ↓reduceIte] at l1 hrun
      have b2 : (step E (.bb2268 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)
          (w32 i) (w32 j))).run m = .ok (.jump (.bb2277 (S c) (I st) (V c) (A c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 i) (w32 j)), m) := by
        simp only [step, bb2268, run_bind, g1, mul16 i hi, addn (i * 16) j (by omega),
          bits_simp, idx32 (i * 16 + j) (by omega), g2, l1, Bits.run_branch, ne00,
            Bool.false_eq_true,
          ↓reduceIte, run_pure]
      have b3 : (step E (.bb2277 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)
          (w32 i) (w32 j))).run m = .ok (.jump (.bb2279 (S c) (I st) (V c) (A c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 i) (w32 j)), m') := by
        simp only [step, bb2277, run_bind,
          show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl]
        rw [hrun]
        rfl
      exact (Goes.block b1 (Goes.block b2 (Goes.block b3 rest'))).mono (by omega)
    | true =>
      rw [hu] at l1 hrun rest'
      simp only [↓reduceIte] at l1 hrun
      have b2 : (step E (.bb2268 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)
          (w32 i) (w32 j))).run m = .ok (.jump (.bb2276 (S c) (I st) (V c) (A c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 i) (w32 j)), m) := by
        simp only [step, bb2268, run_bind, g1, mul16 i hi, addn (i * 16) j (by omega),
          bits_simp, idx32 (i * 16 + j) (by omega), g2, l1, Bits.run_branch, ne10, ↓reduceIte,
            run_pure]
      have b3 : (step E (.bb2276 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)
          (w32 i) (w32 j))).run m = .ok (.jump (.bb2279 (S c) (I st) (V c) (A c) (G c) (N c)
            (Bits.ofBitVec nB) (w32 i) (w32 j)), m') := by
        simp only [step, bb2276, run_bind,
          show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
        rw [hrun]
        rfl
      exact (Goes.block b1 (Goes.block b2 (Goes.block b3 rest'))).mono (by omega)

private theorem loop2 :
    ∀ n i, i + n = 16 → ∀ (m : Mem) (bits : List Bool) (last : Option Nat),
      Out c m1 bits last m → bits.length + 16 * n ≤ writeBound c →
      Goes E (68 * n + 1) (head2 c st nB i) m
        (.bb2285 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)) fun m' =>
        ∃ last', Out c m1
          (bits ++ (List.range' i n).flatMap fun k => if used16 c k then groupFlags c k else [])
          last' m' := by
  intro n
  induction n with
  | zero =>
    intro i hi m bits last o _
    have e : i = 16 := by omega
    subst e
    refine Goes.block (l' := .bb2285 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB)) (m' := m)
      ?_ (Goes.done ⟨last, by simpa using o⟩)
    simp only [step, head2, bb2258, run_bind,
      show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
      br_slt 16 16 (by omega) (by omega), Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  | succ n ih =>
    intro i hi m bits last o hbound
    have hlt : i < 16 := by omega
    have b1 : (step E (head2 c st nB i)).run m = .ok (.jump
        (.bb2260 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m) := by
      simp only [step, head2, bb2258, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl,
        br_slt i 16 (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
    obtain ⟨g, l⟩ := load16 E c st m1 h h16 o i hlt
    rw [show (List.range' i (n + 1)).flatMap
        (fun k => if used16 c k then groupFlags c k else []) =
      (if used16 c i then groupFlags c i else []) ++
        (List.range' (i + 1) n).flatMap (fun k => if used16 c k then groupFlags c k else []) by
        simp [List.range'_succ]]
    cases hu : used16 c i with
    | false =>
      rw [hu] at l
      simp only [Bool.false_eq_true, ↓reduceIte] at l
      have b2 : (step E
          (.bb2260 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump
            (.bb2283 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i)), m) := by
        simp only [step, bb2260, run_bind, bits_simp, idx32 i (by omega), g, l, Bits.run_branch,
          ne00,
          Bool.false_eq_true, ↓reduceIte, run_pure]
      have b3 : (step E
          (.bb2283 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump (head2 c st nB (i + 1)), m) := by
        simp only [step, head2, bb2283, run_bind, run_pure, bits_simp,
          show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, addn i 1 (by omega)]
      have rest := ih (i + 1) (by omega) m bits last o (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact (Goes.block b1 (Goes.block b2 (Goes.block b3 rest))).mono (by omega)
    | true =>
      rw [hu] at l
      simp only [↓reduceIte] at l
      have b2 : (step E
          (.bb2260 (S c) (I st) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB) (w32 i))).run m =
          .ok (.jump (head3 c st nB i 0), m) := by
        simp only [step, head3, bb2260, run_bind, bits_simp, idx32 i (by omega), g, l,
          Bits.run_branch, ne10,
          ↓reduceIte, run_pure]
        rfl
      have r3 := loop3 E c st hb m1 h nB i hlt 16 0 rfl m bits last o (by omega)
      have hf : (List.range' 0 16).map (fun k => c.inUse (i * 16 + k)) = groupFlags c i := by
        rw [groupFlags, List.range_eq_range']
      rw [hf] at r3
      have hlen : (groupFlags c i).length = 16 := by simp [groupFlags]
      have r := Goes.trans r3 (Q := fun m' => ∃ last', Out c m1
          ((bits ++ groupFlags c i) ++
            (List.range' (i + 1) n).flatMap fun k => if used16 c k then groupFlags c k else [])
          last' m')
        (l2 := .bb2285 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec nB))
        (K2 := 68 * n + 1) (fun m2 ⟨last2, o2⟩ =>
          ih (i + 1) (by omega) m2 _ _ o2 (by rw [List.length_append, hlen]; omega))
      rw [List.append_assoc] at r
      simp only [↓reduceIte]
      exact (Goes.block b1 (Goes.block b2 r)).mono (by omega)

/-- **The map** (`compress.c:503-515`): from `compress.c:503` (`bb2242`), with `inUse16` filled,
the run writes `mapBits` through `bsW.Spec` and reaches `compress.c:519` (`bb2295`). -/
theorem map_goes (m : Mem) (bits : List Bool) (last : Option Nat) (o : Out c m1 bits last m)
    (hbound : bits.length + 272 ≤ writeBound c) :
    Goes E 1200 (.bb2242 (S c) (I st) (V c) (A c) (G c) (N c)) m
      (.bb2295 (S c) (V c) (A c) (G c) (N c)) fun m' =>
        ∃ last', Out c m1 (bits ++ mapBits c) last' m' := by
  obtain ⟨x, lx⟩ := o.numZ
  have g : (gep (.mem c.sb c.so) [116]).run m = .ok (.mem c.sb (c.so + 116 : Nat), m) :=
    gepn o.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
  have b1 : (step E (.bb2242 (S c) (I st) (V c) (A c) (G c) (N c))).run m =
      .ok (.jump (head1 c st x 0), m) := by
    simp only [step, bb2242, head1, run_bind, run_pure, g, lx]
    rfl
  have r1 := loop1 E c st hb m1 h h16 x 16 0 rfl m bits last o (by omega)
  have hl : ((List.range' 0 16).map (used16 c)).length = 16 := by simp
  have r2 := Goes.trans r1 (Q := fun m' => ∃ last', Out c m1
      ((bits ++ (List.range' 0 16).map (used16 c)) ++
        (List.range' 0 16).flatMap fun k => if used16 c k then groupFlags c k else [])
      last' m')
    (l2 := .bb2285 (S c) (V c) (A c) (G c) (N c) (Bits.ofBitVec x))
    (K2 := 68 * 16 + 1) (fun m2 ⟨last2, o2⟩ =>
      loop2 E c st hb m1 h h16 x 16 0 rfl m2 _ _ o2 (by rw [List.length_append, hl]; omega))
  have r3 := Goes.trans r2 (Q := fun m' => ∃ last', Out c m1 (bits ++ mapBits c) last' m')
    (l2 := .bb2295 (S c) (V c) (A c) (G c) (N c)) (K2 := 1) (fun m3 ⟨last3, o3⟩ => by
      have g6 : (gep (.mem c.sb c.so) [656]).run m3 = .ok (.mem c.sb (c.so + 656 : Nat), m3) :=
        gepn o3.s_obj _ _ _ (by push_cast; rfl) (by omega) (by omega)
      have hv : ¬ (3 : Int) ≤ c.verbosity.toInt := by
        have := h.1.hyps.verbosity_lt; omega
      refine Goes.block (l' := .bb2295 (S c) (V c) (A c) (G c) (N c)) (m' := m3) ?_
        (Goes.done ⟨last3, ?_⟩)
      · have e : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
          rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]
          exact decide_eq_false hv
        simp only [step, bb2285, run_bind, g6, o3.verbosity h, Bits.sle_ofBitVec, e,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      · rw [mapBits, ← List.append_assoc]
        rw [List.range_eq_range']
        exact o3)
  exact (Goes.block b1 r3).mono (by omega)

end

end Bzip2.Bridge.Fn.sendMTFValues

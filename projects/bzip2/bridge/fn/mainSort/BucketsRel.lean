import fn.mainSort.BucketsSmall

/-!
# The main bucket loop: the scan relations, one iteration at a time

`Step2Sim.fwdScan_spec` and `Step2Sim.bwdScan_spec` (`proofs/`) say what the two placement scans
of the Oracle (`blocksort.c:923-934`) end in, from an invariant (`FwdRel`, `BwdRel`) that they
keep inside their proofs. The lifted code needs the invariant after every iteration, for its
bounds: `fwdRel_step` and `bwdRel_step` give one iteration, with the places it reads and writes.
`scan_1007` is what the assertion 1007 (`blocksort.c:937-944`) tests, from the two relations at
the end.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Compress.MainSort.Rot
open Bzip2.Proofs.Compress.MainSort.Step2Scan
open Bzip2.Proofs.Compress.MainSort.Step2Sim
open Bzip2.Proofs.Compress.MainSort.Step2
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false getElem!_modify)

variable {w : ByteArray} {bigDone : Array Bool} {ss capS : Nat} {capC : Nat → Nat}
  {B0 B1 : Nat} {cs0 : Array Nat} {End : Nat → Nat} {L0 : List Nat} {ly : Layout ss capS capC}
  {p0 : Array Nat}

/-- One iteration of the forward scan (`blocksort.c:923-928`): the entry read is in the stream,
at a place below the cap; unless its big bucket is done, the place written is in the map. -/
theorem fwdRel_step (hw : 0 < w.size) (hr : ∀ i, ly.rpos i = B0 + i)
    (hwp : ∀ c i, c < 256 → c ≠ ss → ly.wpos c i = cs0[c]! + i)
    (hcap : ∀ st, Step2Scan.Reach w bigDone ss L0 st → Within ss capS capC st)
    {b : Array Nat × Array Nat × Nat} {st : ScanState}
    (h : FwdRel w bigDone ss B0 cs0 L0 ly p0 b st) (hlt : b.2.2 < b.2.1[ss]!) :
    b.2.2 < ly.bound ∧ b.1[b.2.2]! ∈ st.stream ∧
      (bigDone[(w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat]! = true →
        ∃ st', FwdRel w bigDone ss B0 cs0 L0 ly p0 (b.1, b.2.1, b.2.2 + 1) st') ∧
      (bigDone[(w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat]! = false →
        b.2.1[(w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat]! < ly.bound ∧
        ∃ st', FwdRel w bigDone ss B0 cs0 L0 ly p0
          (b.1.set! b.2.1[(w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat]!
            ((b.1[b.2.2]! + w.size - 1) % w.size),
          b.2.1.modify (w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat (fun x => x + 1),
          b.2.2 + 1) st') := by
  obtain ⟨S, o, t⟩ := st
  have ht : t < S.length := by
    have := h.pos
    have := h.csSelf
    dsimp only at *
    omega
  have hW := hcap _ h.reach
  have ha : b.1[b.2.2]! = S[t]! := by rw [h.pos, ← hr]; exact h.arr.1 t ht
  have hcol : (w.get! ((b.1[b.2.2]! + w.size - 1) % w.size)).toNat = col w S[t]! := by
    rw [ha, col_eq]
  have hk : (b.1[b.2.2]! + w.size - 1) % w.size = pred w.size S[t]! := by rw [ha]; rfl
  have hc256 : col w S[t]! < 256 := col_lt w hw _
  have hmem : b.1[b.2.2]! ∈ S := ha ▸ get!_mem ht
  refine ⟨?_, hmem, ?_⟩
  · have := ly.rpos_lt t (Nat.lt_of_lt_of_le ht hW.1)
    rw [hr] at this
    rw [h.pos]
    exact this
  rw [hcol, hk]
  refine ⟨fun hd => ?_, fun hd' => ?_⟩
  · exact ⟨⟨S, o, t + 1⟩, h.reach.tail (ScanStep.skip S o t ht hd), ht, h.lenL0,
      h.arr, h.untouched, h.size, h.csSize, h.cs, h.csSelf, by rw [h.pos]; rfl⟩
  · by_cases hcs : col w S[t]! = ss
    · have hstep := ScanStep.self (pred := pred w.size) (col := col w)
        (done := fun c => bigDone[c]!) S o t ht hd' hcs
      have hW' := hcap _ (h.reach.tail hstep)
      have hS : S.length < capS := by
        have := hW'.1
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hpos : b.2.1[col w S[t]!]! = ly.rpos S.length := by
        rw [hcs, h.csSelf, hr]
      have hbnd : b.2.1[col w S[t]!]! < ly.bound := hpos ▸ ly.rpos_lt _ hS
      refine ⟨hbnd, ⟨S ++ [pred w.size S[t]!], o, t + 1⟩, h.reach.tail hstep, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · have := h.lenL0
        simp only [List.length_append, List.length_singleton]
        dsimp only at this
        omega
      · rw [hpos]
        exact h.arr.self hS hW.2 h.size _
      · rw [hpos]
        exact h.untouched.self h.lenL0 _
      · simp [h.size]
      · simp [h.csSize]
      · intro c hc hcs'
        show (b.2.1.modify (col w S[t]!) (fun x => x + 1))[c]! = _
        rw [getElem!_modify, ite_of_false (fun e => hcs' (e.1.symm.trans hcs))]
        exact h.cs c hc hcs'
      · show (b.2.1.modify (col w S[t]!) (fun x => x + 1))[ss]! = _
        rw [getElem!_modify, ite_of_true ⟨hcs, by rw [h.csSize]; exact hc256⟩, h.csSelf]
        simp only [List.length_append, List.length_singleton]
        omega
      · show b.2.2 + 1 = B0 + (t + 1)
        rw [h.pos]
        rfl
    · have hstep := ScanStep.other (pred := pred w.size) (col := col w)
        (done := fun c => bigDone[c]!) S o t ht hd' hcs
      have hW' := hcap _ (h.reach.tail hstep)
      have hnew : (o (col w S[t]!)).length < capC (col w S[t]!) := by
        have := hW'.2 _ hc256 hcs
        dsimp only at this
        rw [Function.update_self, List.length_append, List.length_singleton] at this
        omega
      have hpos : b.2.1[col w S[t]!]! = ly.wpos (col w S[t]!) (o (col w S[t]!)).length := by
        rw [h.cs _ hc256 hcs, hwp _ _ hc256 hcs]
      have hbnd : b.2.1[col w S[t]!]! < ly.bound :=
        hpos ▸ ly.wpos_lt _ _ hc256 hcs hnew
      refine ⟨hbnd, ⟨S, Function.update o (col w S[t]!)
        (o (col w S[t]!) ++ [pred w.size S[t]!]), t + 1⟩,
        h.reach.tail hstep, ht, h.lenL0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpos]
        exact h.arr.other hW.1 hc256 hcs hW.2 hnew h.size _
      · rw [hpos]
        exact h.untouched.other hc256 hcs _
      · simp [h.size]
      · simp [h.csSize]
      · intro c hc hcs'
        show (b.2.1.modify (col w S[t]!) (fun x => x + 1))[c]! = _
        rw [getElem!_modify]
        by_cases hcc : col w S[t]! = c
        · subst hcc
          rw [ite_of_true ⟨rfl, by rw [h.csSize]; exact hc256⟩, h.cs _ hc hcs']
          dsimp only
          rw [Function.update_self, List.length_append, List.length_singleton]
          omega
        · rw [ite_of_false (fun e => hcc e.1), h.cs c hc hcs']
          dsimp only
          rw [Function.update_of_ne (Ne.symm hcc)]
      · show (b.2.1.modify (col w S[t]!) (fun x => x + 1))[ss]! = _
        rw [getElem!_modify, ite_of_false (fun e => hcs e.1), h.csSelf]
      · show b.2.2 + 1 = B0 + (t + 1)
        rw [h.pos]
        rfl

/-- One iteration of the backward scan (`blocksort.c:929-934`), as `fwdRel_step`: the place read
and, unless the big bucket is done, the place written are not negative. -/
theorem bwdRel_step (hw : 0 < w.size) (hB : capS ≤ B1)
    (hE : ∀ c, c < 256 → c ≠ ss → capC c ≤ End c)
    (hr : ∀ i, i < capS → ly.rpos i = B1 - 1 - i)
    (hwp : ∀ c i, c < 256 → c ≠ ss → i < capC c → ly.wpos c i = End c - 1 - i)
    (hcap : ∀ st, Step2Scan.Reach w bigDone ss L0 st → Within ss capS capC st)
    {b : Array Nat × Array Int × Int} {st : ScanState}
    (h : BwdRel w bigDone ss B1 End L0 ly p0 b st) (hlt : b.2.2 > b.2.1[ss]!) :
    (0 ≤ b.2.2 ∧ b.2.2.toNat < ly.bound) ∧ b.1[b.2.2.toNat]! ∈ st.stream ∧
      (bigDone[(w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat]! = true →
        ∃ st', BwdRel w bigDone ss B1 End L0 ly p0 (b.1, b.2.1, b.2.2 - 1) st') ∧
      (bigDone[(w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat]! = false →
        (0 ≤ b.2.1[(w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat]! ∧
          b.2.1[(w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat]!.toNat < ly.bound) ∧
        ∃ st', BwdRel w bigDone ss B1 End L0 ly p0
          (b.1.set! b.2.1[(w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat]!.toNat
            ((b.1[b.2.2.toNat]! + w.size - 1) % w.size),
          b.2.1.modify (w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat
            (fun x => x - 1),
          b.2.2 - 1) st') := by
  obtain ⟨S, o, t⟩ := st
  have hW := hcap _ h.reach
  have ht : t < S.length := by
    have := h.pos
    have := h.ceSelf
    dsimp only at *
    omega
  have htc : t < capS := Nat.lt_of_lt_of_le ht hW.1
  have hj : b.2.2.toNat = ly.rpos t := by
    rw [h.pos, hr t htc]
    dsimp only
    omega
  have ha : b.1[b.2.2.toNat]! = S[t]! := by rw [hj]; exact h.arr.1 t ht
  have hcol : (w.get! ((b.1[b.2.2.toNat]! + w.size - 1) % w.size)).toNat = col w S[t]! := by
    rw [ha, col_eq]
  have hk : (b.1[b.2.2.toNat]! + w.size - 1) % w.size = pred w.size S[t]! := by
    rw [ha]
    rfl
  have hc256 : col w S[t]! < 256 := col_lt w hw _
  have hmem : b.1[b.2.2.toNat]! ∈ S := ha ▸ get!_mem ht
  refine ⟨⟨?_, hj ▸ ly.rpos_lt t htc⟩, hmem, ?_⟩
  · rw [h.pos]
    dsimp only
    omega
  rw [hcol, hk]
  refine ⟨fun hd => ?_, fun hd' => ?_⟩
  · refine ⟨⟨S, o, t + 1⟩, h.reach.tail (ScanStep.skip S o t ht hd), ht, h.lenL0,
      h.arr, h.untouched, h.size, h.ceSize, h.ce, h.ceSelf, ?_⟩
    show b.2.2 - 1 = (B1 : Int) - 1 - ((t + 1 : Nat) : Int)
    rw [h.pos]
    dsimp only
    omega
  · by_cases hcs : col w S[t]! = ss
    · have hstep := ScanStep.self (pred := pred w.size) (col := col w)
        (done := fun c => bigDone[c]!) S o t ht hd' hcs
      have hW' := hcap _ (h.reach.tail hstep)
      have hS : S.length < capS := by
        have := hW'.1
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hpos : b.2.1[col w S[t]!]!.toNat = ly.rpos S.length := by
        rw [hcs, h.ceSelf, hr _ hS]
        dsimp only
        omega
      have hbnd : 0 ≤ b.2.1[col w S[t]!]! ∧ b.2.1[col w S[t]!]!.toNat < ly.bound := by
        refine ⟨?_, hpos ▸ ly.rpos_lt _ hS⟩
        rw [hcs, h.ceSelf]
        dsimp only
        omega
      refine ⟨hbnd, ⟨S ++ [pred w.size S[t]!], o, t + 1⟩, h.reach.tail hstep, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · have := h.lenL0
        simp only [List.length_append, List.length_singleton]
        dsimp only at this
        omega
      · rw [hpos]
        exact h.arr.self hS hW.2 h.size _
      · rw [hpos]
        exact h.untouched.self h.lenL0 _
      · simp [h.size]
      · simp [h.ceSize]
      · intro c hc hcs'
        show (b.2.1.modify (col w S[t]!) (fun x => x - 1))[c]! = _
        rw [getElem!_modify, ite_of_false (fun e => hcs' (e.1.symm.trans hcs))]
        exact h.ce c hc hcs'
      · show (b.2.1.modify (col w S[t]!) (fun x => x - 1))[ss]! = _
        rw [getElem!_modify, ite_of_true ⟨hcs, by rw [h.ceSize]; exact hc256⟩, h.ceSelf]
        simp only [List.length_append, List.length_singleton]
        omega
      · show b.2.2 - 1 = (B1 : Int) - 1 - ((t + 1 : Nat) : Int)
        rw [h.pos]
        dsimp only
        omega
    · have hstep := ScanStep.other (pred := pred w.size) (col := col w)
        (done := fun c => bigDone[c]!) S o t ht hd' hcs
      have hW' := hcap _ (h.reach.tail hstep)
      have hnew : (o (col w S[t]!)).length < capC (col w S[t]!) := by
        have := hW'.2 _ hc256 hcs
        dsimp only at this
        rw [Function.update_self, List.length_append, List.length_singleton] at this
        omega
      have hEc := hE _ hc256 hcs
      have hpos : b.2.1[col w S[t]!]!.toNat =
          ly.wpos (col w S[t]!) (o (col w S[t]!)).length := by
        rw [h.ce _ hc256 hcs, hwp _ _ hc256 hcs hnew]
        dsimp only
        omega
      have hbnd : 0 ≤ b.2.1[col w S[t]!]! ∧ b.2.1[col w S[t]!]!.toNat < ly.bound := by
        refine ⟨?_, hpos ▸ ly.wpos_lt _ _ hc256 hcs hnew⟩
        rw [h.ce _ hc256 hcs]
        dsimp only
        omega
      refine ⟨hbnd, ⟨S, Function.update o (col w S[t]!)
        (o (col w S[t]!) ++ [pred w.size S[t]!]), t + 1⟩,
        h.reach.tail hstep, ht, h.lenL0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpos]
        exact h.arr.other hW.1 hc256 hcs hW.2 hnew h.size _
      · rw [hpos]
        exact h.untouched.other hc256 hcs _
      · simp [h.size]
      · simp [h.ceSize]
      · intro c hc hcs'
        show (b.2.1.modify (col w S[t]!) (fun x => x - 1))[c]! = _
        rw [getElem!_modify]
        by_cases hcc : col w S[t]! = c
        · subst hcc
          rw [ite_of_true ⟨rfl, by rw [h.ceSize]; exact hc256⟩, h.ce _ hc hcs']
          dsimp only
          rw [Function.update_self, List.length_append, List.length_singleton]
          omega
        · rw [ite_of_false (fun e => hcc e.1), h.ce c hc hcs']
          dsimp only
          rw [Function.update_of_ne (Ne.symm hcc)]
      · show (b.2.1.modify (col w S[t]!) (fun x => x - 1))[ss]! = _
        rw [getElem!_modify, ite_of_false (fun e => hcs e.1), h.ceSelf]
      · show b.2.2 - 1 = (B1 : Int) - 1 - ((t + 1 : Nat) : Int)
        rw [h.pos]
        dsimp only
        omega

/-! ## The two scans together -/

section

variable {p pF pB : Array Nat} {B0 B1 : Nat} {lo hi : Nat → Nat}

/-- What the backward scan needs of the forward scan's final state. -/
theorem fwd_end (hw : 0 < w.size) (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hlow : SortedIn w p B0 (lo ss)) {pF : Array Nat} {csF : Array Nat} {jF : Nat}
    {SF : List Nat} {OF : Nat → List Nat} {tF : Nat}
    (hF : FwdRel w bigDone ss B0 cs0 (fwdStart p B0 (lo ss)) (fwdLayout hB) p (pF, csF, jF)
      ⟨SF, OF, tF⟩) (htF : tF = SF.length) :
    SF.Nodup ∧ (∀ a ∈ SF, FwdElem w ss a) ∧
      (∀ c, c < 256 → c ≠ ss → (OF c).Nodup ∧ ∀ x ∈ OF c,
        Basic.byte w x = c ∧ Basic.byte w (x + 1) = ss ∧
          ∃ a, FwdElem w ss a ∧ pred w.size a = x) ∧
      ∀ r, hi ss ≤ r → r < B1 → pF[r]! = p[r]! := by
  subst htF
  have hl1 := hB.le1
  have hl2 := hB.le2
  have hl3 := hB.le3
  have hl4 := hB.le4
  obtain ⟨-, sortF, elemF, nodupF, eqF, outF, sortOF, -⟩ := fwd_facts hw hp hB hlow hF.reach
  dsimp only at sortF elemF nodupF eqF outF sortOF
  rw [List.take_length] at eqF outF
  obtain ⟨wF, wOF⟩ := fwd_within hw hp hB hlow hF.reach
  dsimp only at wF wOF
  refine ⟨nodupF, elemF, ?_, ?_⟩
  · intro c hc hcs
    rw [outF c hcs]
    obtain ⟨h1, h2⟩ := out_facts (c := c) (done := fun c => bigDone[c]!) hw nodupF
      fun a ha => ⟨(elemF a ha).1, (elemF a ha).2.1⟩
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨_, b1, b2, a, ha, _, _, e⟩ := h2 x hx
    exact ⟨b1, b2, a, elemF a ha, e⟩
  · intro r h1 h2
    refine hF.untouched r (fun i _ hi2 e => ?_) (fun c hc hcs j hj e => ?_)
    · have e' : r = B0 + i := e
      dsimp only at hi2
      omega
    · have e' : r = lo c + j := e
      have := wOF c hc hcs
      dsimp only at hj
      exact hB.small_big hc hcs (r := r) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- The final states of the two scans are `Step2.Scanned` (the last part of the proof of
`Step2.scanned`, for the states themselves). -/
theorem scanned_rel (hw : 0 < w.size) (hp : KeySorted w p) (hB : Bounds w p ss B0 B1 lo hi)
    (hlow : SortedIn w p B0 (lo ss)) (hhigh : SortedIn w p (hi ss) B1) {pF pB csF : Array Nat}
    {ceB : Array Int} {jF : Nat} {jB : Int} {SF SB : List Nat} {OF OB : Nat → List Nat}
    {tF tB : Nat}
    (hF : FwdRel w bigDone ss B0 cs0 (fwdStart p B0 (lo ss)) (fwdLayout hB) p (pF, csF, jF)
      ⟨SF, OF, tF⟩) (htF : tF = SF.length)
    (hBw : BwdRel w bigDone ss B1 hi (bwdStart p (hi ss) B1)
      (bwdLayout hB SF.length fun c => (OF c).length) pF (pB, ceB, jB) ⟨SB, OB, tB⟩)
    (htB : tB = SB.length) :
    Scanned w p pB bigDone ss B0 B1 lo hi SF SB OF OB := by
  obtain ⟨-, -, hOF, -⟩ := fwd_end hw hp hB hlow hF htF
  subst htF htB
  have hl1 := hB.le1
  have hl2 := hB.le2
  have hl3 := hB.le3
  have hl4 := hB.le4
  obtain ⟨-, sortF, elemF, nodupF, eqF, outF, sortOF, -⟩ := fwd_facts hw hp hB hlow hF.reach
  dsimp only at sortF elemF nodupF eqF outF sortOF
  rw [List.take_length] at eqF outF
  obtain ⟨wF, wOF⟩ := fwd_within hw hp hB hlow hF.reach
  dsimp only at wF wOF
  have hlenF : (fwdStart p B0 (lo ss)).length = lo ss - B0 := by simp [fwdStart]
  have hlenB : (bwdStart p (hi ss) B1).length = B1 - hi ss := by simp [bwdStart]
  obtain ⟨-, sortB, elemB, nodupB, eqB, outB, sortOB, -⟩ := bwd_facts hw hp hB hhigh hBw.reach
  dsimp only at sortB elemB nodupB eqB outB sortOB
  rw [List.take_length] at eqB outB
  obtain ⟨wB, wOB⟩ := bwd_within hw hp hB hhigh nodupF elemF hOF hBw.reach
  dsimp only at wB wOB
  refine ⟨hBw.size, fun i h => ?_, fun i h => hBw.arr.1 i h,
    fun c hc hcs j h => ?_, fun c hc hcs j h => hBw.arr.2 c hc hcs j h, fun r h1 h2 h3 h4 => ?_,
    wF, wB, wOF, wOB, sortF, elemF, nodupF, eqF, outF, sortOF, sortB, elemB, nodupB, eqB, outB,
    sortOB⟩
  · rw [hBw.untouched (B0 + i) (fun i' _ hi2 e => ?_) (fun c hc hcs j hj e => ?_)]
    · exact hF.arr.1 i h
    · have e' : B0 + i = B1 - 1 - i' := e
      dsimp only at hi2
      omega
    · have e' : B0 + i = hi c - 1 - j := e
      have := wOB c hc hcs
      have := wOF c hc hcs
      dsimp only at hj
      exact hB.small_big hc hcs (r := B0 + i) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · have hj1 := wOF c hc hcs
    rw [hBw.untouched (lo c + j) (fun i' _ hi2 e => ?_) (fun d hd hds j' hj e => ?_)]
    · exact hF.arr.2 c hc hcs j h
    · have e' : lo c + j = B1 - 1 - i' := e
      dsimp only at hi2
      exact hB.small_big hc hcs (r := lo c + j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · have e' : lo c + j = hi d - 1 - j' := e
      have hj2 := wOB d hd hds
      dsimp only at hj
      by_cases hdc : d = c
      · subst hdc
        omega
      · have := wOF d hd hds
        exact hdc (hB.small_eq hd hc (r := lo c + j) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩)
  · rw [hBw.untouched r (fun i hi1 hi2 => ?_) (fun c hc hcs j hj => ?_)]
    · refine hF.untouched r (fun i hi1 hi2 => ?_) (fun c hc hcs j hj => ?_)
      · rw [hlenF] at hi1
        exact h1 i hi1 hi2
      · exact h3 c hc hcs j hj
    · rw [hlenB] at hi1
      exact h2 i hi1 hi2
    · exact h4 c hc hcs j hj

/-- **Assertion 1007 holds** (`blocksort.c:937-944`): the two scans of the big bucket `ss` meet, or
the block is one byte repeated, and they have not moved. -/
theorem scan_1007 (hw : 0 < w.size) (hp : KeySorted w p)
    (hB : Bounds w p ss B0 B1 lo hi) (hnd : bigDone[ss]! = false)
    (hlow : SortedIn w p B0 (lo ss)) (hhigh : SortedIn w p (hi ss) B1) {pF pB csF : Array Nat}
    {ceB : Array Int} {jF : Nat} {jB : Int} {SF SB : List Nat} {OF OB : Nat → List Nat}
    {tF tB : Nat}
    (hF : FwdRel w bigDone ss B0 cs0 (fwdStart p B0 (lo ss)) (fwdLayout hB) p (pF, csF, jF)
      ⟨SF, OF, tF⟩) (htF : tF = SF.length)
    (hBw : BwdRel w bigDone ss B1 hi (bwdStart p (hi ss) B1)
      (bwdLayout hB SF.length fun c => (OF c).length) pF (pB, ceB, jB) ⟨SB, OB, tB⟩)
    (htB : tB = SB.length) :
    (csF[ss]! : Int) - 1 = ceB[ss]! ∨ (csF[ss]! = 0 ∧ ceB[ss]! = (w.size : Int) - 1) := by
  have hS := scanned_rel hw hp hB hlow hhigh hF htF hBw htB
  have h1 : csF[ss]! = B0 + SF.length := hF.csSelf
  have h2 : ceB[ss]! = (B1 : Int) - 1 - SB.length := hBw.ceSelf
  have hl : B0 ≤ B1 := Nat.le_trans hB.le1 (Nat.le_trans hB.le2 hB.le3)
  by_cases hex : ∃ x, Basic.byte w x ≠ ss
  · have := hS.len_big hw hp hB hnd hex
    left
    omega
  · have hall : ∀ x, Basic.byte w x = ss := fun x =>
      Classical.byContradiction fun h => hex ⟨x, h⟩
    have e1 : SF = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      rcases (hS.elemF a ha).2.2 with h | h
      · rw [hall] at h
        exact Nat.lt_irrefl _ h
      · obtain ⟨m, hm⟩ := lowM_exists_lt h
        rw [hall] at hm
        exact Nat.lt_irrefl _ hm
    have e2 : SB = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      rcases (hS.elemB a ha).2.2 with h | h
      · rw [hall] at h
        exact Nat.lt_irrefl _ h
      · obtain ⟨m, hm⟩ := highM_exists_gt h
        rw [hall] at hm
        exact Nat.lt_irrefl _ hm
    have b0 := (hB.big 0 hw).2 (hall _)
    have b1 := (hB.big (w.size - 1) (by omega)).2 (hall _)
    have b2 := hB.le4
    right
    rw [h1, h2, e1, e2]
    simp only [List.length_nil]
    omega

end

end Bzip2.Bridge.Fn.mainSort

import Bzip2.Proofs.Compress.MainSort.Step2Scan
import Bzip2.Proofs.Huffman.Loops

/-!
# Step 2 of the main sort: the loops are the scans of the lists

`Model.fwdScan` and `Model.bwdScan` (`blocksort.c:923-928` and `blocksort.c:929-934`) are the scan
of `Basic.ScanStep` on arrays. `FwdRel` and `BwdRel` say when a state of a loop is a scan state:
the rotation map holds the lists where a `Step2Scan.Layout` keeps them and is unchanged
elsewhere, and the cursors (`copyStart` or `copyEnd`, and `j`) are the next free places and the
next place read. `fwdScan_spec` and `bwdScan_spec`: each loop ends, in a scan state that has
read its whole stream, if every scan state reached fits the places (`Step2Scan.Within`), which
the caller proves by counting.

Choices: the cursors of the backward scan are `Int`, as in C (`copyEnd[c]` is `-1` for an empty
bucket at the start of the rotation map, `blocksort.c:921`); its places are `B1 - 1 - i` and
`E c - 1 - i` as numbers, which the hypotheses `hB` and `hE` keep from going below 0. The loops
end because every iteration reads an entry of the stream and the stream fits `capS` places: the
measure is `capS` less the entries read.
-/

namespace Bzip2.Proofs.Compress.MainSort.Step2Sim

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Step2Scan
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false getElem!_modify forIn_loop_rel)

variable {w : ByteArray} {bigDone : Array Bool} {ss capS : Nat} {capC : Nat → Nat}

/-! ### The forward scan -/

/-- The state `s = (p, copyStart, j)` of the forward scan (`blocksort.c:923-928`) is the scan
state `st`, reached from the stream `L0` kept from the place `B0` on: `p` holds the lists where
`ly` keeps them and is `p0` elsewhere, `copyStart[c]` is the next free place of the small bucket
`[c, ss]` (`cs0[c]` and what was written), `copyStart[ss]` the end of the stream, and `j` the
place of the next entry read. -/
structure FwdRel (w : ByteArray) (bigDone : Array Bool) (ss B0 : Nat) (cs0 : Array Nat)
    (L0 : List Nat) (ly : Layout ss capS capC) (p0 : Array Nat)
    (s : Array Nat × Array Nat × Nat) (st : ScanState) : Prop where
  /-- the scan state is reached from `L0` -/
  reach : Reach w bigDone ss L0 st
  /-- no more entries were read than there are -/
  tle : st.t ≤ st.stream.length
  /-- the stream starts with `L0` -/
  lenL0 : L0.length ≤ st.stream.length
  /-- the rotation map holds the lists -/
  arr : ArrRel ly st s.1
  /-- the rotation map is `p0` where nothing was written -/
  untouched : Untouched ly L0.length st s.1 p0
  /-- the rotation map has its size -/
  size : s.1.size = ly.bound
  /-- `copyStart` has an entry per byte -/
  csSize : s.2.1.size = 256
  /-- `copyStart[c]` is the next free place of `[c, ss]` -/
  cs : ∀ c, c < 256 → c ≠ ss → s.2.1[c]! = cs0[c]! + (st.out c).length
  /-- `copyStart[ss]` is the end of the stream -/
  csSelf : s.2.1[ss]! = B0 + st.stream.length
  /-- `j` is the place of the next entry read -/
  pos : s.2.2 = B0 + st.t

variable {B0 : Nat} {cs0 : Array Nat} {L0 : List Nat} {ly : Layout ss capS capC}
  {p0 : Array Nat}

/-- The forward scan (`Model.fwdScan`) ends, and ends in a state that is a scan state with
every entry of the stream read. The places must be where `ly` says, and every scan state
reached must fit them (`Within`). -/
theorem fwdScan_spec (hw : 0 < w.size) (hr : ∀ i, ly.rpos i = B0 + i)
    (hwp : ∀ c i, c < 256 → c ≠ ss → ly.wpos c i = cs0[c]! + i)
    (hcap : ∀ st, Reach w bigDone ss L0 st → Within ss capS capC st)
    (s : Array Nat × Array Nat × Nat) (st : ScanState)
    (h : FwdRel w bigDone ss B0 cs0 L0 ly p0 s st) :
    ∃ st', FwdRel w bigDone ss B0 cs0 L0 ly p0
      (Model.fwdScan w w.size bigDone ss s.1 s.2.1 s.2.2) st' ∧
      st'.t = st'.stream.length := by
  unfold Model.fwdScan
  refine forIn_loop_rel (fun b => ∃ st, FwdRel w bigDone ss B0 cs0 L0 ly p0 b st)
    (fun _ r => ∃ st, FwdRel w bigDone ss B0 cs0 L0 ly p0 r st ∧ st.t = st.stream.length)
    (fun b => capS + B0 - b.2.2) _ ?_ ?_ _ ⟨st, h⟩
  · intro b v ⟨st, h⟩ hf
    by_cases hlt : b.2.2 < b.2.1[ss]!
    · rw [ite_of_true hlt] at hf
      split at hf <;> cases hf
    · rw [ite_of_false hlt] at hf
      cases hf
      refine ⟨st, h, ?_⟩
      have := h.tle
      rw [h.pos, h.csSelf] at hlt
      omega
  · intro b v ⟨st, h⟩ hf
    by_cases hlt : b.2.2 < b.2.1[ss]!
    · rw [ite_of_true hlt] at hf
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
      rw [hcol, hk] at hf
      by_cases hd : bigDone[col w S[t]!]! = true
      · rw [ite_of_false (by rw [hd]; decide)] at hf
        cases hf
        refine ⟨⟨⟨S, o, t + 1⟩, h.reach.tail (ScanStep.skip S o t ht hd), ht, h.lenL0,
          h.arr, h.untouched, h.size, h.csSize, h.cs, h.csSelf, by rw [h.pos]; rfl⟩, ?_,
          fun _ hr => hr⟩
        have h1 := h.pos
        have h2 := hW.1
        dsimp only at h1 h2
        show capS + B0 - (b.2.2 + 1) < capS + B0 - b.2.2
        omega
      · have hd' : bigDone[col w S[t]!]! = false := by simpa using hd
        rw [ite_of_true (by rw [hd']; decide)] at hf
        cases hf
        by_cases hcs : col w S[t]! = ss
        · have hstep := ScanStep.self (pred := pred w.size) (col := col w)
            (done := fun c => bigDone[c]!) S o t ht hd' hcs
          have hW' := hcap _ (h.reach.tail hstep)
          have hS : S.length < capS := by
            have := hW'.1
            simp only [List.length_append, List.length_singleton] at this
            omega
          have hpos : b.2.1[col w S[t]!]! = ly.rpos S.length := by
            rw [hcs, h.csSelf, hr]
          refine ⟨⟨⟨S ++ [pred w.size S[t]!], o, t + 1⟩, h.reach.tail hstep, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ hr => hr⟩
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
          · have h1 := h.pos
            have h2 := hW.1
            dsimp only at h1 h2
            show capS + B0 - (b.2.2 + 1) < capS + B0 - b.2.2
            omega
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
          refine ⟨⟨⟨S, Function.update o (col w S[t]!) (o (col w S[t]!) ++ [pred w.size S[t]!]),
            t + 1⟩, h.reach.tail hstep, ht, h.lenL0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
            fun _ hr => hr⟩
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
          · have h1 := h.pos
            have h2 := hW.1
            dsimp only at h1 h2
            show capS + B0 - (b.2.2 + 1) < capS + B0 - b.2.2
            omega
    · rw [ite_of_false hlt] at hf
      cases hf

/-! ### The backward scan -/

/-- The state `s = (p, copyEnd, j)` of the backward scan (`blocksort.c:929-934`) is the scan
state `st`, reached from the stream `L0` kept from the place `B1 - 1` down: `p` holds the lists
where `ly` keeps them and is `p0` elsewhere, `copyEnd[c]` is the last free place of the small
bucket `[c, ss]` (below its end `E c`, by what was written), `copyEnd[ss]` the place below the
stream, and `j` the place of the next entry read. The cursors are `Int`, as in C. -/
structure BwdRel (w : ByteArray) (bigDone : Array Bool) (ss B1 : Nat) (E : Nat → Nat)
    (L0 : List Nat) (ly : Layout ss capS capC) (p0 : Array Nat)
    (s : Array Nat × Array Int × Int) (st : ScanState) : Prop where
  /-- the scan state is reached from `L0` -/
  reach : Reach w bigDone ss L0 st
  /-- no more entries were read than there are -/
  tle : st.t ≤ st.stream.length
  /-- the stream starts with `L0` -/
  lenL0 : L0.length ≤ st.stream.length
  /-- the rotation map holds the lists -/
  arr : ArrRel ly st s.1
  /-- the rotation map is `p0` where nothing was written -/
  untouched : Untouched ly L0.length st s.1 p0
  /-- the rotation map has its size -/
  size : s.1.size = ly.bound
  /-- `copyEnd` has an entry per byte -/
  ceSize : s.2.1.size = 256
  /-- `copyEnd[c]` is the last free place of `[c, ss]` -/
  ce : ∀ c, c < 256 → c ≠ ss → s.2.1[c]! = (E c : Int) - 1 - (st.out c).length
  /-- `copyEnd[ss]` is the place below the stream -/
  ceSelf : s.2.1[ss]! = (B1 : Int) - 1 - st.stream.length
  /-- `j` is the place of the next entry read -/
  pos : s.2.2 = (B1 : Int) - 1 - st.t

variable {B1 : Nat} {E : Nat → Nat}

/-- The backward scan (`Model.bwdScan`) ends, and ends in a state that is a scan state with
every entry of the stream read. The places must be where `ly` says, below `B1` and the ends
`E c`, and every scan state reached must fit them (`Within`). -/
theorem bwdScan_spec (hw : 0 < w.size) (hB : capS ≤ B1) (hE : ∀ c, c < 256 → c ≠ ss → capC c ≤ E c)
    (hr : ∀ i, i < capS → ly.rpos i = B1 - 1 - i)
    (hwp : ∀ c i, c < 256 → c ≠ ss → i < capC c → ly.wpos c i = E c - 1 - i)
    (hcap : ∀ st, Reach w bigDone ss L0 st → Within ss capS capC st)
    (s : Array Nat × Array Int × Int) (st : ScanState)
    (h : BwdRel w bigDone ss B1 E L0 ly p0 s st) :
    ∃ st', BwdRel w bigDone ss B1 E L0 ly p0
      (Model.bwdScan w w.size bigDone ss s.1 s.2.1 s.2.2) st' ∧
      st'.t = st'.stream.length := by
  unfold Model.bwdScan
  refine forIn_loop_rel (fun b => ∃ st, BwdRel w bigDone ss B1 E L0 ly p0 b st)
    (fun _ r => ∃ st, BwdRel w bigDone ss B1 E L0 ly p0 r st ∧ st.t = st.stream.length)
    (fun b => (b.2.2 + 1 + capS - B1).toNat) _ ?_ ?_ _ ⟨st, h⟩
  · intro b v ⟨st, h⟩ hf
    by_cases hlt : b.2.2 > b.2.1[ss]!
    · rw [ite_of_true hlt] at hf
      split at hf <;> cases hf
    · rw [ite_of_false hlt] at hf
      cases hf
      refine ⟨st, h, ?_⟩
      have := h.tle
      rw [h.pos, h.ceSelf] at hlt
      omega
  · intro b v ⟨st, h⟩ hf
    by_cases hlt : b.2.2 > b.2.1[ss]!
    · rw [ite_of_true hlt] at hf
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
      rw [hcol, hk] at hf
      by_cases hd : bigDone[col w S[t]!]! = true
      · rw [ite_of_false (by rw [hd]; decide)] at hf
        cases hf
        refine ⟨⟨⟨S, o, t + 1⟩, h.reach.tail (ScanStep.skip S o t ht hd), ht, h.lenL0,
          h.arr, h.untouched, h.size, h.ceSize, h.ce, h.ceSelf, ?_⟩, ?_, fun _ hr => hr⟩
        · show b.2.2 - 1 = (B1 : Int) - 1 - ((t + 1 : Nat) : Int)
          rw [h.pos]
          dsimp only
          omega
        · have h1 := h.pos
          dsimp only at h1
          show (b.2.2 - 1 + 1 + capS - B1).toNat < (b.2.2 + 1 + capS - B1).toNat
          omega
      · have hd' : bigDone[col w S[t]!]! = false := by simpa using hd
        rw [ite_of_true (by rw [hd']; decide)] at hf
        cases hf
        by_cases hcs : col w S[t]! = ss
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
          refine ⟨⟨⟨S ++ [pred w.size S[t]!], o, t + 1⟩, h.reach.tail hstep, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ hr => hr⟩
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
          · have h1 := h.pos
            dsimp only at h1
            show (b.2.2 - 1 + 1 + capS - B1).toNat < (b.2.2 + 1 + capS - B1).toNat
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
          refine ⟨⟨⟨S, Function.update o (col w S[t]!) (o (col w S[t]!) ++ [pred w.size S[t]!]),
            t + 1⟩, h.reach.tail hstep, ht, h.lenL0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
            fun _ hr => hr⟩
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
          · have h1 := h.pos
            dsimp only at h1
            show (b.2.2 - 1 + 1 + capS - B1).toNat < (b.2.2 + 1 + capS - B1).toNat
            omega
    · rw [ite_of_false hlt] at hf
      cases hf

end Bzip2.Proofs.Compress.MainSort.Step2Sim

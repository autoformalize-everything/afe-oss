import fn.BZ2_compressBlock.StateInv
import Bzip2.Proofs.Compress.WriteLengths
import Bzip2.Proofs.Compress.WriteSelectors
import Bzip2.Proofs.Compress.WriteSymbols
import Bzip2.Proofs.Compress.Map
import Bzip2.Proofs.Compress.MtfFacts
import Bzip2.Proofs.Compress.MtfSize
import Bzip2.Proofs.Compress.Exact

/-! # Space in arr2 for every prefix of a closing

Count the bits of the Oracle's actual writers. The bound needs only the size
and byte map of the block, independently of its CRC and the sort's pointer.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Oracle.BitIO Bzip2.Oracle.Compress
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (writeBlock closeBlock)
open Bzip2.Proofs.Compress Bzip2.Proofs.Compress.Writer
open Bzip2.Proofs.Compress.Lengths Bzip2.Proofs.Compress.Selectors
open Bzip2.Proofs.Compress.Symbols Bzip2.Proofs.Rle

private theorem flatBound {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    omega

private theorem mapBound (u : Array Bool) : (Map.mapBits u).length ≤ 272 := by
  unfold Map.mapBits
  rw [List.length_append, List.length_map, List.length_range]
  rw [show 272 = 16 + 256 by rfl]
  apply Nat.add_le_add_left
  refine (flatBound _ _ 16 ?_).trans (by simp)
  intro i _
  split <;> simp

private theorem selectorBound {g : Nat} {sel : List Nat} (hg : g ≤ 6)
    (hs : sel.length ≤ 18002) (hv : ∀ i ∈ sel, i < g) :
    (selBits g sel).length ≤ 18 + 6 * 18002 := by
  have h := positions_lt sel (List.range g) (fun i hi => List.mem_range.mpr (hv i hi))
  simp only [List.length_range] at h
  simp only [selBits, List.length_append, bsW.length_written]
  apply Nat.add_le_add_left
  refine (flatBound _ _ 6 ?_).trans (by rw [length_positions]; omega)
  intro p hp
  have := h p hp
  simp [unary]
  omega

private theorem lensBound (xs : List Nat) (c : Nat) (hc : c ≤ 17)
    (hx : ∀ x ∈ xs, x ≤ 17) : (lensBits c xs).length ≤ 35 * xs.length := by
  induction xs generalizing c with
  | nil => simp [lensBits]
  | cons x xs ih =>
    have h := hx x (List.mem_cons_self ..)
    have := ih x h (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simp only [lensBits, List.length_append, length_deltaBits, List.length_cons, List.length_nil]
    split <;> omega

private theorem tablesBound {ts : List (List Nat)} (hg : ts.length ≤ 6)
    (ht : ∀ t ∈ ts, t.length ≤ 258 ∧ ∀ x ∈ t, x ≤ 17) :
    (tablesBits ts).length ≤ 6 * (5 + 35 * 258) := by
  rw [tablesBits, ← List.flatMap_def]
  refine (flatBound _ _ (5 + 35 * 258) ?_).trans (by omega)
  intro t h
  obtain ⟨hs, hx⟩ := ht _ h
  have hc : t.headD 0 ≤ 17 := by
    cases t with
    | nil => decide
    | cons x xs => exact hx x (List.mem_cons_self ..)
  rw [tableBits, List.length_append, bsW.length_written]
  have := lensBound _ _ hc hx
  omega

private theorem getBound {α : Type} [Inhabited α] (P : α → Prop)
    (h0 : P default) (xs : List α) (h : ∀ x ∈ xs, P x) (i : Nat) : P xs[i]! := by
  by_cases hi : i < xs.length
  · rw [getElem!_pos xs i hi]
    exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg xs i hi]
    exact h0

private theorem symbolsBound (ts : List (List Nat)) (sel xs : List Nat)
    (ht : ∀ t ∈ ts, ∀ x ∈ t, x ≤ 17) :
    (symBits ts sel xs).length ≤ 17 * xs.length := by
  refine (flatBound _ _ 17 ?_).trans (by rw [List.length_range])
  intro i _
  rw [length_codeword]
  have h := getBound (fun t : List Nat => ∀ x ∈ t, x ≤ 17)
    (by change ∀ x ∈ ([] : List Nat), x ≤ 17; simp) ts ht sel[i / 50]!
  generalize ts[sel[i / 50]!]! = t at h ⊢
  rw [List.getD]
  cases he : t[xs[i]!]? with
  | none => exact Nat.zero_le _
  | some x => exact h x (List.mem_of_getElem? he)

/-- A bound on the change in bit length, composable at any initial alignment. -/
private def Growth (f : BitWriter → BitWriter) (n : Nat) : Prop :=
  ∀ w, WF w → WF (f w) ∧ (f w).bitLen ≤ w.bitLen + n ∧ view w <+: view (f w)

private theorem growth {f : BitWriter → BitWriter} {xs : List Bool} (h : Writes f xs)
    {n : Nat} (hn : xs.length ≤ n) : Growth f n := by
  intro w hw
  obtain ⟨hw', e⟩ := h w hw
  refine ⟨hw', ?_, xs, e.symm⟩
  rw [← view_length, e, List.length_append, view_length]
  omega

private theorem Growth.comp {f g : BitWriter → BitWriter} {a b : Nat}
    (hf : Growth f a) (hg : Growth g b) : Growth (fun w => g (f w)) (a + b) := by
  intro w hw
  obtain ⟨h1, h2, p⟩ := hf w hw
  obtain ⟨h3, h4, q⟩ := hg _ h1
  exact ⟨h3, by dsimp only; omega, p.trans q⟩

private theorem bytesGrowth (bs : Array UInt8) :
    Growth (fun w => Stream.writeBytes w bs) (8 * bs.size) :=
  growth (writes_writeBytes bs) ((flatBound _ _ 8
    (fun _ _ => (bsW.length_written _ _).le)).trans (by simp))

private theorem uintGrowth (x : UInt32) : Growth (fun w => Stream.writeUInt32 w x) 32 :=
  growth (writes_writeUInt32 x) (bsW.length_written _ _).le

private theorem payload (xs : Array UInt16) (a : Nat) (ha : 2 ≤ a) (ha' : a ≤ 258)
    (hpos : 0 < xs.size) (hs : xs.size ≤ 900001) (hv : ∀ x ∈ xs.toList, x.toNat < a) :
    let t := Huffman.choose xs a
    Growth (fun w => Stream.writeSymbols (Stream.writeLengths (Stream.writeSelectors w t) t) xs t)
      (18 + 6 * 18002 + 6 * (5 + 35 * 258) + 17 * xs.size) := by
  let t := Huffman.choose xs a
  have hg : t.nGroups ≤ 6 := (choose_nGroups xs a).2
  obtain ⟨hsize, hsel⟩ := choose_selector xs a hpos
  have hn : t.selector.toList.length ≤ 18002 := by
    rw [Array.length_toList, show t.selector.size = _ from hsize]
    omega
  obtain ⟨he, ht⟩ := Bzip2.Proofs.Huffman.choose_lengths xs a ha ha'
  have hl : ∀ l ∈ t.len.toList, l.size ≤ 258 ∧ ∀ x ∈ l.toList, x ≤ 17 := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hl)
    rw [← getElem!_pos _ i hi]
    obtain ⟨hlen, hx, _⟩ := ht i (by rw [← he]; exact hi)
    exact ⟨hlen.le.trans ha', fun x h => (hx x (Array.mem_toList_iff.mp h)).2⟩
  have hts : ∀ l ∈ t.len.toList.map Array.toList, l.length ≤ 258 ∧ ∀ x ∈ l, x ≤ 17 := by
    intro l hm
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hm
    simpa only [Array.length_toList] using hl _ hl'
  have hcount : (t.len.toList.map Array.toList).length ≤ 6 := by
    rw [List.length_map, Array.length_toList, show t.len.size = _ from he]
    exact hg
  have h1 := growth (WriteSelectors.writes_writeSelectors t (by omega)
    (by rw [Array.length_toList] at hn; omega) hsel) (selectorBound hg hn hsel)
  have h2 := growth (WriteLengths.writes_writeLengths t (fun l hm x hx =>
    Nat.lt_of_le_of_lt ((hl l hm).2 x hx) (by decide))) (tablesBound hcount hts)
  have h3 := growth (WriteSymbols.writes_writeSymbols xs a ha ha' hv hsel)
    (symbolsBound _ _ _ (fun l hm => (hts l hm).2))
  rw [List.length_map, Array.length_toList] at h3
  exact (h1.comp h2).comp h3


variable {s : State}

private theorem lastColumn (b : ByteArray) (wf : Nat) :
    (ExactBwt.bwt b wf).1.data.toList = Bzip2.Spec.Bwt.bwt b.data.toList := by
  rw [← (Bzip2.Proofs.Bwt.bwt_eq_spec b).1]
  unfold ExactBwt.bwt
  simp only [Id.run]
  split <;> rfl

/-- The sort's last column is as long as the block. -/
theorem column_size (b : ByteArray) (wf : Nat) : (ExactBwt.bwt b wf).1.size = b.size := by
  have e := congrArg List.length (lastColumn b wf)
  rw [Bzip2.Proofs.Bwt.Rotations.length_bwt] at e
  simpa using e

/-- The symbols of the block (`generateMTFValues`). -/
def blockSyms (s : State) : Mtf.MtfResult :=
  Mtf.generateMtf (ExactBwt.bwt s.rl.block s.workFactor).1 s.rl.inUse

/-- What `sendMTFValues` writes for the block (`compress.c:494-598`). -/
def writePayload (s : State) (w : BitWriter) : BitWriter :=
  let t := Huffman.choose (blockSyms s).syms ((blockSyms s).nInUse + 2)
  Stream.writeSymbols (Stream.writeLengths (Stream.writeSelectors
    (Stream.writeMap w s.rl.inUse) t) t) (blockSyms s).syms t

/-- At most 272 bits for the map, then the selector header, selectors, six tables and at most
nblock + 1 codes. -/
private theorem payloadGrowth (h : Inv s) :
    Growth (writePayload s)
      (272 + (18 + 6 * 18002 + 6 * (5 + 35 * 258) + 17 * (s.rl.block.size + 1))) := by
  let last := (ExactBwt.bwt s.rl.block s.workFactor).1
  let mt := Mtf.generateMtf last s.rl.inUse
  have he : last.data.toList = Bzip2.Spec.Bwt.bwt s.rl.block.data.toList :=
    lastColumn _ _
  have hsize : last.size = s.rl.block.size := by
    have e := congrArg List.length he
    rw [Bzip2.Proofs.Bwt.Rotations.length_bwt] at e
    simpa using e
  have hm : ∀ x ∈ last.data.toList, s.rl.inUse[x.toNat]! = true := by
    intro x hx
    rw [he] at hx
    exact (h.used x).mpr (Exact.mem_of_mem_bwt _ _ hx)
  have hsy : mt.syms.size ≤ s.rl.block.size + 1 :=
    hsize ▸ MtfSize.size_syms_le last _ hm
  obtain ⟨ha, P, hp, hlt⟩ := MtfFacts.generateMtf_facts last _ hm
  have hpos : 0 < mt.syms.size := by
    have e := congrArg List.length hp
    simp only [List.length_map, Array.length_toList, List.length_append, List.length_singleton] at e
    change 0 < (Mtf.generateMtf last s.rl.inUse).syms.size
    omega
  have ha' : mt.nInUse ≤ 256 := ha.le.trans (MtfEncode.length_usedOf_le _)
  have hv : ∀ x ∈ mt.syms.toList, x.toNat < mt.nInUse + 2 := by
    intro x hx
    have e : x.toNat ∈ mt.syms.toList.map UInt16.toNat := List.mem_map.mpr ⟨_, hx, rfl⟩
    dsimp only [mt] at e ⊢
    rw [hp, List.mem_append, List.mem_singleton] at e
    rw [ha]
    rcases e with hx | hx
    · have := hlt _ hx
      omega
    · omega
  have hpayload := payload mt.syms (mt.nInUse + 2) (by omega) (by omega) hpos
    (by have := h.level; have := h.blockSize; omega) hv
  have all := (growth (Map.writes_writeMap s.rl.inUse) (mapBound _)).comp hpayload
  intro w hw
  obtain ⟨hw', hwlen, pre⟩ := all w hw
  exact ⟨hw', hwlen.trans (by omega), pre⟩

/-- The payload comes after the bits before it. -/
theorem payload_prefix (h : Inv s) {w : BitWriter} (hw : WF w) :
    view w <+: view (writePayload s w) := (payloadGrowth h w hw).2.2

/-- The block's writer up to the BWT pointer (`compress.c:632-650`). -/
def writeIntro (s : State) (w : BitWriter) : BitWriter :=
  ((Stream.writeUInt32 (Stream.writeBytes w #[0x31, 0x41, 0x59, 0x26, 0x53, 0x59])
    s.rl.toBlock.crc).writeBit false).writeBits 24
      (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32

/-- 105 bits through origPtr. -/
private theorem introGrowth (s : State) : Growth (writeIntro s) 105 := by
  have hmagic := bytesGrowth #[0x31, 0x41, 0x59, 0x26, 0x53, 0x59]
  have hbit := growth (writes_writeBit false) (show [false].length ≤ 1 by decide)
  have hptr := growth (writes_writeBits 24 (by decide)
    (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32) (bsW.length_written _ _).le
  have all := ((hmagic.comp (uintGrowth s.rl.toBlock.crc)).comp hbit).comp hptr
  rw [show (#[0x31, 0x41, 0x59, 0x26, 0x53, 0x59] : Array UInt8).size = 6 by rfl] at all
  exact all

theorem intro_bitLen (s : State) {w : BitWriter} (hw : WF w) :
    WF (writeIntro s w) ∧ (writeIntro s w).bitLen ≤ w.bitLen + 105 :=
  ⟨(introGrowth s w hw).1, (introGrowth s w hw).2.1⟩

/-- The block's first fields come after the bits before them. -/
theorem intro_prefix (s : State) {w : BitWriter} (hw : WF w) :
    view w <+: view (writeIntro s w) := (introGrowth s w hw).2.2

theorem writeBlock_eq (s : State) (w : BitWriter) :
    (writeBlock s.workFactor w s.rl.toBlock).1 = writePayload s (writeIntro s w) := rfl

/-- 105 bits through origPtr, then the payload. -/
private theorem blockGrowth (h : Inv s) :
    Growth (fun w => (writeBlock s.workFactor w s.rl.toBlock).1)
      (105 + 272 + (18 + 6 * 18002 + 6 * (5 + 35 * 258) + 17 * (s.rl.block.size + 1))) := by
  intro w hw
  obtain ⟨hw', hwlen, pre⟩ := ((introGrowth s).comp (payloadGrowth h)) w hw
  exact ⟨hw', hwlen.trans (by omega), pre⟩

/-- The writer and last call width just before the optional trailer. -/
def body (s : State) : BitWriter × Nat :=
  let head := if s.blockNo = 1 then
    Stream.writeBytes s.bits #[0x42, 0x5a, 0x68, (0x30 + s.level).toUInt8] else s.bits
  if 0 < s.rl.block.size then writeBlock s.workFactor head s.rl.toBlock
  else (head, if s.blockNo = 1 then 8 else 0)

def combined (s : State) : UInt32 :=
  if 0 < s.rl.block.size then Bzip2.Oracle.Crc.combine s.combinedCRC s.rl.toBlock.crc
  else s.combinedCRC

/-- All the bits, including those pending on entry, before the split
into output and retained bits or the final zero padding. -/
def closingWriter (s : State) (last : Bool) : BitWriter :=
  if last then Stream.writeUInt32
    (Stream.writeBytes (body s).1 #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]) (combined s)
  else (body s).1

/-- Identify the counted writer in the streaming Oracle's actual closing. -/
theorem closing_eq (s : State) (last : Bool) :
    closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl last =
      let w := closingWriter s last
      let k := (body s).2
      if last then ⟨w.finish, {}, combined s⟩
      else if k == 0 then ⟨.empty, w, combined s⟩
      else
        let r := (w.bitLen - k) / 8
        ⟨w.buf.extract 0 r, { w with buf := w.buf.extract r w.buf.size }, combined s⟩ := by
  unfold closeBlock closingWriter body combined
  cases last <;> by_cases h : s.blockNo = 1 <;> by_cases hn : 0 < s.rl.block.size <;>
    simp only [Id.run, beq_iff_eq, h, hn, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem trailerGrowth (c : UInt32) :
    Growth (fun w => Stream.writeUInt32
      (Stream.writeBytes w #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]) c) 80 := by
  have ht := (bytesGrowth #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]).comp (uintGrowth c)
  rw [show (#[0x17, 0x72, 0x45, 0x38, 0x50, 0x90] : Array UInt8).size = 6 by rfl] at ht
  exact ht

theorem Inv.closing_bound (h : Inv s) (last : Bool) :
    WF (closingWriter s last) ∧ view s.bits <+: view (closingWriter s last) ∧
      (closingWriter s last).bitLen ≤ 32 + 32 + 105 + 272 + 18 + 6 * 18002 +
        6 * (5 + 35 * 258) + 17 * (s.rl.block.size + 1) + 80 := by
  let head := if s.blockNo = 1 then
    Stream.writeBytes s.bits #[0x42, 0x5a, 0x68, (0x30 + s.level).toUInt8] else s.bits
  have hh : WF head ∧ view s.bits <+: view head ∧ head.bitLen ≤ 64 := by
    unfold head
    split
    · have g : Growth (fun w => Stream.writeBytes w
          #[0x42, 0x5a, 0x68, (0x30 + s.level).toUInt8]) 32 :=
        bytesGrowth #[0x42, 0x5a, 0x68, (0x30 + s.level).toUInt8]
      obtain ⟨hw, hl, hp⟩ := g _ h.wf
      exact ⟨hw, hp, hl.trans (Nat.add_le_add_right h.pending _)⟩
    · exact ⟨h.wf, List.prefix_rfl, h.pending.trans (by decide)⟩
  have hb : WF (body s).1 ∧ view s.bits <+: view (body s).1 ∧
      (body s).1.bitLen ≤
      64 + (105 + 272 + (18 + 6 * 18002 + 6 * (5 + 35 * 258) + 17 * (s.rl.block.size + 1))) := by
    unfold body
    dsimp only
    split
    · obtain ⟨hw, hl, hp⟩ := blockGrowth h head hh.1
      exact ⟨hw, hh.2.1.trans hp, hl.trans (Nat.add_le_add_right hh.2.2 _)⟩
    · exact ⟨hh.1, hh.2.1, hh.2.2.trans (Nat.le_add_right ..)⟩
  have hl := hb.2.2
  unfold closingWriter
  split
  · obtain ⟨hw, he, hp⟩ := trailerGrowth (combined s) _ hb.1
    exact ⟨hw, hb.2.1.trans hp, he.trans (by omega)⟩
  · exact ⟨hb.1, hb.2.1, by omega⟩

/-- A prefix may stop inside any field. Even rounding up, the bytes
fit after the block (`compress.c:619`) and their count fits signed Int32. -/
theorem Inv.prefix_room (h : Inv s) {last : Bool} {w : BitWriter}
    (hp : view w <+: view (closingWriter s last)) :
    s.rl.block.size + (w.bitLen + 7) / 8 ≤ capacity s.level ∧
      (w.bitLen + 7) / 8 < 2 ^ 31 := by
  have hc := (h.closing_bound last).2.2
  have hw := hp.length_le
  rw [view_length, view_length] at hw
  have := h.level
  have := h.blockSize
  unfold capacity
  constructor <;> omega

/-- Exactly the whole bytes that bsNEEDW can move (`compress.c:60-66`). -/
theorem Inv.bsW_room (h : Inv s) {last : Bool} {Z : List UInt8} {buff : BitVec 32} {live : Nat}
    (hp : view (bsW.writer Z buff live) <+: view (closingWriter s last)) :
    s.rl.block.size + Z.length + live / 8 ≤ capacity s.level ∧
      Z.length + live / 8 < 2 ^ 31 := by
  have hr := h.prefix_room hp
  rw [writer_length] at hr
  constructor <;> omega

theorem Inv.output_room (h : Inv s) (last : Bool) :
    s.rl.block.size + (s.compressBlock last).zbits.size ≤ capacity s.level ∧
      (s.compressBlock last).zbits.size < 2 ^ 31 := by
  have hr := h.prefix_room (last := last) (w := closingWriter s last) List.prefix_rfl
  let w := closingWriter s last
  have hsize : (s.compressBlock last).zbits.size ≤ (w.bitLen + 7) / 8 := by
    have hw := (h.closing_bound last).1.1
    simp only [State.compressBlock, closing_eq, BitWriter.bitLen, BitWriter.finish, w]
    split_ifs <;> simp <;> omega
  unfold w at hsize
  constructor <;> omega

end Bzip2.Bridge.Fn.BZ2_compressBlock

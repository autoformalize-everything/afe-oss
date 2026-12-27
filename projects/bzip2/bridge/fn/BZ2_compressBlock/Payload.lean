import fn.BZ2_compressBlock.Symbols
import fn.sendMTFValues.Spec

/-! # The block's payload: the call of `sendMTFValues`

`run_payload` runs the block from its magic to the trailer (`compress.c:632-653`): the memory then
holds the Oracle's writer `writeBlock`, with the whole bytes before its last code in `zbits`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (WF view)

/-- The counts `generateMTFValues` leaves in `mtfFreq` are those `sendMTFValues` reads. -/
theorem symbolFreq_count (a : Array UInt16) (n v : Nat) (hv : v < n) :
    (Bzip2.Proofs.Huffman.Choose.symbolFreq a n)[v]! =
      (a.toList.map UInt16.toNat).count v := by
  rw [sendMTFValues.symbolFreq_eq_fold]
  have key : ∀ (l : List UInt16) (acc : Array Nat), v < acc.size →
      (l.foldl (fun acc s => acc.modify s.toNat (· + 1)) acc)[v]! =
        acc[v]! + (l.map UInt16.toNat).count v := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x l ih =>
      intro acc ha
      rw [List.foldl_cons, ih _ (by simpa using ha), List.map_cons, List.count_cons,
        getElem!_pos _ v (by simpa using ha), getElem!_pos _ v ha, Array.getElem_modify]
      by_cases hx : x.toNat = v
      · simp [hx]
        omega
      · simp [hx]
  rw [key _ _ (by simpa using hv), getElem!_pos _ v (by simpa using hv)]
  simp

/-- At most 64 bits come before the block (`compress.c:622-628`). -/
theorem head_bitLen {s : State} (h : Inv s) :
    (head s).bitLen ≤ 64 := by
  have hp := h.pending
  unfold head
  split
  · rename_i hb
    have e := (Bzip2.Proofs.Compress.Writer.writes_writeBytes
      #[0x42, 0x5a, 0x68, (0x30 + s.level).toUInt8] s.bits h.wf).2
    have l := congrArg List.length e
    rw [view_length, List.length_append, view_length] at l
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, bsW.length_written,
      List.length_nil] at l
    omega
  · omega

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {w : BitWriter}

/-- The relation while a block is written, moved to a memory with other bytes. -/
theorem Rep.moved {glob : String → Ptr} {os ob : Obj} {Z Z' : List UInt8} {buff buff' : BitVec 32}
    {live live' : Nat} {w' : BitWriter} (r : Rep glob L s m os ob (.writing w Z buff live))
    {m' : Mem} {a b : Array Byte} (ho : Others glob L s.level m')
    (hs : m'[L.state.block]? = some { os with bytes := a }) (ha : a.size = os.bytes.size)
    (hb : m'[L.arr2.block]? = some { ob with bytes := b }) (hsb : b.size = ob.bytes.size)
    (keep : ∀ i, i < L.state.offset + 668 →
      ¬ (L.state.offset + 116 ≤ i ∧ i < L.state.offset + 120) →
      ¬ (L.state.offset + 124 ≤ i ∧ i < L.state.offset + 128) →
      ¬ (L.state.offset + 384 ≤ i ∧ i < L.state.offset + 648) → a[i]! = os.bytes[i]!)
    (hw : Writing L s a b w' Z' buff' live') :
    Rep glob L s m' { os with bytes := a } { ob with bytes := b } (.writing w' Z' buff' live') := by
  have hf := r.sroom.fits
  have k (d n : Nat) (hn : d + n ≤ 668)
      (hd : d + n ≤ 116 ∨ (120 ≤ d ∧ d + n ≤ 124) ∨ 652 ≤ d) :
      readBytes a (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi =>
      keep _ (by omega) (by omega) (by omega) (by omega)
  exact {
    apart := r.apart
    others := ho
    state := hs
    block := hb
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by simp [ha, r.sroom.fits]⟩
    broom := ⟨r.broom.live, r.broom.writable, r.broom.aligned, by simp [hsb, r.broom.fits]⟩
    fixed := Fixed.frame r.fixed fun d n hn hd => k d n hn (by omega)
    nblock := (k 108 4 (by decide) (by decide)).trans r.nblock
    contents := hw }

/-- The memory `generateMTFValues` leaves still holds the writer. -/
theorem At.coded {m' : Mem} {k : Nat} (a : At E L s m w k) (hc : Coded L s m m') :
    At E L s m' w k := by
  have ap := a.apart
  obtain ⟨hroom, os, ob, Z, buff, live, r, hz⟩ := a
  obtain ⟨B, b1, b2, b3, -⟩ := hc.state os r.state
  obtain ⟨op, p1, rp⟩ := r.others.arr1
  obtain ⟨P, c1, c2, -⟩ := hc.arr1 op p1
  have hf := r.sroom.fits
  have hd := ap.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  have lt {b : Nat} {o : Obj} (h : m[b]? = some o) := bsW.lt_size_of_get? h
  have kp (i : Nat) (hi : i ∈ [L.stream.block, L.ftab.block, L.table.block]) {o : Obj}
      (h : m[i]? = some o) : m'[i]? = some o := by
    refine (hc.other i (lt h) (ap.other i ?_).1 ?_).trans h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hd.1.1
      · exact Ne.symm hd.2.1.1
      · exact Ne.symm hd.2.1.2
  have rd (d n : Nat) (hn : d + n ≤ 668)
      (hd : d + n ≤ 124 ∨ (128 ≤ d ∧ d + n ≤ 384) ∨ 640 ≤ d) :
      readBytes B (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi =>
      b3 _ (by omega) (by omega) (by omega)
  obtain ⟨o1, q1, r1⟩ := r.others.stream
  obtain ⟨o2, q2, r2⟩ := r.others.ftab
  obtain ⟨o3, r3⟩ := r.others.table
  have hb : m'[L.arr2.block]? = some { ob with bytes := ob.bytes } :=
    (hc.other _ (lt r.block) ap.arrays (ap.other L.arr1.block (by simp)).2.symm).trans r.block
  refine ⟨hroom.of_same hc.same, _, _, Z, buff, live,
    r.moved (m' := m') ⟨⟨o1, kp _ (by simp) q1, r1⟩,
      ⟨_, c1, ⟨rp.live, rp.writable, rp.aligned, by simp [c2, rp.fits]⟩⟩,
      ⟨o2, kp _ (by simp) q2, r2⟩, ⟨o3, { r3 with obj := kp _ (by simp) r3.obj }⟩⟩
      b1 b2 hb rfl (fun i h1 _ h2 h3 => b3 i h1 h2 (by omega)) ?_, hz⟩
  exact {
    ptr := (rd 80 8 (by decide) (by decide)).trans x.ptr
    numZ := (rd 116 4 (by decide) (by decide)).trans x.numZ
    data := x.data
    buffer := ⟨(rd 640 4 (by decide) (by decide)).trans x.buffer.buff_bytes,
      (rd 644 4 (by decide) (by decide)).trans x.buffer.live_bytes, x.buffer.bound, x.buffer.low⟩
    writer := x.writer }

/-- The call of `sendMTFValues` for the block. -/
def sent (L : Layout) (s : State) (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    sendMTFValues.Call where
  sb := L.state.block
  so := L.state.offset
  vb := L.arr1.block
  vo := L.arr1.offset
  zb := L.arr2.block
  zo := L.z s
  mtfv := (blockSyms s).syms
  nInUse := (blockSyms s).nInUse
  inUse i := s.rl.inUse[i]!
  verbosity := L.verbosity
  Z := Z
  buff := buff
  live := live

theorem sent_inUse (h : Inv s) (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    sendMTFValues.inUseArr (sent L s Z buff live) = s.rl.inUse := by
  apply Array.ext
  · simp [sendMTFValues.inUseArr, h.flags]
  · intro i h1 h2
    simp only [sendMTFValues.inUseArr, Array.getElem_map, Array.getElem_range, sent]
    exact getElem!_pos _ i h2

theorem sent_write (h : Inv s) (Z : List UInt8) (buff : BitVec 32) (live : Nat) (w : BitWriter) :
    sendMTFValues.blockWrite (sent L s Z buff live)
      (Huffman.choose (blockSyms s).syms ((blockSyms s).nInUse + 2)) w = writePayload s w := by
  unfold sendMTFValues.blockWrite writePayload
  rw [sent_inUse h]
  rfl

/-- The call meets what `sendMTFValues` needs, after `generateMTFValues` (`compress.c:651`). -/
theorem sent_pre {m' : Mem} (a : At E L s m w 24) (h : Inv s) (hn : 0 < s.rl.block.size)
    (hs : Sorted L s m) (hc : Coded L s m m') (hq : L.verbosity.toInt < 2)
    (hw : w.bitLen ≤ 169) {os ob : Obj} {Z : List UInt8} {buff : BitVec 32} {live : Nat}
    (r : Rep E.glob L s m' os ob (.writing w Z buff live)) :
    sendMTFValues.Hyps m' (sent L s Z buff live) ∧ sendMTFValues.Room m' (sent L s Z buff live) := by
  have ap := a.apart
  have hsize := a.size
  obtain ⟨-, os0, ob0, Z0, buff0, live0, r0, -⟩ := a
  obtain ⟨os1, ob1, op1, e1, -, e3, -, fl, -⟩ := hs
  obtain ⟨B, b1, b2, b3, bn, bu, bf⟩ := hc.state os1 e1
  obtain ⟨P, p1, p2, p3⟩ := hc.arr1 op1 e3
  rw [r.state] at b1
  have eb : os.bytes = B := by rw [Option.some.inj b1]
  obtain ⟨op, q1, rp⟩ := r.others.arr1
  rw [p1] at q1
  cases q1
  have hbs := h.blockSize
  have hlev := h.level
  have hf := r.sroom.fits
  have hbf := r.broom.fits
  have hpf := rp.fits
  have hpa := rp.aligned
  dsimp only at hpf
  have hpos := hc.pos
  have hle := hc.le
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  have f : Fixed L { s with combinedCRC := combined s } os.bytes := r.fixed
  have es : sendMTFValues.bytesOf m' L.state.block = os.bytes := sendMTFValues.bytesOf_eq r.state
  have ez : sendMTFValues.bytesOf m' L.arr2.block = ob.bytes := sendMTFValues.bytesOf_eq r.block
  have ev : sendMTFValues.bytesOf m' L.arr1.block = P := sendMTFValues.bytesOf_eq p1
  have hin : (blockSyms s).nInUse = ((List.range 256).filter fun i => s.rl.inUse[i]!).length := by
    rw [hc.used, (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1]
    simp [Bzip2.Proofs.Rle.MtfEncode.usedOf]
  have hin' : (blockSyms s).nInUse ≤ 256 := by
    rw [hin]
    exact (List.length_filter_le _ _).trans (by simp)
  have hlen := congrArg BitWriter.bitLen x.writer
  rw [writer_length] at hlen
  have hzl : L.z s + Z.length ≤ ob.bytes.size := by
    unfold Layout.z
    unfold capacity at hbf
    omega
  constructor
  · exact {
      s_obj := ⟨os, r.state, r.sroom.live, r.sroom.writable, hf⟩
      s_align := r.sroom.aligned
      mtfv_ptr := by rw [show (sent L s Z buff live).sb = L.state.block from rfl, es]; exact f.mtfv
      v_obj := ⟨_, p1, rp.live, rp.writable, by
        show L.arr1.offset + 2 * (blockSyms s).syms.size ≤ P.size
        omega⟩
      v_align := by show L.arr1.offset % 2 = 0; omega
      mtfv_bytes := fun i hi => by
        rw [show (sent L s Z buff live).vb = L.arr1.block from rfl, ev]
        exact p3 i hi
      zbits_ptr := by rw [show (sent L s Z buff live).sb = L.state.block from rfl, es]; exact x.ptr
      z_obj := ⟨ob, r.block, r.broom.live, r.broom.writable, by
        show L.z s ≤ ob.bytes.size
        omega⟩
      v_ne := (ap.other L.arr1.block (by simp)).1
      z_ne := ap.arrays
      vz_ne := (ap.other L.arr1.block (by simp)).2
      nMTF_pos := hpos
      nMTF_le := by show (blockSyms s).syms.size ≤ 900001; omega
      nMTF_word := by
        rw [show (sent L s Z buff live).sb = L.state.block from rfl, es, eb]; exact bn
      nInUse_le := hin'
      nInUse_count := hin
      nInUse_word := by
        rw [show (sent L s Z buff live).sb = L.state.block from rfl, es, eb]; exact bu
      inUse_bytes := fun i hi => by
        rw [show (sent L s Z buff live).sb = L.state.block from rfl, es, eb]
        exact (b3 (L.state.offset + 128 + i) (by omega) (by omega) (by omega)).trans (fl i hi)
      sym_lt := fun i hi => by
        have hi' : i < (blockSyms s).syms.size := hi
        show ((blockSyms s).syms[i]!).toNat < (blockSyms s).nInUse + 2
        rw [getElem!_pos _ i hi']
        exact hc.lt _ (Array.getElem_mem_toList hi')
      mtfFreq_words := fun v hv => by
        rw [show (sent L s Z buff live).sb = L.state.block from rfl, es, eb,
          symbolFreq_count _ _ _ hv]
        exact bf v hv
      verbosity_lt := hq
      verbosity_word := by
        rw [show (sent L s Z buff live).sb = L.state.block from rfl, es]; exact f.verbosity
      live_le := x.buffer.bound
      buff_low := x.buffer.low
      writer := ⟨⟨os, r.state, by show L.state.offset + 648 ≤ _; omega, x.ptr, x.numZ,
        x.buffer.buff_bytes, x.buffer.live_bytes⟩, ⟨ob, r.block, hzl, x.data⟩⟩ }
  · have hb : sendMTFValues.writeBound (sent L s Z buff live) ≤
        290 + 6 * (((blockSyms s).syms.size + 49) / 50) + 6 * (5 + 258 * 33) +
          17 * (blockSyms s).syms.size := by
      have g := (sendMTFValues.nGroups_bounds (sent L s Z buff live)).2
      have g2 : 5 + (sent L s Z buff live).alpha * 33 ≤ 5 + 258 * 33 := by
        show 5 + ((blockSyms s).nInUse + 2) * 33 ≤ _
        omega
      have g3 := Nat.mul_le_mul g g2
      unfold sendMTFValues.writeBound
      show 290 + 6 * (((blockSyms s).syms.size + 49) / 50) + _ + 17 * (blockSyms s).syms.size ≤ _
      omega
    unfold capacity at hbf
    constructor
    · rw [show (sent L s Z buff live).zb = L.arr2.block from rfl, ez]
      show L.arr2.offset + s.rl.block.size + Z.length +
        (live + sendMTFValues.writeBound (sent L s Z buff live)) / 8 ≤ _
      omega
    · show Z.length + (live + sendMTFValues.writeBound (sent L s Z buff live)) / 8 < _
      omega

/-- **The call of `sendMTFValues`** (`compress.c:652`): the memory then holds the Oracle's writer
after the block. -/
theorem send_call {m' : Mem} (a : At E L s m w 24) (h : Inv s) (hn : 0 < s.rl.block.size)
    (hs : Sorted L s m) (hc : Coded L s m m') (hq : L.verbosity.toInt < 2)
    (hw : w.bitLen ≤ 169) (hsend : sendMTFValues.Spec E (E.call "sendMTFValues")) :
    ∃ m2, (E.call "sendMTFValues" [.ptr L.state.ptr]).run m' = .ok (.void, m2) ∧
      At E L s m2 (writePayload s w) (sendMTFValues.blockLast (sent L s [] 0 0)
        (Huffman.choose (blockSyms s).syms ((blockSyms s).nInUse + 2))) ∧
      (∀ b < m'.size, b ≠ L.state.block → b ≠ L.arr2.block → m2[b]? = m'[b]?) ∧
      Mem.Same m' m2 := by
  have ap := a.apart
  obtain ⟨hroom, os, ob, Z, buff, live, r, -⟩ := a.coded hc
  obtain ⟨hy, hr⟩ := sent_pre a h hn hs hc hq hw r
  obtain ⟨y, m2, hrun, hv, post⟩ := hsend _ m' hroom ⟨sent L s Z buff live, rfl, hy, hr⟩
  subst hv
  obtain ⟨hwr, -, hu⟩ := post _ rfl hy hr
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  have hhi := (sendMTFValues.assert_bounds hy.toInputs).2.2.2.1
  have hsel := (sendMTFValues.assert_bounds hy.toInputs).2.2.2.2.1
  have ltS := bsW.lt_size_of_get? r.state
  have ltB := bsW.lt_size_of_get? r.block
  obtain ⟨A, a1, a2, a3⟩ := hu.old _ os r.state
  obtain ⟨B, b1, b2, b3⟩ := hu.old _ ob r.block
  have hsf := r.sroom.fits
  have other : ∀ b < m'.size, b ≠ L.state.block → b ≠ L.arr2.block → m2[b]? = m'[b]? := by
    intro b hb h1 h2
    have e : m'[b]? = some m'[b] := by simp [hb]
    obtain ⟨X, x1, x2, x3⟩ := hu.old b _ e
    rw [x1, e]
    have : X = m'[b].bytes := by
      apply Array.ext x2
      intro i i1 i2
      have := x3 i (by
        unfold sendMTFValues.callWrites sendMTFValues.InField
        show ¬ (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (b = L.arr2.block ∧ _))
        have h1' : b ≠ (sent L s Z buff live).sb := h1
        simp only [h1', h2, false_and, or_self, not_false_eq_true])
      rwa [getElem!_pos _ i i1, getElem!_pos _ i i2] at this
    rw [this]
  have same : Mem.Same m' m2 := by
    refine same_of_bytes hu.size_le (fun b o ho => ?_) (fun b hb => ?_)
    · obtain ⟨X, x1, x2, -⟩ := hu.old b o ho
      exact ⟨X, x1, x2⟩
    · unfold Mem.stackSize
      cases e : m2[b]? with
      | none => rfl
      | some o => simp [hu.new b o hb e]
  have keep : ∀ i, i < L.state.offset + 668 →
      ¬ (L.state.offset + 116 ≤ i ∧ i < L.state.offset + 120) →
      ¬ (L.state.offset + 640 ≤ i ∧ i < L.state.offset + 648) → A[i]! = os.bytes[i]! := by
    intro i h1 h2 h3
    refine a3 i ?_
    unfold sendMTFValues.callWrites sendMTFValues.InField
    show ¬ ((_ ∧ L.state.offset + 116 ≤ i ∧ i < L.state.offset + 116 + 4) ∨
      (_ ∧ L.state.offset + 640 ≤ i ∧ i < L.state.offset + 640 + 8) ∨
      (_ ∧ L.state.offset + 1704 ≤ i ∧ _) ∨ (_ ∧ L.state.offset + 19706 ≤ i ∧ _) ∨
      (_ ∧ L.state.offset + 37708 ≤ i ∧ _) ∨ (_ ∧ L.state.offset + 39256 ≤ i ∧ _) ∨
      (_ ∧ L.state.offset + 45448 ≤ i ∧ _) ∨ (_ ∧ L.state.offset + 51640 ≤ i ∧ _) ∨
      (L.state.block = L.arr2.block ∧ _))
    have := ap.arrays.symm
    simp only [this, false_and, or_false]
    omega
  obtain ⟨Z', buff', live', ⟨⟨o1, c1, -, -, c4, c5, c6⟩, ⟨o2, d1, -, d3⟩⟩, hl, hlow, hwri,
    hlen⟩ := hwr
  rw [show (sent L s Z buff live).sb = L.state.block from rfl, a1] at c1
  rw [show (sent L s Z buff live).zb = L.arr2.block from rfl, b1] at d1
  cases c1
  cases d1
  have hew : sendMTFValues.blockWrite (sent L s Z buff live) (Huffman.choose
      (sent L s Z buff live).mtfv ((sent L s Z buff live).nInUse + 2))
      (bsW.writer (sent L s Z buff live).Z (sent L s Z buff live).buff
        (sent L s Z buff live).live) = writePayload s w := by
    rw [← x.writer]
    exact sent_write h Z buff live _
  rw [hew] at hwri hlen
  have hoth : Others E.glob L s.level m2 := by
    obtain ⟨⟨t1, u1, v1⟩, ⟨t2, u2, v2⟩, ⟨t3, u3, v3⟩, ⟨t4, v4⟩⟩ := r.others
    have lt {b : Nat} {o : Obj} (h : m'[b]? = some o) := bsW.lt_size_of_get? h
    have kp (i : Nat) (hi : i ∈ [L.stream.block, L.arr1.block, L.ftab.block, L.table.block])
        {o : Obj} (h : m'[i]? = some o) : m2[i]? = some o :=
      (other i (lt h) (ap.other i hi).1 (ap.other i hi).2).trans h
    exact ⟨⟨t1, kp _ (by simp) u1, v1⟩, ⟨t2, kp _ (by simp) u2, v2⟩, ⟨t3, kp _ (by simp) u3, v3⟩,
      ⟨t4, { v4 with obj := kp _ (by simp) v4.obj }⟩⟩
  have hlast : sendMTFValues.blockLast (sent L s [] 0 0)
      (Huffman.choose (blockSyms s).syms ((blockSyms s).nInUse + 2)) ≠ 0 := by
    have hp : 1 ≤ (blockSyms s).syms.size := hc.pos
    have h1 := hsel (((blockSyms s).syms.size - 1) / 50) (by
      show _ < ((blockSyms s).syms.size + 49) / 50
      omega)
    have h2 : ((blockSyms s).syms[(blockSyms s).syms.size - 1]!).toNat <
        (blockSyms s).nInUse + 2 := by
      rw [getElem!_pos (blockSyms s).syms _
        (show (blockSyms s).syms.size - 1 < (blockSyms s).syms.size by omega)]
      exact hc.lt _ (Array.getElem_mem_toList _)
    have h3 := (hhi _ h1 _ h2).1
    exact Nat.ne_of_gt h3
  refine ⟨m2, hrun, ⟨hroom.of_same same, _, _, Z', buff', live',
    r.moved hoth a1 a2 b1 b2 (fun i i1 i2 _ i4 => keep i i1 i2 (by omega)) ?_, ?_⟩, other, same⟩
  · exact {
      ptr := (bsW.readBytes_congr A os.bytes (L.state.offset + 80) 8 (by omega) (by omega)
        fun i hi => keep _ (by omega) (by omega) (by omega)).trans x.ptr
      numZ := c4
      data := d3
      buffer := ⟨c5, c6, hl, hlow⟩
      writer := hwri }
  · rw [ite_neg hlast]
    exact hlen

/-- **From `compress.c:631` to `compress.c:656`** with a block. -/
theorem run_payload {k : Nat} (a : At E L s m (head s) k) (h : Inv s) (hn : 0 < s.rl.block.size)
    (hs : Sorted L s m) (ha1 : L.arr1.offset = 0) (hq : L.verbosity.toInt < 2)
    (hpl : ∀ m', Wrote L s m m' → E.stackPlace m' 256 + 256 < 2 ^ 64)
    (hc : bsPutUChar.Spec E (E.call "bsPutUChar")) (hu : PutUInt32 E (E.call "bsPutUInt32"))
    (hb : bsW.Spec E (E.call "bsW"))
    (hg : generateMTFValues.Spec E (E.call "generateMTFValues"))
    (hsend : sendMTFValues.Spec E (E.call "sendMTFValues")) (v : Bits 8) :
    ∃ m', (bb64 E L.state.ptr v).run m = .ok (.jump (.bb69 L.state.ptr v), m') ∧
      At E L s m' (body s).1 (body s).2 ∧
      (∀ b < m.size, b ≠ L.state.block → b ≠ L.arr1.block → b ≠ L.arr2.block →
        m'[b]? = m[b]?) ∧ Mem.Same m m' := by
  have wf := a.wf
  have wi := intro_bitLen s wf
  have hp : view (writeIntro s (head s)) <+: view (closingWriter s false) := by
    have e : closingWriter s false = writePayload s (writeIntro s (head s)) := by
      show (body s).1 = _
      rw [body_full hn, writeBlock_eq]
    rw [e]
    exact payload_prefix h wi.1
  obtain ⟨m1, a1, s1, k1, hrun⟩ := run_intro a h hs hp hc hu hb v
  obtain ⟨m2, r2, c2⟩ := mtf_call a1 h hn s1 ha1 (hpl _ k1) hg
  have hh := head_bitLen h
  obtain ⟨m3, r3, a3, o3, q3⟩ := send_call a1 h hn s1 c2 hq (by have := wi.2; omega) hsend
  refine ⟨m3, hrun _ _ r2 r3, ?_, fun b hlt n1 n2 n3 => ?_, (k1.same.trans c2.same).trans q3⟩
  · rw [body_full hn]
    exact a3
  · have e1 := k1.size
    have e2 := c2.same.1
    rw [o3 b (by omega) n1 n3, c2.other b (by omega) n1 n2, k1.other b n1 n3]

end

end Bzip2.Bridge.Fn.BZ2_compressBlock

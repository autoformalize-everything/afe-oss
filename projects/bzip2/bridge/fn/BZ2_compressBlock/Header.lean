import fn.BZ2_compressBlock.Stores
import fn.BZ2_blockSort.Spec

/-! # `zbits` and the stream header

From `compress.c:619` to the test of `nblock` at `compress.c:630`: `zbits` is set to the end of
the block and, at the first closing, the bit buffer is initialised and the stream header written.
`run_head` gives the memory with the Oracle's writer, for every block number.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (WF view)

/-- What everything from `compress.c:619` to the payload leaves alone: `Wrote`, but `zbits`
itself (bytes 80 to 87 of the state) changes too. -/
structure Kept (L : Layout) (s : State) (m m' : Mem) : Prop where
  size : m'.size = m.size
  other : ∀ b, b ≠ L.state.block → b ≠ L.arr2.block → m'[b]? = m[b]?
  state : ∀ o, m[L.state.block]? = some o → ∃ a : Array Byte,
    m'[L.state.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ (L.state.offset + 80 ≤ i ∧ i < L.state.offset + 88) →
      ¬ (L.state.offset + 116 ≤ i ∧ i < L.state.offset + 120) →
      ¬ (L.state.offset + 640 ≤ i ∧ i < L.state.offset + 648) → a[i]! = o.bytes[i]!
  block : ∀ o, m[L.arr2.block]? = some o → ∃ a : Array Byte,
    m'[L.arr2.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i < L.z s, a[i]! = o.bytes[i]!
  tail : Tail L s m m'

theorem Wrote.kept {L : Layout} {s : State} {m m' : Mem} (h : Wrote L s m m') : Kept L s m m' where
  size := h.size
  other := h.other
  state o ho := by
    obtain ⟨a, ha, hs, hk⟩ := h.state o ho
    exact ⟨a, ha, hs, fun i _ h2 h3 => hk i h2 h3⟩
  block := h.block
  tail := h.tail

theorem Kept.trans {L : Layout} {s : State} {m m1 m2 : Mem} (h : Kept L s m m1)
    (h' : Kept L s m1 m2) : Kept L s m m2 where
  size := h'.size.trans h.size
  other b h1 h2 := (h'.other b h1 h2).trans (h.other b h1 h2)
  state o ho := by
    obtain ⟨a, ha, hs, hk⟩ := h.state o ho
    obtain ⟨a', ha', hs', hk'⟩ := h'.state _ ha
    exact ⟨a', ha', hs'.trans hs, fun i h0 h1 h2 => (hk' i h0 h1 h2).trans (hk i h0 h1 h2)⟩
  block o ho := by
    obtain ⟨a, ha, hs, hk⟩ := h.block o ho
    obtain ⟨a', ha', hs', hk'⟩ := h'.block _ ha
    exact ⟨a', ha', hs'.trans hs, fun i hi => (hk' i hi).trans (hk i hi)⟩
  tail := h.tail.trans h'.tail

theorem Kept.old {L : Layout} {s : State} {m m' : Mem} (h : Kept L s m m') (b : Nat) (o : Obj)
    (ho : m[b]? = some o) :
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size := by
  by_cases h1 : b = L.state.block
  · subst h1
    obtain ⟨a, ha, hs, -⟩ := h.state o ho
    exact ⟨a, ha, hs⟩
  · by_cases h2 : b = L.arr2.block
    · subst h2
      obtain ⟨a, ha, hs, -⟩ := h.block o ho
      exact ⟨a, ha, hs⟩
    · exact ⟨o.bytes, (h.other b h1 h2).trans ho, rfl⟩

theorem Kept.same {L : Layout} {s : State} {m m' : Mem} (h : Kept L s m m') : Mem.Same m m' :=
  same_of_bytes h.size.ge h.old fun b hb => Mem.stackSize_of_ge (by rw [h.size]; exact hb)

/-- The Oracle's writer after the optional stream header (`compress.c:622-628`). -/
def head (s : State) : BitWriter :=
  if s.blockNo = 1 then Bzip2.Oracle.Compress.Stream.writeBytes s.bits
    #[0x42, 0x5a, 0x68, (0x30 + s.level).toUInt8] else s.bits

theorem body_empty {s : State} (hn : s.rl.block.size = 0) :
    body s = (head s, if s.blockNo = 1 then 8 else 0) := by
  unfold body head
  rw [ite_neg (show ¬ 0 < s.rl.block.size by omega)]

theorem body_full {s : State} (hn : 0 < s.rl.block.size) :
    body s = Bzip2.Oracle.Stream.Compress.Block.writeBlock s.workFactor (head s) s.rl.toBlock := by
  unfold body head
  rw [ite_pos hn]

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {os ob : Obj}

theorem kept_withState (r : m[L.state.block]? = some os) (hne : L.arr2.block ≠ L.state.block)
    {a : Array Byte} (hs : a.size = os.bytes.size)
    (hk : ∀ i, ¬ (L.state.offset + 80 ≤ i ∧ i < L.state.offset + 88) →
      ¬ (L.state.offset + 116 ≤ i ∧ i < L.state.offset + 120) →
      ¬ (L.state.offset + 640 ≤ i ∧ i < L.state.offset + 648) → a[i]! = os.bytes[i]!)
    (hz : readBytes a (L.state.offset + 116) 4 = readBytes os.bytes (L.state.offset + 116) 4) :
    Kept L s m (withState m L os a) where
  size := by simp [withState]
  other b h1 _ := by simp only [withState, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1)]
  state o ho := by
    rw [r] at ho; cases ho
    have hb := bsW.lt_size_of_get? r
    exact ⟨a, by simp [withState, Array.set!, hb], hs, hk⟩
  block o ho := ⟨o.bytes, by
    simp only [withState, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]; exact ho,
    rfl, fun _ _ => rfl⟩
  tail o1 o2 n e1 e2 c := by
    rw [r] at e1
    cases e1
    have hb := bsW.lt_size_of_get? r
    exact ⟨{ os with bytes := a }, o2, n, by simp [withState, Array.set!, hb], by
      simp only [withState, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]; exact e2,
      ⟨c.1, hz.trans c.2⟩, le_rfl, fun _ _ => rfl⟩

/-- The relation with new bytes in the state that change only `zbits` and the bit buffer. -/
theorem rep_buffers {c : UInt32} (r : Rep E.glob L (crcs s c) m os ob)
    (hi : s.outputting = false) {a : Array Byte} (hs : a.size = os.bytes.size)
    (hk : ∀ i, ¬ (L.state.offset + 80 ≤ i ∧ i < L.state.offset + 88) →
      ¬ (s.blockNo = 1 ∧ L.state.offset + 640 ≤ i ∧ i < L.state.offset + 648) →
      a[i]! = os.bytes[i]!) :
    Rep E.glob L (crcs s c) (withState m L os a) { os with bytes := a } ob := by
  have hf := r.sroom.fits
  have x := r.input hi
  have keep (d n : Nat) (hn : d + n ≤ 668)
      (hd : d + n ≤ 80 ∨ (88 ≤ d ∧ d + n ≤ 640) ∨ 648 ≤ d ∨ (88 ≤ d ∧ s.blockNo ≠ 1)) :
      readBytes a (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi =>
      hk _ (by omega) (by omega)
  have f : Fixed L (crcs s c) os.bytes := r.fixed
  have f' : Fixed L (crcs s c) a := {
    back := (keep 0 8 (by decide) (by omega)).trans f.back
    mode := (keep 8 4 (by decide) (by omega)).trans f.mode
    state := (keep 12 4 (by decide) (by omega)).trans f.state
    expect := fun he => (keep 16 4 (by decide) (by omega)).trans (f.expect he)
    arr1 := (keep 24 8 (by decide) (by omega)).trans f.arr1
    arr2 := (keep 32 8 (by decide) (by omega)).trans f.arr2
    ftab := (keep 40 8 (by decide) (by omega)).trans f.ftab
    ptr := (keep 56 8 (by decide) (by omega)).trans f.ptr
    block := (keep 64 8 (by decide) (by omega)).trans f.block
    mtfv := (keep 72 8 (by decide) (by omega)).trans f.mtfv
    factor := (keep 88 4 (by decide) (by omega)).trans f.factor
    ch := (keep 92 4 (by decide) (by omega)).trans f.ch
    len := (keep 96 4 (by decide) (by omega)).trans f.len
    limit := (keep 112 4 (by decide) (by omega)).trans f.limit
    pos := (keep 120 4 (by decide) (by omega)).trans f.pos
    combined := (keep 652 4 (by decide) (by omega)).trans f.combined
    verbosity := (keep 656 4 (by decide) (by omega)).trans f.verbosity
    number := (keep 660 4 (by decide) (by omega)).trans f.number
    level := (keep 664 4 (by decide) (by omega)).trans f.level }
  refine r.setState rfl hi hs f' ((keep 108 4 (by decide) (by omega)).trans r.nblock)
    ⟨(keep 116 4 (by decide) (by omega)).trans x.numZ,
      (keep 648 4 (by decide) (by omega)).trans x.crc,
      fun i hi' => (hk _ (by omega) (by omega)).trans (x.flags i hi'), x.data, fun hno => ?_⟩
  have hno' : s.blockNo ≠ 1 := hno
  obtain ⟨buf, l, hb, hw⟩ := x.bits hno
  exact ⟨buf, l, ⟨(keep 640 4 (by decide) (by omega)).trans hb.buff_bytes,
    (keep 644 4 (by decide) (by omega)).trans hb.live_bytes, hb.bound, hb.low⟩, hw⟩

theorem encodePtr_length (p : Ptr) : (encodePtr p).length = 8 := by simp [encodePtr]

theorem read_store_ptr (a : Array Byte) (o : Nat) (p : Ptr) (h : o + 8 ≤ a.size) :
    readBytes (writeBytes a o (encodePtr p)) o 8 = encodePtr p := by
  have hl := encodePtr_length p
  have := mainSort.readBytes_writeBytes_same a o (encodePtr p) (by omega)
  rwa [hl] at this

/-- **From `compress.c:619` to `compress.c:630`**: the memory then holds the Oracle's writer after
the optional stream header. -/
theorem run_head {c : UInt32} (r : Rep E.glob L (crcs s c) m os ob) (h : Inv s)
    (hi : s.outputting = false) (hs : StackRoom E m 5312)
    (hin : BZ2_bsInitWrite.Spec E (E.call "BZ2_bsInitWrite"))
    (hc : bsPutUChar.Spec E (E.call "bsPutUChar"))
    (hpre : view (head s) <+: view (closingWriter s false)) (v : Bits 8) :
    ∃ m', Reach E 2 (.bb43 L.state.ptr v) m (.bb60 L.state.ptr v) m' ∧
      At E L s m' (head s) (if s.blockNo = 1 then 8 else 0) ∧ Kept L s m m' := by
  have hf := r.sroom.fits
  have hne := r.apart.arrays
  have hp8 := encodePtr_length (.mem L.arr2.block (L.z s))
  obtain ⟨a, ea⟩ : ∃ a, a = writeBytes os.bytes (L.state.offset + 80)
    (encodePtr (.mem L.arr2.block (L.z s))) := ⟨_, rfl⟩
  have sa : a.size = os.bytes.size := by rw [ea, bsW.writeBytes_size]
  have ka : ∀ i, ¬ (L.state.offset + 80 ≤ i ∧ i < L.state.offset + 88) →
      a[i]! = os.bytes[i]! := fun i hi => by rw [ea, get_apart _ _ _ _ (by omega)]
  have za : readBytes a (L.state.offset + 80) 8 = encodePtr (.mem L.arr2.block (L.z s)) := by
    rw [ea, read_store_ptr _ _ _ (by omega)]
  have hz (fuel : Nat) := zbits_to_header r (h.crcs c) v fuel
  rw [show installZbits m L (crcs s c) os = withState m L os a by rw [ea]; rfl] at hz
  have r1 := rep_buffers r hi sa (fun i h1 _ => ka i h1)
  have k1 : Kept L s m (withState m L os a) :=
    kept_withState r.state hne sa (fun i h1 _ _ => ka i h1)
      (bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi => ka _ (by omega))
  by_cases hb : s.blockNo = 1
  · -- the first closing: the bit buffer is initialised, then `BZh` and the level
    have w : BZ2_bsInitWrite.Writable (withState m L os a) L.state.block L.state.offset
        { os with bytes := a } :=
      ⟨r1.state, r.sroom.live, r.sroom.writable, r.sroom.aligned, by dsimp only; omega⟩
    obtain ⟨y, m2, hrun, post⟩ := hin _ _ (by have := hs.of_same k1.same; unfold StackRoom at *; omega)
      ⟨_, _, _, rfl, w⟩
    obtain ⟨rfl, e2⟩ := post _ _ _ rfl w
    have l4 : (encode 32 (0 : BitVec 32)).length = 4 := bsW.encode32_length _
    obtain ⟨a', ea'⟩ : ∃ a', a' = writeBytes (writeBytes a (L.state.offset + 644)
      (encode 32 (0 : BitVec 32))) (L.state.offset + 640) (encode 32 (0 : BitVec 32)) := ⟨_, rfl⟩
    have sa' : a'.size = os.bytes.size := by
      rw [ea', bsW.writeBytes_size, bsW.writeBytes_size, sa]
    have e2' : m2 = withState m L os a' := by
      rw [e2, ea']
      simp [BZ2_bsInitWrite.after, withState, Array.set!]
    have ka' : ∀ i, ¬ (L.state.offset + 640 ≤ i ∧ i < L.state.offset + 648) → a'[i]! = a[i]! :=
      fun i hi => by
        rw [ea', get_apart _ _ _ _ (by omega), get_apart _ _ _ _ (by omega)]
    rw [e2'] at hrun
    clear e2 e2' post
    have r2 := rep_buffers r hi sa' (fun i h1 h2 => by
      rw [ka' i (fun hh => h2 ⟨hb, hh⟩), ka i h1])
    have k2 : Kept L s m (withState m L os a') :=
      kept_withState r.state hne sa' (fun i h1 _ h2 => by rw [ka' i h2, ka i h1])
        (bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi => by
          rw [ka' _ (by omega), ka _ (by omega)])
    obtain ⟨buf, l, r3⟩ := Rep.startWriting (s := s) (crc := c) r2 h hi
      (by
        rw [← za]
        exact bsW.readBytes_congr _ _ _ _ (by dsimp only; omega) (by omega)
          fun i hi => ka' _ (by omega))
      (fun _ => by
        dsimp only
        constructor
        · rw [ea', read_store _ _ _ (by rw [bsW.writeBytes_size]; omega)]
          rfl
        · rw [ea', read_apart _ _ _ _ _ (by rw [bsW.writeBytes_size]; omega) (by omega),
            read_store _ _ _ (by omega)]
          rfl)
    have a0 : At E L s (withState m L os a') s.bits 0 :=
      ⟨hs.of_same k2.same, _, _, _, _, _, r3, rfl⟩
    have eh : head s = (((s.bits.writeByte 0x42).writeByte 0x5a).writeByte 0x68).writeByte
        (0x30 + s.level).toUInt8 := by
      unfold head
      rw [ite_pos hb]
      simp [Bzip2.Oracle.Compress.Stream.writeBytes]
    rw [eh] at hpre
    have w2 := wf_byte (wf_byte h.wf 0x42) 0x5a
    have p2 := ((prefix_byte w2 0x68).trans (prefix_byte (wf_byte w2 0x68)
      (0x30 + s.level).toUInt8)).trans hpre
    obtain ⟨m1, m2, q1, q2, a2, j2⟩ := put2 hc a0 h 0x42 0x5a p2
    obtain ⟨m3, m4, q3, q4, a4, j4⟩ := put2 hc a2 h 0x68 (0x30 + s.level).toUInt8 hpre
    have a3 : At E L s m3 (((s.bits.writeByte 0x42).writeByte 0x5a).writeByte 0x68) 8 := by
      obtain ⟨m3', q3', a3, -⟩ := putUChar_call hc a2 h
        ((prefix_byte w2 0x68).trans ((prefix_byte (wf_byte w2 0x68)
          (0x30 + s.level).toUInt8).trans hpre)) 0x68
      rw [q3] at q3'
      cases q3'
      exact a3
    refine ⟨m4, ?_, ?_, (k2.trans j2.kept).trans j4.kept⟩
    · obtain ⟨-, o3, b3, Z3, u3, l3, r3, -⟩ := a3
      have g := field_gep r3.state r3.sroom 664 (by decide)
      have ld := field_load r3.state r3.sroom 664 8 (by decide) (by decide) (by decide)
        r3.fixed.level
      have hl := h.level
      have ad := run_add_nsw (m := m3) (a := (48 : BitVec 32)) (b := BitVec.ofNat 32 s.level)
        (by
          obtain ⟨n, hn⟩ : ∃ n, n = s.level := ⟨_, rfl⟩
          rw [← hn] at hl ⊢
          have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have dg : ((48 : BitVec 32) + BitVec.ofNat 32 s.level).setWidth 8 =
          ((0x30 + s.level).toUInt8).toBitVec := by
        obtain ⟨n, hn⟩ : ∃ n, n = s.level := ⟨_, rfl⟩
        rw [← hn] at hl ⊢
        have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have e : (bb55 E L.state.ptr v).run (withState m L os a) =
          .ok (.jump (.bb60 L.state.ptr v), m4) := by
        simp only [bsPutUChar.callArgs] at q1 q2 q3 q4
        unfold bb55
        simp only [run_bind]
        erw [hrun]; dsimp only
        erw [q1]; dsimp only
        erw [q2]; dsimp only
        erw [q3]; dsimp only
        erw [g]; dsimp only
        erw [ld]; dsimp only
        erw [ad]; dsimp only
        rw [Bits.setWidth_ofBitVec, dg]
        erw [q4]
        rfl
      have z1 : Reach E 1 (.bb43 L.state.ptr v) m (.bb55 L.state.ptr v) (withState m L os a) :=
        ⟨1, le_rfl, fun fuel => by
          rw [hz fuel, show (crcs s c).blockNo = s.blockNo from rfl, ite_pos hb]⟩
      exact z1.trans (Reach.step e)
    · rw [eh, ite_pos hb]
      exact a4
  · obtain ⟨buf, l, r3⟩ := Rep.startWriting (s := s) (crc := c) r1 h hi za
      (fun hb' => absurd hb' hb)
    refine ⟨withState m L os a, ⟨1, by decide, fun fuel => ?_⟩, ?_, k1⟩
    · rw [hz fuel, show (crcs s c).blockNo = s.blockNo from rfl, ite_neg hb]
    · rw [ite_neg hb, show head s = s.bits by unfold head; rw [ite_neg hb]]
      exact ⟨hs.of_same k1.same, _, _, _, _, _, r3, rfl⟩

end

end Bzip2.Bridge.Fn.BZ2_compressBlock

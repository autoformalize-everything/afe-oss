import fn.handle_compress.Trace

/-!
# The state between two calls

`Good` relates the memory to a state of the Oracle's loop: the stream's state, the input consumed
and the output handed out. `Good.own` is a step that changes the compressor's objects only, and
`rep_input` puts `Rep` together again after a change of the state while it takes input.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Fixed Others Pending Region Reshaped Grown
  modeCode charCode)

/-- The memory `m` in the loop of a call that began in the state `s0` and the memory `m0`: it
represents the Oracle's state `s`, with `used` bytes of the input consumed and the bytes `out`
handed out. -/
structure Good (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (availOut : Nat)
    (s0 : State) (m0 : Mem) (s : State) (used : Nat) (out : ByteArray) (m : Mem) : Prop where
  rep : ∃ os ob, Rep E.glob (L.moved used out.size) s m os ob
  inv : Inv s
  mode : s.mode ≠ .idle
  moved : Moved L B input availOut used out m0 m
  /-- The objects that the calls added are dead. -/
  grown : Grown m0 m
  /-- The calls that led here, and what each did to the memory. -/
  trace : Trace E.glob L B input availOut ⟨s0, 0, .empty, m0⟩ ⟨s, used, out, m⟩
  closed : closings s0 ≤ closings s
  kept : closings s = closings s0 → Kept L s m0 m
  setting : Setting E L m

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
  {s0 : State} {m0 m m' : Mem} {s s' : State} {used : Nat} {out : ByteArray} {os ob : Obj}

/-- The compressor's objects are apart from the stream's. -/
theorem stream_not_own (ap : BZ2_compressBlock.Apart L) : ¬ Own L L.stream.block := by
  have h := ap.other L.stream.block (by simp)
  have hd := ap.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  simp only [Own, not_or]
  exact ⟨h.1, hd.1.1, h.2, hd.1.2.1⟩

theorem apart_of {n k : Nat} (ap : BZ2_compressBlock.Apart (L.moved n k)) :
    BZ2_compressBlock.Apart L := ⟨ap.arrays, ap.other, ap.distinct⟩

theorem pending_of {n k : Nat} {a : Array Byte} {w : Bzip2.Oracle.BitIO.BitWriter}
    (h : Pending (L.moved n k) a w) : Pending L a w := by
  obtain ⟨buff, live, h, e⟩ := h
  exact ⟨buff, live, ⟨h.buff_bytes, h.live_bytes, h.bound, h.low⟩, e⟩

/-- Changes of the compressor's own objects keep the caller's part. -/
theorem Moved.own (h : Moved L B input A used out m0 m) (W : Windows E.glob L B input A m0)
    (ns : ¬ Own L L.stream.block)
    (hs : ∀ (b : Nat) (o : Obj), m[b]? = some o →
      ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size)
    (ho : ∀ b < m.size, ¬ Own L b → m'[b]? = m[b]?) (same : Mem.Same m m') :
    Moved L B input A used out m0 m' where
  used_le := h.used_le
  out_le := h.out_le
  fields := fun o0 o h0 h1 => by
    obtain ⟨a, e, -⟩ := h.shape _ _ h0
    exact h.fields o0 o h0 ((ho _ (bsW.lt_size_of_get? e) ns).symm.trans h1)
  written := fun o h1 i hi => by
    have hA : 0 < A := by have := h.out_le; omega
    obtain ⟨o0, h0, -⟩ := W.out hA
    obtain ⟨a, e, -⟩ := h.shape _ _ h0
    exact h.written o ((ho _ (bsW.lt_size_of_get? e) (W.out_own hA)).symm.trans h1) i hi
  shape := fun b o h0 => by
    obtain ⟨a, e, z⟩ := h.shape b o h0
    obtain ⟨a', e', z'⟩ := hs b _ e
    exact ⟨a', e', z'.trans z⟩
  other := fun b o o' nb h0 h1 => by
    obtain ⟨a, e, -⟩ := h.shape _ _ h0
    exact h.other b o o' nb h0 ((ho _ (bsW.lt_size_of_get? e) nb).symm.trans h1)
  same := h.same.trans same

theorem reshaped_of {m m' : Mem} (hz : m'.size = m.size)
    (hs : ∀ (b : Nat) (o : Obj), m[b]? = some o →
      ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size) :
    Reshaped m m' := ⟨hz, hs⟩

theorem Reshaped.same {m m' : Mem} (h : Reshaped m m') : Mem.Same m m' :=
  BZ2_compressBlock.same_of_bytes h.1.ge h.2 fun b hb => Mem.stackSize_of_ge (by rw [h.1]; exact hb)

/-- A step that changes bytes of the state's object and of `arr2` only. -/
theorem Good.own (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (r : Rep E.glob (L.moved used out.size) s' m' os ob) (h : Inv s') (hm : s'.mode ≠ .idle)
    (hz : Reshaped m m')
    (ho : ∀ b, b ≠ L.state.block → b ≠ L.arr2.block → m'[b]? = m[b]?)
    (st : Step E.glob L B input A ⟨s, used, out, m⟩ ⟨s', used, out, m'⟩)
    (cl : closings s' = closings s) (kp : Kept L s m0 m → Kept L s' m0 m') :
    Good E L B input A s0 m0 s' used out m' := by
  have ns : ¬ Own L L.stream.block := stream_not_own (apart_of r.apart)
  have hf := (r.apart.other L.ftab.block (by simp [Layout.moved]))
  exact {
    rep := ⟨os, ob, r⟩
    inv := h
    mode := hm
    moved := g.moved.own W ns hz.2 (fun b _ nb => by
      simp only [Own, not_or] at nb
      exact ho b nb.1 nb.2.2.1) (Reshaped.same hz)
    grown := g.grown.trans hz.grown
    trace := g.trace.tail st
    closed := cl ▸ g.closed
    kept := fun e => kp (g.kept (cl.symm.trans e))
    setting := g.setting.later hz.grown
      (fun o h1 => g.setting.clean o ((ho _ hf.1 hf.2).symm.trans h1))
      (fun b _ _ nb _ _ => by
        simp only [Own, not_or] at nb
        exact ho b nb.1 nb.2.2.1) }

/-- A field of the state: its address and its value, as the lifted code reads them. -/
theorem field {n k : Nat} (r : Rep E.glob (L.moved n k) s m os ob) (d al : Nat) (d' : Int)
    (hd' : d' = d) (hd : d + 4 ≤ 55768) (h8 : al ∣ 8) (hal : al ∣ d) {v : BitVec 32}
    (hv : readBytes os.bytes (L.state.offset + d) 4 = encode 32 v) :
    (gep L.state.ptr [d']).run m = .ok (.mem L.state.block (L.state.offset + d : Nat), m) ∧
      (load 32 (.mem L.state.block (L.state.offset + d : Nat)) al).run m =
        .ok (Bits.ofBitVec v, m) := by
  subst hd'
  exact ⟨BZ2_compressBlock.field_gep (L := L) r.state r.sroom d (by omega),
    BZ2_compressBlock.field_load (L := L) r.state r.sroom d al hd h8 hal hv⟩

/-- **`Rep` again while input is taken**, after a change of the state's fields and of the block.
`keep` lists the state's bytes that no step changes. -/
theorem rep_input {n k n' k' : Nat} (r : Rep E.glob (L.moved n k) s m os ob)
    {a b : Array Byte} (hs : m'[L.state.block]? = some { os with bytes := a })
    (za : a.size = os.bytes.size) (hb : m'[L.arr2.block]? = some { ob with bytes := b })
    (zb : b.size = ob.bytes.size) (oth : Others E.glob (L.moved n' k') s.level m')
    (e : s'.mode = s.mode ∧ s'.workFactor = s.workFactor ∧ s'.level = s.level ∧
      s'.combinedCRC = s.combinedCRC) (hi : s'.outputting = false)
    (keep : ∀ d n, d + n ≤ 668 → (d + n ≤ 12 ∨ (20 ≤ d ∧ d + n ≤ 92) ∨
      (112 ≤ d ∧ d + n ≤ 116) ∨ (640 ≤ d ∧ d + n ≤ 648) ∨ (652 ≤ d ∧ d + n ≤ 660) ∨ 664 ≤ d) →
      readBytes a (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n)
    (state : readBytes a (L.state.offset + 12) 4 = encode 32 (BitVec.ofNat 32 2))
    (expect : s'.mode = .flushing ∨ s'.mode = .finishing →
      readBytes a (L.state.offset + 16) 4 = encode 32 (BitVec.ofNat 32 s'.availInExpect))
    (ch : readBytes a (L.state.offset + 92) 4 = encode 32 (BitVec.ofNat 32 (charCode s'.rl.ch)))
    (len : readBytes a (L.state.offset + 96) 4 = encode 32 (BitVec.ofNat 32 s'.rl.len))
    (pos : readBytes a (L.state.offset + 120) 4 = encode 32 (BitVec.ofNat 32 s'.stateOutPos))
    (number : readBytes a (L.state.offset + 660) 4 = encode 32 (BitVec.ofNat 32 s'.blockNo))
    (nblock : readBytes a (L.state.offset + 108) 4 =
      encode 32 (BitVec.ofNat 32 s'.rl.block.size))
    (numZ : readBytes a (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 0))
    (crc : readBytes a (L.state.offset + 648) 4 = encode 32 s'.rl.crc.toBitVec)
    (flags : ∀ i < 256, a[L.state.offset + 128 + i]! = .val (if s'.rl.inUse[i]! then 1 else 0))
    (data : ∀ i < s'.rl.block.size,
      b[L.arr2.offset + i]! = .val s'.rl.block.data.toList[i]!.toBitVec)
    (bits : s'.blockNo ≠ 1 → Pending L os.bytes s'.bits) :
    Rep E.glob (L.moved n' k') s' m' { os with bytes := a } { ob with bytes := b } := by
  have f : Fixed (L.moved n k) s os.bytes := r.fixed
  obtain ⟨e1, e2, e3, e4⟩ := e
  exact {
    apart := ⟨r.apart.arrays, r.apart.other, r.apart.distinct⟩
    others := by rw [e3]; exact oth
    state := hs
    block := hb
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by rw [za]; exact r.sroom.fits⟩
    broom := ⟨r.broom.live, r.broom.writable, r.broom.aligned, by
      rw [zb, e3]; exact r.broom.fits⟩
    fixed := {
      back := (keep 0 8 (by decide) (by decide)).trans f.back
      mode := (keep 8 4 (by decide) (by decide)).trans (by rw [e1]; exact f.mode)
      state := by rw [hi]; exact state
      expect := expect
      arr1 := (keep 24 8 (by decide) (by decide)).trans f.arr1
      arr2 := (keep 32 8 (by decide) (by decide)).trans f.arr2
      ftab := (keep 40 8 (by decide) (by decide)).trans f.ftab
      ptr := (keep 56 8 (by decide) (by decide)).trans f.ptr
      block := (keep 64 8 (by decide) (by decide)).trans f.block
      mtfv := (keep 72 8 (by decide) (by decide)).trans f.mtfv
      factor := (keep 88 4 (by decide) (by decide)).trans (by rw [e2]; exact f.factor)
      ch := ch
      len := len
      limit := (keep 112 4 (by decide) (by decide)).trans (by rw [e3]; exact f.limit)
      pos := pos
      combined := (keep 652 4 (by decide) (by decide)).trans (by rw [e4]; exact f.combined)
      verbosity := (keep 656 4 (by decide) (by decide)).trans f.verbosity
      number := number
      level := (keep 664 4 (by decide) (by decide)).trans (by rw [e3]; exact f.level) }
    nblock := nblock
    contents := by
      simp only [BZ2_compressBlock.Contents, hi, Bool.false_eq_true, ↓reduceIte]
      exact {
        numZ := numZ
        crc := crc
        flags := flags
        data := data
        bits := fun hn => by
          obtain ⟨buff, live, h, w⟩ := bits hn
          exact ⟨buff, live, ⟨(keep 640 4 (by decide) (by decide)).trans h.buff_bytes,
            (keep 644 4 (by decide) (by decide)).trans h.live_bytes, h.bound, h.low⟩, w⟩ } }

end

end Bzip2.Bridge.Fn.handle_compress

import fn.BZ2_compressBlock.Scratch

/-! # The call of `BZ2_blockSort` (`compress.c:616`)

`Caller` is what the caller's memory must provide besides the state relation, for the callees'
preconditions. `run_sort` is the call: the relation holds after it, and `Sorted` is what
`generateMTFValues` and `bsW (s, 24, s->origPtr)` go on to read. `Sorted.kept` carries it across
the writer calls in between.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (decode_encode32)
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress
open mainSort (Words Cell Outside)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-- The objects of `m` are those of `m'`, with the same sizes, kinds, flags and addresses. -/
def Reshaped (m m' : Mem) : Prop :=
  m'.size = m.size ∧ ∀ (b : Nat) (o : Obj), m[b]? = some o →
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size

/-- What a closing needs besides `Rep` and `Inv`. -/
structure Caller (E : Env) (L : Layout) (m : Mem) : Prop where
  /-- The state and the workspaces start their objects, as `malloc`'s blocks do
  (`BZ2_blockSort.Pre`). -/
  state0 : L.state.offset = 0
  arr1_0 : L.arr1.offset = 0
  arr2_0 : L.arr2.offset = 0
  ftab_0 : L.ftab.offset = 0
  /-- No message is printed. -/
  quiet : L.verbosity.toInt < 2
  /-- `ftab` holds no byte of a stored pointer. It may be undefined. -/
  clean : ∀ o, m[L.ftab.block]? = some o → ∀ x : Nat, (o.bytes[x]!).bits ≠ none
  /-- The sort's constant table `incs` (`blocksort.c:480-482`) is linked in, apart from the
  state and the workspaces. -/
  incs : ∃ (kg : Nat) (obg : Obj), E.glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    L.state.block ≠ kg ∧ L.arr1.block ≠ kg ∧ L.arr2.block ≠ kg ∧ L.ftab.block ≠ kg
  /-- In the memory `BZ2_blockSort` leaves, whatever the bytes of its objects, the placement puts
  the 256-byte array `yy` of `generateMTFValues` (`compress.c:122`) inside the 64-bit address
  space. -/
  place : ∀ m1 m2 m3 : Mem, Reshaped m m1 →
    (E.call "BZ2_blockSort" [.ptr L.state.ptr]).run m1 = .ok (.void, m2) → Reshaped m2 m3 →
    E.stackPlace m3 256 + 256 < 2 ^ 64

/-- What the sort and the CRC update leave for the block's writers: the final CRC, the byte map,
the block, the row of the Oracle's pointer, and in `arr1` an order of the rotations whose last
column is the Oracle's. -/
def Sorted (L : Layout) (s : State) (m : Mem) : Prop :=
  ∃ os ob op : Obj, m[L.state.block]? = some os ∧ m[L.arr2.block]? = some ob ∧
    m[L.arr1.block]? = some op ∧
    readBytes os.bytes (L.state.offset + 648) 4 =
      encode 32 (Bzip2.Oracle.Crc.finalise s.rl.crc).toBitVec ∧
    (∀ i < 256, os.bytes[L.state.offset + 128 + i]! = .val (if s.rl.inUse[i]! then 1 else 0)) ∧
    decode 32 (readBytes os.bytes (L.state.offset + 48) 4) =
      some (BitVec.ofNat 32 (ExactBwt.bwt s.rl.block s.workFactor).2) ∧
    (ExactBwt.bwt s.rl.block s.workFactor).2 < s.rl.block.size ∧
    (∀ i < s.rl.block.size, ob.bytes[L.arr2.offset + i]! = .val (s.rl.block.get! i).toBitVec) ∧
    ∃ p : Array Nat, Words 32 op.bytes 0 p ∧ p.toList.Perm (List.range s.rl.block.size) ∧
      ∀ i < s.rl.block.size, (ExactBwt.bwt s.rl.block s.workFactor).1.data[i]? =
        some (s.rl.block.get! ((p[i]! + s.rl.block.size - 1) % s.rl.block.size))

theorem Sorted.kept {L : Layout} {s : State} {m m' : Mem} (h : Sorted L s m) (k : Kept L s m m')
    (h1 : L.arr1.block ≠ L.state.block) (h2 : L.arr1.block ≠ L.arr2.block)
    (hf : ∀ o, m[L.state.block]? = some o → L.state.offset + 652 ≤ o.bytes.size) :
    Sorted L s m' := by
  obtain ⟨os, ob, op, e1, e2, e3, c, fl, o, olt, d, p⟩ := h
  obtain ⟨a, ea, sa, ka⟩ := k.state os e1
  obtain ⟨b, eb, sb, kb⟩ := k.block ob e2
  have hs := hf os e1
  refine ⟨_, _, op, ea, eb, (k.other _ h1 h2).trans e3, ?_, ?_, ?_, olt, ?_, p⟩
  · exact (bsW.readBytes_congr a os.bytes (L.state.offset + 648) 4 (by omega) (by omega)
      fun i hi => ka _ (by omega) (by omega) (by omega)).trans c
  · exact fun i hi => (ka _ (by omega) (by omega) (by omega)).trans (fl i hi)
  · exact (congrArg (decode 32) (bsW.readBytes_congr a os.bytes (L.state.offset + 48) 4 (by omega)
      (by omega) fun i hi => ka _ (by omega) (by omega) (by omega))).trans o
  · exact fun i hi => (kb _ (by unfold Layout.z; omega)).trans (d i hi)

/-- The block's bytes as the sort's 8-bit cells. -/
theorem words_block {B : Array Byte} {w : ByteArray} (hs : w.size ≤ B.size)
    (h : ∀ i < w.size, B[i]! = .val (w.get! i).toBitVec) :
    Words 8 B 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat) := by
  refine ⟨by simpa using hs, fun j hj => ?_⟩
  have hj' : j < w.size := by simpa using hj
  rw [getElem!_pos _ j hj, Array.getElem_ofFn]
  unfold Cell
  rw [show 0 + 8 / 8 * j = j by omega, show 8 / 8 = 1 from rfl, bsW.readBytes_eq _ _ _ (by omega)]
  simp [h j hj', encode]

theorem get_block (w : ByteArray) (i : Nat) (hi : i < w.size) : w.data.toList[i]! = w.get! i := by
  have hi' : i < w.data.toList.length := by simpa using hi
  rw [Bzip2.Proofs.Bwt.Forward.get!_eq_getElem_toList w i hi', getElem!_pos _ i hi']

section
variable {E : Env} {L : Layout} {s : State} {m m1 : Mem} {os ob : Obj}

/-- The other distinctness facts of `Apart`. -/
theorem Apart.all (h : Apart L) :
    L.state.block ≠ L.arr1.block ∧ L.state.block ≠ L.ftab.block ∧ L.arr1.block ≠ L.arr2.block ∧
      L.arr2.block ≠ L.ftab.block ∧ L.arr1.block ≠ L.ftab.block ∧
      L.stream.block ≠ L.arr1.block ∧ L.stream.block ≠ L.ftab.block ∧
      L.table.block ≠ L.arr1.block ∧ L.table.block ≠ L.ftab.block ∧
      L.stream.block ≠ L.state.block ∧ L.stream.block ≠ L.arr2.block ∧
      L.table.block ≠ L.state.block ∧ L.table.block ≠ L.arr2.block := by
  have h1 := h.other L.stream.block (by simp)
  have h2 := h.other L.arr1.block (by simp)
  have h3 := h.other L.ftab.block (by simp)
  have h4 := h.other L.table.block (by simp)
  have hd := h.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  exact ⟨h2.1.symm, h3.1.symm, h2.2, h3.2.symm, hd.2.1.1, hd.1.1, hd.1.2.1, Ne.symm hd.2.1.2,
    Ne.symm hd.2.2.1, h1.1, h1.2, h4.1, h4.2⟩

/-- **The call of `BZ2_blockSort`**, from a memory `m1` that differs from the caller's `m` in the
state's bytes only. -/
theorem run_sort (r : Rep E.glob L (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc)) m1 os ob)
    (h : Inv s) (hi : s.outputting = false) (hn : 0 < s.rl.block.size) (hs : StackRoom E m1 5312)
    (g : Caller E L m) (hm : ∀ b, b ≠ L.state.block → m1[b]? = m[b]?)
    (hb : BZ2_blockSort.Spec E (E.call "BZ2_blockSort")) (v : Bits 8) :
    ∃ m2, (E.call "BZ2_blockSort" [.ptr L.state.ptr]).run m1 = .ok (.void, m2) ∧
      Reach E 1 (.bb42 L.state.ptr v) m1 (.bb43 L.state.ptr v) m2 ∧
      (∃ os2 ob2, Rep E.glob L (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc)) m2 os2 ob2) ∧
      Sorted L s m2 ∧ Frame L m1 m2 ∧ Edited L s m1 m2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := r.apart.all
  obtain ⟨op, p1, p2⟩ := r.others.arr1
  obtain ⟨oh, h1, h2⟩ := r.others.ftab
  obtain ⟨ot, t1, t2⟩ := r.others.stream
  obtain ⟨tb, tt⟩ := r.others.table
  have x := r.input hi
  have f : Fixed L (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc)) os.bytes := r.fixed
  have hsf := r.sroom.fits
  have hbf := r.broom.fits
  have hpf := p2.fits
  have hhf := h2.fits
  have hlev := h.level
  have hbs := h.blockSize
  have z0 := g.state0
  have z1 := g.arr1_0
  have z2 := g.arr2_0
  have z3 := g.ftab_0
  have lv : (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc)).level = s.level := rfl
  rw [lv] at hbf hpf
  unfold capacity at hbf
  have fa1 := f.arr1
  have fa2 := f.arr2
  have fa3 := f.ftab
  have fa4 := f.ptr
  have fa5 := f.block
  have fwf := f.factor
  have fnb := r.nblock
  have fvb := f.verbosity
  simp only [BZ2_bzCompressEnd.Address.ptr, z0, z1, z2, z3, Nat.zero_add] at fa1 fa2 fa3 fa4 fa5
  simp only [z0, Nat.zero_add] at fwf fnb fvb
  have data : ∀ i < s.rl.block.size, ob.bytes[i]! = .val (s.rl.block.get! i).toBitVec := by
    intro i hi'
    have := x.data i hi'
    rw [z2, Nat.zero_add] at this
    rw [this]
    exact congrArg (fun b : UInt8 => Byte.val b.toBitVec) (get_block _ _ hi')
  obtain ⟨kg, obg, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := g.incs
  have pre : BZ2_blockSort.Pre E.glob m1 L.state.block L.arr1.block L.arr2.block L.ftab.block os op
      ob oh s.rl.block s.workFactor L.verbosity := {
    s_obj := r.state, s_live := r.sroom.live, s_writable := r.sroom.writable
    s_size := by omega
    f_arr1 := fa1, f_arr2 := fa2, f_ftab := fa3, f_ptr := fa4, f_block := fa5
    f_wf := by rw [fwf]; exact decode_encode32 _
    f_nblock := by rw [fnb]; exact decode_encode32 _
    f_verb := by rw [fvb]; exact decode_encode32 _
    wf_lt := by have := h.factor.2; omega
    quiet := BZ2_blockSort.quiet_of_lt_two g.quiet
    n_pos := hn, n_le := by omega
    p_obj := p1, p_live := p2.live, p_writable := p2.writable, p_size := by omega
    b_obj := r.block, b_live := r.broom.live, b_writable := r.broom.writable
    b_size := by omega
    b_bytes := words_block (by omega) data
    h_obj := h1, h_live := h2.live, h_writable := h2.writable, h_size := by omega
    h_clean := fun _ y _ _ => g.clean oh ((hm _ n2.symm).symm.trans h1) y
    sb_ne_pb := n1, sb_ne_bb := r.apart.arrays.symm, sb_ne_fb := n2, pb_ne_bb := n3
    pb_ne_fb := n5, bb_ne_fb := n4
    incs := ⟨kg, obg, i1, (hm _ i6.symm).trans i2, i3, i4, i5, i7, i8, i9⟩ }
  obtain ⟨m2, post, hrun⟩ := hb m1 _ _ _ _ _ _ _ _ _ _ _ (by unfold StackRoom at *; omega) pre
  have eptr : L.state.ptr = .mem L.state.block 0 := by
    simp [BZ2_bzCompressEnd.Address.ptr, z0]
  rw [← eptr] at hrun
  obtain ⟨P, p, q1, q2, q3, q4, q5, -⟩ := post.ptr
  obtain ⟨S, s1, ⟨s2, s3⟩, s4, s5⟩ := post.origPtr
  obtain ⟨K, k1, k2, k3⟩ := post.block
  obtain ⟨F, f1, f2, f3⟩ := post.ftab
  have keep (d n : Nat) (hn : d + n ≤ 668) (hd : d + n ≤ 48 ∨ 52 ≤ d) :
      readBytes S (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi' => s3 _ (by omega)
  have lt {b : Nat} {o : Obj} (ho : m1[b]? = some o) := bsW.lt_size_of_get? ho
  refine ⟨m2, hrun, Reach.step ?_, ⟨{ os with bytes := S }, { ob with bytes := K }, ?_⟩,
    ⟨_, _, _, s1, k1, q1, ?_, ?_, ?_, s4, ?_, p, q3, q4, q5⟩, ?_, ?_⟩
  · show (bb42 E L.state.ptr v).run m1 = _
    simp only [bb42, run_bind, hrun, run_pure]
  · exact {
      apart := r.apart
      others := {
        stream := ⟨ot, (post.other _ (lt t1) n10 n6 n11 n7).trans t1, t2⟩
        arr1 := ⟨_, q1, ⟨p2.live, p2.writable, p2.aligned, by dsimp only; omega⟩⟩
        ftab := ⟨_, f1, ⟨h2.live, h2.writable, h2.aligned, by dsimp only; omega⟩⟩
        table := ⟨tb, { tt with obj := (post.other _ (lt tt.obj) n12 n8 n13 n9).trans tt.obj }⟩ }
      state := s1
      block := k1
      sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by dsimp only; omega⟩
      broom := ⟨r.broom.live, r.broom.writable, r.broom.aligned, by
        dsimp only; rw [k2]; exact r.broom.fits⟩
      fixed := {
        back := (keep 0 8 (by decide) (by decide)).trans f.back
        mode := (keep 8 4 (by decide) (by decide)).trans f.mode
        state := (keep 12 4 (by decide) (by decide)).trans f.state
        expect := fun he => (keep 16 4 (by decide) (by decide)).trans (f.expect he)
        arr1 := (keep 24 8 (by decide) (by decide)).trans f.arr1
        arr2 := (keep 32 8 (by decide) (by decide)).trans f.arr2
        ftab := (keep 40 8 (by decide) (by decide)).trans f.ftab
        ptr := (keep 56 8 (by decide) (by decide)).trans f.ptr
        block := (keep 64 8 (by decide) (by decide)).trans f.block
        mtfv := (keep 72 8 (by decide) (by decide)).trans f.mtfv
        factor := (keep 88 4 (by decide) (by decide)).trans f.factor
        ch := (keep 92 4 (by decide) (by decide)).trans f.ch
        len := (keep 96 4 (by decide) (by decide)).trans f.len
        limit := (keep 112 4 (by decide) (by decide)).trans f.limit
        pos := (keep 120 4 (by decide) (by decide)).trans f.pos
        combined := (keep 652 4 (by decide) (by decide)).trans f.combined
        verbosity := (keep 656 4 (by decide) (by decide)).trans f.verbosity
        number := (keep 660 4 (by decide) (by decide)).trans f.number
        level := (keep 664 4 (by decide) (by decide)).trans f.level }
      nblock := (keep 108 4 (by decide) (by decide)).trans r.nblock
      contents := by
        have hi' : (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc)).outputting = false := hi
        simp only [Contents, hi', Bool.false_eq_true, ↓reduceIte]
        exact {
          numZ := (keep 116 4 (by decide) (by decide)).trans x.numZ
          crc := (keep 648 4 (by decide) (by decide)).trans x.crc
          flags := fun i hi' => (s3 _ (by omega)).trans (x.flags i hi')
          data := fun i hi' => (by
            have hx : i < s.rl.block.size := hi'
            have := k3 i hx
            rw [z2, Nat.zero_add]
            rw [this]
            have := x.data i hi'
            rwa [z2, Nat.zero_add] at this)
          bits := fun hno => by
            obtain ⟨buf, l, hb, hw⟩ := x.bits hno
            exact ⟨buf, l, ⟨(keep 640 4 (by decide) (by decide)).trans hb.buff_bytes,
              (keep 644 4 (by decide) (by decide)).trans hb.live_bytes, hb.bound, hb.low⟩, hw⟩ } }
  · exact (keep 648 4 (by decide) (by decide)).trans x.crc
  · exact fun i hi' => (s3 _ (by omega)).trans (x.flags i hi')
  · rw [z0, Nat.zero_add]
    exact s5
  · intro i hi'
    rw [z2, Nat.zero_add]
    exact (k3 i hi').trans (data i hi')
  · exact {
      other := fun b hb h1 h2 h3 h4 => post.other b hb h1 h2 h3 h4
      same := post.same
      clean := fun o ho y => by
        rw [f1] at ho
        cases ho
        exact f3 y (g.clean oh ((hm _ n2.symm).symm.trans h1) y) }
  · exact {
      state := fun o ho => by
        rw [r.state] at ho
        cases ho
        exact ⟨S, s1, s2, fun i hi' => s3 i (by
          simp only [stateWrites, InField, not_or] at hi'
          have := hi'.1
          omega)⟩
      arr1 := fun o ho => by
        rw [p1] at ho
        cases ho
        exact ⟨P, q1, q2⟩
      arr2 := fun o ho => by
        rw [r.block] at ho
        cases ho
        exact ⟨K, k1, k2, fun i hi' => k3 i (by unfold Layout.z at hi'; omega)⟩
      ftab := fun o ho => by
        rw [h1] at ho
        cases ho
        exact ⟨F, f1, f2⟩ }

end

end Bzip2.Bridge.Fn.BZ2_compressBlock

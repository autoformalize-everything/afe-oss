import fn.handle_compress.State

/-!
# The call of `copy_output_until_stop` (`bzlib.c:370`)

The Oracle merges this call into its loop: `n = min (availOut - out.size) (zbits.size - pos)` bytes
of `zbits` go to the output. `hand_hyps` is the callee's precondition, and `hand_out` says that the
memory it leaves is `Good` for the Oracle's state after them.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Fixed Others Pending Region Reshaped
  InField StreamFields)
open copy_output_until_stop (Lay count curBytes vals)

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
  {s0 : State} {m0 m : Mem} {s : State} {used : Nat} {out : ByteArray} {os ob oz oo : Obj}

/-- The callee's precondition. -/
theorem hand_hyps (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (ho : s.outputting = true) (r : Rep E.glob (L.moved used out.size) s m os ob)
    (hz : m[L.stream.block]? = some oz)
    (hoo : 0 < A → m[B.out.block]? = some oo) :
    copy_output_until_stop.Hyps m (outLay L B s out os ob oz oo) (A - out.size) s.stateOutPos
      s.zbits.size (total L.totalOutLo L.totalOutHi + out.size) := by
  have hf := r.sroom.fits
  change L.state.offset + 55768 ≤ _ at hf
  have hbz : L.arr2.offset + BZ2_compressBlock.capacity s.level ≤ ob.bytes.size := r.broom.fits
  have f : Fixed (L.moved used out.size) s os.bytes := r.fixed
  have x := r.output ho
  obtain ⟨oz', ez, fz⟩ := r.others.stream
  rw [show (L.moved used out.size).stream = L.stream from rfl, hz] at ez
  cases ez
  have hzz := fz.room.fits
  change L.stream.offset + 80 ≤ _ at hzz
  obtain ⟨o0, h0, -, -, -, w4⟩ := W.fields
  obtain ⟨-, f2, -, f4⟩ := g.moved.fields o0 oz h0 hz
  have hlt := W.out_lt
  have hp := g.inv.pos
  have hc := x.count
  have hfit := x.fits
  have hol := g.moved.out_le
  have ap := apart_of r.apart
  have a4 := ap.other L.stream.block (by simp)
  have z1 : L.state.offset + 124 ≤ os.bytes.size := by omega
  have z2 : L.stream.offset + 44 ≤ oz.bytes.size := by omega
  refine ⟨⟨r.state, r.sroom.live, z1, r.sroom.aligned, hz, fz.room.live, z2, fz.room.aligned,
    f.back, f2, f.pos, x.numZ, by omega, by omega, hc⟩, fun hn => ?_⟩
  unfold count at hn
  have hA : 0 < A := by omega
  have own := W.out_own hA
  simp only [Own, not_or] at own
  obtain ⟨q, q0, ql, qw, qs⟩ := W.out hA
  obtain ⟨qa, qe, qz⟩ := g.moved.shape _ _ q0
  rw [hoo hA] at qe
  have hoe := Option.some.inj qe
  have hst := W.out_stream hA
  refine ⟨r.sroom.writable, fz.room.writable, x.ptr, r.block, r.broom.live, ?_, ?_, hoo hA,
    by show oo.live = true; rw [hoe]; exact ql, by show oo.writable = true; rw [hoe]; exact qw,
    ?_, fz.outLo, fz.outHi, fun h => absurd h (Ne.symm a4.1), fun h => absurd h own.1, ?_,
    fun h => absurd h ap.arrays, fun h => absurd h (Ne.symm a4.2),
    fun h => absurd h (Ne.symm own.2.2.1)⟩
  · show L.arr2.offset + s.rl.block.size + s.stateOutPos +
      count (A - out.size) s.stateOutPos s.zbits.size ≤ ob.bytes.size
    unfold count
    omega
  · refine f4.trans ?_
    unfold movedPtr
    split
    · rename_i h
      rw [w4 hA]
      show encodePtr (.mem _ _) = encodePtr (.mem _ ((B.out.offset + out.size : Nat) : Int))
      rw [h]
      rfl
    · rfl
  · show B.out.offset + out.size + count (A - out.size) s.stateOutPos s.zbits.size ≤
      oo.bytes.size
    rw [hoe]
    show B.out.offset + out.size + count (A - out.size) s.stateOutPos s.zbits.size ≤ qa.size
    unfold count
    omega
  · intro h
    have := hst h
    show B.out.offset + out.size + count (A - out.size) s.stateOutPos s.zbits.size ≤
        L.stream.offset + 24 ∨
      L.stream.offset + 24 + 20 ≤ B.out.offset + out.size
    unfold count
    omega

/-- Bytes of an object that the callee does not write. -/
theorem hand_same {P n T b d : Nat} {a : Array Byte}
    (h1 : b = B.out.block → d < B.out.offset + out.size ∨ B.out.offset + out.size + n ≤ d)
    (h2 : b = L.state.block → d < L.state.offset + 120 ∨ L.state.offset + 124 ≤ d)
    (h3 : b = L.stream.block → d < L.stream.offset + 24 ∨ L.stream.offset + 44 ≤ d) :
    (curBytes (outLay L B s out os ob oz oo) P
      (vals (outLay L B s out os ob oz oo) (A - out.size) P T n) b a)[d]! = a[d]! := by
  by_cases hd : d < a.size
  · rw [copy_output_until_stop.curBytes_get _ _ _ hd]
    unfold copy_output_until_stop.byteAt
    rw [ite_neg (by
        rintro ⟨e, h, h'⟩
        have := h1 e
        simp only [outLay, vals] at h h'
        omega),
      ite_neg (by
        rintro ⟨e, h, h'⟩
        have := h2 e
        simp only [outLay] at h h'
        omega),
      ite_neg (by
        rintro ⟨e, h, h'⟩
        have := h3 e
        simp only [outLay] at h h'
        omega),
      ite_neg (by
        rintro ⟨e, h, h'⟩
        have := h3 e
        simp only [outLay] at h h'
        omega),
      ite_neg (by
        rintro ⟨e, h, h'⟩
        have := h3 e
        simp only [outLay] at h h'
        omega),
      ite_neg (by
        rintro ⟨e, h, h'⟩
        have := h3 e
        simp only [outLay] at h h'
        omega)]
  · rw [getElem!_neg _ d (by simpa using hd), getElem!_neg _ d hd]

theorem hand_read {P n T b d k : Nat} {a : Array Byte} (hs : d + k ≤ a.size)
    (h1 : b = B.out.block → d + k ≤ B.out.offset + out.size ∨ B.out.offset + out.size + n ≤ d)
    (h2 : b = L.state.block → d + k ≤ L.state.offset + 120 ∨ L.state.offset + 124 ≤ d)
    (h3 : b = L.stream.block → d + k ≤ L.stream.offset + 24 ∨ L.stream.offset + 44 ≤ d) :
    readBytes (curBytes (outLay L B s out os ob oz oo) P
      (vals (outLay L B s out os ob oz oo) (A - out.size) P T n) b a) d k = readBytes a d k := by
  apply bsW.readBytes_congr _ _ _ _ (by simpa using hs) hs
  intro i hi
  exact hand_same (fun e => by have := h1 e; omega) (fun e => by have := h2 e; omega)
    (fun e => by have := h3 e; omega)

theorem extract_get (z : ByteArray) (p n i : Nat) (hp : p + n ≤ z.size) (hi : i < n) :
    (z.extract p (p + n)).data.toList[i]! = z.data.toList[p + i]! := by
  have hz : z.data.toList.length = z.size := Bzip2.Proofs.Rle.Split.length_data z
  rw [ByteArray.data_extract, Array.toList_extract]
  rw [getElem!_pos _ i (by simp [List.extract]; omega), getElem!_pos _ (p + i) (by omega)]
  simp [List.extract]

theorem append_get (a b : ByteArray) (i : Nat) (hi : i < a.size + b.size) :
    (a ++ b).data.toList[i]! =
      if i < a.size then a.data.toList[i]! else b.data.toList[i - a.size]! := by
  have ha : a.data.toList.length = a.size := Bzip2.Proofs.Rle.Split.length_data a
  have hb : b.data.toList.length = b.size := Bzip2.Proofs.Rle.Split.length_data b
  rw [ByteArray.data_append, Array.toList_append,
    getElem!_pos _ i (by rw [List.length_append]; omega)]
  split
  · rename_i h
    rw [List.getElem_append_left (by omega), getElem!_pos _ i (by omega)]
  · rw [List.getElem_append_right (by omega), getElem!_pos _ (i - a.size) (by omega)]
    simp only [ha]

/-- What the callee's memory `m'` is to its caller, when `n` bytes were copied: `obj` says which
bytes are as they were, and the rest what the others are. -/
structure Handed (L : Layout) (B : Buffers) (A : Nat) (s : State) (out : ByteArray) (n : Nat)
    (ob : Obj) (m m' : Mem) : Prop where
  size : m'.size = m.size
  obj : ∀ (b : Nat) (o : Obj), m[b]? = some o → ∃ c : Array Byte,
    m'[b]? = some { o with bytes := c } ∧ c.size = o.bytes.size ∧
    ∀ d, (b = B.out.block → d < B.out.offset + out.size ∨ B.out.offset + out.size + n ≤ d) →
      (b = L.state.block → d < L.state.offset + 120 ∨ L.state.offset + 124 ≤ d) →
      (b = L.stream.block → d < L.stream.offset + 24 ∨ L.stream.offset + 44 ≤ d) →
      c[d]! = o.bytes[d]!
  pos : ∀ o : Obj, m'[L.state.block]? = some o →
    readBytes o.bytes (L.state.offset + 120) 4 = encode 32 (BitVec.ofNat 32 (s.stateOutPos + n))
  stream : ∀ o : Obj, m'[L.stream.block]? = some o →
    readBytes o.bytes (L.stream.offset + 24) 8 =
      encodePtr (.mem B.out.block ((B.out.offset + (out.size + n) : Nat) : Int)) ∧
    readBytes o.bytes (L.stream.offset + 32) 4 =
      encode 32 (BitVec.ofNat 32 (A - (out.size + n))) ∧
    readBytes o.bytes (L.stream.offset + 36) 4 =
      encode 32 (BitVec.ofNat 32 (total L.totalOutLo L.totalOutHi + (out.size + n))) ∧
    readBytes o.bytes (L.stream.offset + 40) 4 =
      encode 32 (BitVec.ofNat 32 ((total L.totalOutLo L.totalOutHi + (out.size + n)) / 2 ^ 32))
  data : ∀ o : Obj, m'[B.out.block]? = some o → ∀ i < n,
    o.bytes[B.out.offset + out.size + i]! =
      ob.bytes[L.arr2.offset + s.rl.block.size + s.stateOutPos + i]!

/-- The callee's memory, when it copies `n > 0` bytes. -/
theorem handed {P T : Nat} (hP : P = s.stateOutPos)
    (hT : T = total L.totalOutLo L.totalOutHi + out.size)
    (hy : copy_output_until_stop.Hyps m (outLay L B s out os ob oz oo) (A - out.size) P
      s.zbits.size T) {n : Nat} (hn : count (A - out.size) P s.zbits.size = n) (h0 : 0 < n) :
    Handed L B A s out n ob m
      (copy_output_until_stop.after m (outLay L B s out os ob oz oo) (A - out.size) P
        s.zbits.size T) := by
  have hpos : 0 < count (A - out.size) P s.zbits.size := by rw [hn]; exact h0
  obtain ⟨p1, hp1, -, -, -, h1⟩ := copy_output_until_stop.after_state hy hpos
  obtain ⟨p2, hp2, h2, h3, h4, h5⟩ := copy_output_until_stop.after_stream hy hpos
  obtain ⟨p3, hp3, h6⟩ := copy_output_until_stop.after_out hy hpos
  have hcop := hy.copying hpos
  have hos := hcop.o_size
  have hcs := hcop.c_size
  have hoo := hcop.o_obj
  rw [hn] at h1 h2 h3 h4 h5 h6 hos hcs
  refine ⟨?_, fun b o h => ?_, fun o h => ?_, fun o h => ?_, fun o h i hi => ?_⟩
  · rw [copy_output_until_stop.after, ite_neg (by rw [hn]; exact Nat.pos_iff_ne_zero.mp h0)]
    simp only [copy_output_until_stop.cur, Array.size_mapIdx]
  · have e := copy_output_until_stop.after_obj (L := outLay L B s out os ob oz oo) (T := T) hpos h
    rw [hn] at e
    exact ⟨_, e, copy_output_until_stop.curBytes_size .., fun d => hand_same⟩
  · obtain rfl := Option.some.inj (hp1.symm.trans h)
    rw [← hP]
    exact h1
  · obtain rfl := Option.some.inj (hp2.symm.trans h)
    subst hT
    simp only [Nat.add_assoc, Nat.sub_sub] at h2 h3 h4 h5
    simp only [← Nat.add_assoc, outLay] at h2 h3 h4 h5 ⊢
    refine ⟨h2, ?_, h4, h5⟩
    simpa only [Nat.add_assoc] using h3
  · obtain rfl := Option.some.inj (hp3.symm.trans h)
    have hz : (outLay L B s out os ob oz oo).oo + n ≤ p3.bytes.size := by
      have e := copy_output_until_stop.after_obj (L := outLay L B s out os ob oz oo) (T := T) hpos
        hoo
      rw [Option.some.inj (hp3.symm.trans e)]
      show _ ≤ (curBytes _ _ _ _ _).size
      rw [copy_output_until_stop.curBytes_size]
      exact hos
    have e1 := copy_output_until_stop.get!_of_readBytes hz h6 i hi
    rw [← copy_output_until_stop.get!_of_readBytes hcs rfl i hi] at e1
    subst hP
    exact e1

variable {n : Nat} {m' : Mem}

/-- An object that the call leaves as it was. -/
theorem Handed.keep (K : Handed L B A s out n ob m m') {b : Nat} {o : Obj} (h : m[b]? = some o)
    (h1 : b ≠ B.out.block) (h2 : b ≠ L.state.block) (h3 : b ≠ L.stream.block) :
    m'[b]? = some o := by
  obtain ⟨c, e, z, q⟩ := K.obj b o h
  rw [e, show c = o.bytes from ext! z fun d _ => q d (fun e => absurd e h1) (fun e => absurd e h2)
    (fun e => absurd e h3)]

/-- The state's object: only `state_out_pos` changes. -/
theorem Handed.state (K : Handed L B A s out n ob m m') (h : m[L.state.block]? = some os)
    (hf : L.state.offset + 668 ≤ os.bytes.size) (h1 : L.state.block ≠ B.out.block)
    (h3 : L.state.block ≠ L.stream.block) :
    ∃ c : Array Byte, m'[L.state.block]? = some { os with bytes := c } ∧
      c.size = os.bytes.size ∧ ∀ d k, d + k ≤ 668 → d + k ≤ 120 ∨ 124 ≤ d →
        readBytes c (L.state.offset + d) k = readBytes os.bytes (L.state.offset + d) k := by
  obtain ⟨c, e, z, q⟩ := K.obj _ _ h
  refine ⟨c, e, z, fun d k hd hk => ?_⟩
  apply bsW.readBytes_congr _ _ _ _ (by omega) (by omega)
  intro i hi
  exact q _ (fun e => absurd e h1) (fun _ => by omega) (fun e => absurd e h3)

/-- The stream's object: only the four output fields change, and maybe the output in it. -/
theorem Handed.strm (K : Handed L B A s out n ob m m') (h : m[L.stream.block]? = some oz)
    (hf : L.stream.offset + 80 ≤ oz.bytes.size) (h2 : L.stream.block ≠ L.state.block)
    (h1 : L.stream.block = B.out.block →
      B.out.offset + (out.size + n) ≤ L.stream.offset ∨ L.stream.offset + 80 ≤ B.out.offset) :
    ∃ c : Array Byte, m'[L.stream.block]? = some { oz with bytes := c } ∧
      c.size = oz.bytes.size ∧ ∀ d k, d + k ≤ 80 → d + k ≤ 24 ∨ 44 ≤ d →
        readBytes c (L.stream.offset + d) k = readBytes oz.bytes (L.stream.offset + d) k := by
  obtain ⟨c, e, z, q⟩ := K.obj _ _ h
  refine ⟨c, e, z, fun d k hd hk => ?_⟩
  apply bsW.readBytes_congr _ _ _ _ (by omega) (by omega)
  intro i hi
  exact q _ (fun e => by have := h1 e; omega) (fun e => absurd e h2) (fun _ => by omega)

/-- `Rep` after the call. -/
theorem hand_rep (K : Handed L B A s out n ob m m') (W : Windows E.glob L B input A m0)
    (hA : 0 < A) (ho : s.outputting = true) (r : Rep E.glob (L.moved used out.size) s m os ob)
    (hol : out.size + n ≤ A) :
    ∃ o', Rep E.glob (L.moved used (out.size + n)) { s with stateOutPos := s.stateOutPos + n } m'
      o' ob := by
  have hf := r.sroom.fits
  change L.state.offset + 55768 ≤ os.bytes.size at hf
  have f : Fixed (L.moved used out.size) s os.bytes := r.fixed
  have x := r.output ho
  obtain ⟨oz, hz, fz⟩ := r.others.stream
  change m[L.stream.block]? = some oz at hz
  have hzz := fz.room.fits
  change L.stream.offset + 80 ≤ oz.bytes.size at hzz
  have ap := apart_of r.apart
  have a1 := ap.other L.arr1.block (by simp)
  have a2 := ap.other L.ftab.block (by simp)
  have a3 := ap.other L.table.block (by simp)
  have a4 := ap.other L.stream.block (by simp)
  have hd := ap.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  have own := W.out_own hA
  simp only [Own, not_or] at own
  have hst := W.out_stream hA
  obtain ⟨c, c1, c2, rs⟩ := K.state r.state (by omega) (Ne.symm own.1) (Ne.symm a4.1)
  obtain ⟨z, z1, z2, rz⟩ := K.strm hz hzz a4.1 (fun e => by have := hst e.symm; omega)
  have hp := K.pos _ c1
  obtain ⟨-, -, t1, t2⟩ := K.stream _ z1
  refine ⟨{ os with bytes := c }, ?_⟩
  exact {
    apart := ⟨ap.arrays, ap.other, ap.distinct⟩
    others := {
      stream := ⟨_, z1, {
        room := ⟨fz.room.live, fz.room.writable, fz.room.aligned, by
          show L.stream.offset + 80 ≤ z.size
          rw [z2]
          exact hzz⟩
        inLo := (rz 12 4 (by decide) (by decide)).trans fz.inLo
        inHi := (rz 16 4 (by decide) (by decide)).trans fz.inHi
        outLo := t1
        outHi := t2
        state := (rz 48 8 (by decide) (by decide)).trans fz.state
        free := (rz 64 8 (by decide) (by decide)).trans fz.free
        opaquePtr := (rz 72 8 (by decide) (by decide)).trans fz.opaquePtr }⟩
      arr1 := by
        obtain ⟨p, hp, hq⟩ := r.others.arr1
        exact ⟨p, K.keep hp (Ne.symm own.2.1) a1.1 (Ne.symm hd.1.1), hq⟩
      ftab := by
        obtain ⟨p, hp, hq⟩ := r.others.ftab
        exact ⟨p, K.keep hp (Ne.symm own.2.2.2) a2.1 (Ne.symm hd.1.2.1), hq⟩
      table := by
        obtain ⟨ot, hot⟩ := r.others.table
        have ho3 := K.keep hot.obj (Ne.symm (W.out_table hA).1) a3.1 (Ne.symm hd.1.2.2)
        exact ⟨ot, { hot with obj := ho3 }⟩ }
    state := c1
    block := K.keep r.block (Ne.symm own.2.2.1) ap.arrays (Ne.symm a4.2)
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by
      show L.state.offset + 55768 ≤ c.size
      rw [c2]
      exact hf⟩
    broom := r.broom
    fixed := {
      back := (rs 0 8 (by decide) (by decide)).trans f.back
      mode := (rs 8 4 (by decide) (by decide)).trans f.mode
      state := (rs 12 4 (by decide) (by decide)).trans f.state
      expect := fun hm => (rs 16 4 (by decide) (by decide)).trans (f.expect hm)
      arr1 := (rs 24 8 (by decide) (by decide)).trans f.arr1
      arr2 := (rs 32 8 (by decide) (by decide)).trans f.arr2
      ftab := (rs 40 8 (by decide) (by decide)).trans f.ftab
      ptr := (rs 56 8 (by decide) (by decide)).trans f.ptr
      block := (rs 64 8 (by decide) (by decide)).trans f.block
      mtfv := (rs 72 8 (by decide) (by decide)).trans f.mtfv
      factor := (rs 88 4 (by decide) (by decide)).trans f.factor
      ch := (rs 92 4 (by decide) (by decide)).trans f.ch
      len := (rs 96 4 (by decide) (by decide)).trans f.len
      limit := (rs 112 4 (by decide) (by decide)).trans f.limit
      pos := hp
      combined := (rs 652 4 (by decide) (by decide)).trans f.combined
      verbosity := (rs 656 4 (by decide) (by decide)).trans f.verbosity
      number := (rs 660 4 (by decide) (by decide)).trans f.number
      level := (rs 664 4 (by decide) (by decide)).trans f.level }
    nblock := (rs 108 4 (by decide) (by decide)).trans r.nblock
    contents := by
      simp only [BZ2_compressBlock.Contents, ho, ↓reduceIte]
      exact {
        ptr := (rs 80 8 (by decide) (by decide)).trans x.ptr
        numZ := (rs 116 4 (by decide) (by decide)).trans x.numZ
        fits := x.fits
        count := x.count
        unread := fun i h1 h2 => x.unread i (by
          have h1' : s.stateOutPos + n ≤ i := h1
          omega) h2
        bits := fun h1 h2 => by
          obtain ⟨buff, live, h, w⟩ := x.bits h1 h2
          exact ⟨buff, live, ⟨(rs 640 4 (by decide) (by decide)).trans h.buff_bytes,
            (rs 644 4 (by decide) (by decide)).trans h.live_bytes, h.bound, h.low⟩, w⟩ } }

/-- The caller's part after the call. -/
theorem hand_moved (K : Handed L B A s out n ob m m') (W : Windows E.glob L B input A m0)
    (hA : 0 < A) (h0 : 0 < n) (hm : Moved L B input A used out m0 m) {z : ByteArray}
    (hz : z.size = n) (hd : ∀ i < n, ob.bytes[L.arr2.offset + s.rl.block.size + s.stateOutPos +
      i]! = .val (z.data.toList[i]!).toBitVec)
    (hzo : m[L.stream.block]? = some oz) (hzz : L.stream.offset + 80 ≤ oz.bytes.size)
    (a4 : L.stream.block ≠ L.state.block) (hol : out.size + n ≤ A) (hs : Mem.Same m m') :
    Moved L B input A used (out ++ z) m0 m' := by
  have own := W.out_own hA
  simp only [Own, not_or] at own
  have hst := W.out_stream hA
  have hsize : (out ++ z).size = out.size + n := by rw [ByteArray.size_append, hz]
  obtain ⟨o0, w0, -⟩ := W.fields
  obtain ⟨f1, -, f3, -⟩ := hm.fields o0 oz w0 hzo
  obtain ⟨c, c1, c2, rz⟩ := K.strm hzo hzz a4 (fun e => by have := hst e.symm; omega)
  obtain ⟨t1, t2, -, -⟩ := K.stream _ c1
  exact {
    used_le := hm.used_le
    out_le := by rw [hsize]; exact hol
    fields := fun p0 p i0 i1 => by
      obtain rfl := Option.some.inj (w0.symm.trans i0)
      obtain rfl := Option.some.inj (c1.symm.trans i1)
      refine ⟨(rz 8 4 (by decide) (by decide)).trans f1, ?_,
        (rz 0 8 (by decide) (by decide)).trans f3, ?_⟩
      · rw [hsize]
        exact t2
      · rw [hsize, movedPtr, ite_neg (by omega)]
        exact t1
    written := fun o h i hi => by
      rw [hsize] at hi
      rw [append_get _ _ _ (by rw [hz]; exact hi)]
      obtain ⟨q0, k0, -⟩ := W.out hA
      obtain ⟨q, k1, -⟩ := hm.shape _ _ k0
      split
      · rename_i hlt
        obtain ⟨c', e1, -, e3⟩ := K.obj _ _ k1
        obtain rfl := Option.some.inj (e1.symm.trans h)
        exact (e3 _ (fun _ => by omega) (fun e => absurd e own.1) (fun e => by
          have := hst e
          omega)).trans (hm.written _ k1 i hlt)
      · rename_i hge
        have e := K.data o h (i - out.size) (by omega)
        rw [show B.out.offset + out.size + (i - out.size) = B.out.offset + i by omega] at e
        exact e.trans (hd _ (by omega))
    shape := fun b o h => by
      obtain ⟨a, e, y⟩ := hm.shape b o h
      obtain ⟨a', e', y', -⟩ := K.obj b _ e
      exact ⟨a', e', y'.trans y⟩
    other := fun b o o' nb i0 i1 i h1 h2 => by
      obtain ⟨a, e, y⟩ := hm.shape b o i0
      obtain ⟨a', e', y', q⟩ := K.obj b _ e
      obtain rfl := Option.some.inj (e'.symm.trans i1)
      rw [hsize] at h2
      simp only [Own, not_or] at nb
      refine Eq.trans (q i (fun e' => ?_) (fun e' => absurd e' nb.1) (fun e' => ?_))
        (hm.other b o _ (by simp only [Own, not_or]; exact nb) i0 e i h1 (fun h => h2 ⟨h.1, h.2.1,
          by have := h.2.2; omega⟩))
      · by_contra hc
        exact h2 ⟨e', by omega, by omega⟩
      · by_contra hc
        exact h1 ⟨e', Or.inr (by omega)⟩
    same := hm.same.trans hs }

/-- The state after a call that copied `n > 0` bytes. -/
theorem Handed.good (K : Handed L B A s out n ob m m') (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0)
    (ho : s.outputting = true) (r : Rep E.glob (L.moved used out.size) s m os ob)
    (hz : m[L.stream.block]? = some oz)
    (h1 : out.size + n ≤ A) (hle : s.stateOutPos + n ≤ s.zbits.size) (h0 : 0 < n)
    (st : Step E.glob L B input A ⟨s, used, out, m⟩ ⟨{ s with stateOutPos := s.stateOutPos + n },
      used, out ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n), m'⟩) :
    Good E L B input A s0 m0 { s with stateOutPos := s.stateOutPos + n } used
      (out ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n)) m' := by
  have hzs : (s.zbits.extract s.stateOutPos (s.stateOutPos + n)).size = n := by
    rw [ByteArray.size_extract]; omega
  have hA : 0 < A := by omega
  obtain ⟨o', hr⟩ := hand_rep K W hA ho r h1
  have x := r.output ho
  obtain ⟨oz', ez, fz⟩ := r.others.stream
  obtain rfl := Option.some.inj (hz.symm.trans ez)
  have ap := apart_of r.apart
  have a2 := ap.other L.ftab.block (by simp)
  have a4 := ap.other L.stream.block (by simp)
  have hd := ap.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  have own := W.out_own hA
  simp only [Own, not_or] at own
  have hR : Reshaped m m' := ⟨K.size, fun b o hb => by
    obtain ⟨c, e, z, -⟩ := K.obj b o hb
    exact ⟨c, e, z⟩⟩
  have a1 := ap.other L.arr1.block (by simp)
  exact {
    rep := ⟨o', ob, by rw [ByteArray.size_append, hzs]; exact hr⟩
    inv := Inv.handOut g.inv ho (Nat.le_sub_of_add_le' hle)
    mode := g.mode
    moved := hand_moved K W hA h0 g.moved hzs (fun i hi => by
        rw [extract_get _ _ _ _ hle hi, Nat.add_assoc (L.arr2.offset + s.rl.block.size)]
        exact x.unread (s.stateOutPos + i) (by omega) (by omega))
      hz fz.room.fits a4.1 h1 (Reshaped.same hR)
    grown := g.grown.trans hR.grown
    trace := g.trace.tail st
    closed := g.closed
    kept := fun e => by
      obtain ⟨p, hp, -⟩ := r.others.arr1
      obtain ⟨q, hq, -⟩ := r.others.ftab
      change m[L.arr1.block]? = some p at hp
      change m[L.ftab.block]? = some q at hq
      refine (g.kept e).next ((K.keep hp (Ne.symm own.2.1) a1.1 (Ne.symm hd.1.1)).trans hp.symm)
        ((K.keep hq (Ne.symm own.2.2.2) a2.1 (Ne.symm hd.1.2.1)).trans hq.symm)
        (fun o ho => ?_) (Or.inl ⟨(K.keep r.block (Ne.symm own.2.2.1) ap.arrays
          (Ne.symm a4.2)).trans r.block.symm, ho⟩)
      obtain ⟨c, e1, e2, e3⟩ := K.obj _ o ho
      refine ⟨c, e1, e2, fun i hi => e3 i (fun e => absurd e.symm own.1) (fun _ => ?_)
        (fun e => absurd e.symm a4.1)⟩
      unfold fieldWrites InField at hi
      omega
    setting := g.setting.later hR.grown
      (fun o h => by
        obtain ⟨p, hp, -⟩ := r.others.ftab
        change m[L.ftab.block]? = some p at hp
        rw [K.keep hp (Ne.symm own.2.2.2) a2.1 (Ne.symm hd.1.2.1)] at h
        exact g.setting.clean o (hp.trans h))
      (fun b d hb nb ns' hlt => by
        simp only [Own, not_or] at nb
        rw [K.keep (Array.getElem?_eq_getElem hlt) (Ne.symm ((W.out_table hA).2 b d hb)) nb.1
          (Ne.symm ns'), Array.getElem?_eq_getElem hlt]) }

/-- **The memory `copy_output_until_stop` leaves**, when it copies `n > 0` bytes. -/
theorem hand_out (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (ho : s.outputting = true) (r : Rep E.glob (L.moved used out.size) s m os ob)
    (hz : m[L.stream.block]? = some oz)
    (hoo : 0 < A → m[B.out.block]? = some oo)
    (hn : n = min (A - out.size) (s.zbits.size - s.stateOutPos)) (h0 : 0 < n) :
    Good E L B input A s0 m0 { s with stateOutPos := s.stateOutPos + n } used
      (out ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n))
      (copy_output_until_stop.after m (outLay L B s out os ob oz oo) (A - out.size) s.stateOutPos
        s.zbits.size (total L.totalOutLo L.totalOutHi + out.size)) :=
  (handed rfl rfl (hand_hyps g W ho r hz hoo)
    (by rw [hn, count, Nat.min_comm]) h0).good g W ho r hz (by omega) (by omega) h0
    (.copyOut ho hn h0 r.state r.block hz (hoo (by omega)))

end

end Bzip2.Bridge.Fn.handle_compress

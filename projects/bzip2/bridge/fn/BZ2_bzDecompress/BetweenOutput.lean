import fn.BZ2_bzDecompress.BetweenState

/-!
# `BZ2_bzDecompress`: the output stage

From `Emitting` and a new output window (`OutWindow`: the caller's `next_out` and `avail_out`,
its buffer, and the two constant tables), the memory meets `Hyps` of
`unRLE_obuf_to_output_FAST` (`Handle.output_fast`) or of `_SMALL` (`Handle.output_small`),
and the memory `after` that such a call leaves (its `Spec`'s `Post`) holds the Oracle's state
after `Output.run`, halted if the block is found corrupt (`emitted`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Proofs.Bwt.Links (cum cumArr)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv Body Saved At Reg Frame
  GrowingFrame Bytes Disj cap idx IntBytes FirstByte Arr32 LLT Related smallLinks ExitState
  FastExit SmallTab CallerFast CallerSmall SaveW enc32_length encodePtr_length bytes_length32
  boolByte)

/-! ## Memory rewritten byte by byte -/

/-- A memory with every byte of every object mapped, as `cur` of the output functions is. -/
def mapBytes (f : Nat → Nat → Byte → Byte) (m : Mem) : Mem :=
  m.mapIdx fun b o => { o with bytes := o.bytes.mapIdx (f b) }

theorem mapBytes_obj {m : Mem} {b : Nat} {o : Obj} (f) (h : m[b]? = some o) :
    (mapBytes f m)[b]? = some { o with bytes := o.bytes.mapIdx (f b) } := by
  simp only [mapBytes, Array.getElem?_mapIdx, h, Option.map_some]

theorem frame_mapBytes {m : Mem} {f} {W : Nat → Nat → Prop}
    (h : ∀ b o, m[b]? = some o → ∀ k (hk : k < o.bytes.size), ¬ W b k →
      f b k o.bytes[k] = o.bytes[k]) : Frame W m (mapBytes f m) := by
  refine ⟨by simp [mapBytes], fun b o hb => ⟨_, mapBytes_obj f hb, rfl, rfl, rfl, by simp, rfl,
    fun k w => ?_⟩⟩
  simp only [Array.getElem?_mapIdx]
  by_cases hk : k < o.bytes.size
  · rw [Array.getElem?_eq_getElem hk, Option.map_some, h b o hb k hk w]
  · rw [Array.getElem?_eq_none (by omega), Option.map_none]

theorem at_mapBytes {m : Mem} {f} {b o : Nat} {obj : Obj} {bs : List Byte}
    (hb : m[b]? = some obj) (hs : o + bs.length ≤ obj.bytes.size)
    (h : ∀ j (hj : j < bs.length), f b (o + j) (obj.bytes[o + j]'(by omega)) = bs[j]) :
    At (mapBytes f m) b o bs := by
  refine ⟨_, mapBytes_obj f hb, by simpa using hs, fun j hj => ?_⟩
  simp only [Array.getElem?_mapIdx]
  rw [Array.getElem?_eq_getElem (by omega : o + j < obj.bytes.size), Option.map_some,
    h j hj, List.getElem?_eq_getElem hj]

/-! ## The new output window -/

/-- What a call of `BZ2_bzDecompress` has from its caller for the output stage, besides the
relation: `next_out` and `avail_out` (`bzlib.h:64-65`), a live, writable buffer of `avail_out`
bytes apart from the decompressor's bytes and the stream, when there is room, and the constant
tables `BZ2_crc32Table` and, for a randomised block, `BZ2_rNums`. -/
structure OutWindow (glob : String → Ptr) (L : Layout) (p : PState) (rnd : Bool) (A : Nat)
    (m : Mem) where
  nextOut : Ptr
  ob : Nat
  oo : Nat
  obuf : Obj
  cb : Nat
  co : Nat
  ocrc : Obj
  rb : Nat
  ro : Nat
  orn : Obj
  next : At m L.sb (L.s + 24) (encodePtr nextOut)
  avail : At m L.sb (L.s + 32) (encode 32 (BitVec.ofNat 32 A))
  A32 : A < 2 ^ 32
  buffer : 0 < A → nextOut = .mem ob oo ∧ m[ob]? = some obuf ∧ obuf.live = true ∧
    obuf.writable = true ∧ oo + A ≤ obuf.bytes.size
  outKept : ∀ k, oo ≤ k → k < oo + A → ¬ Kept L p ob k
  outStream : Disj ob oo A L.sb L.s 80
  crc_glob : glob "BZ2_crc32Table" = .mem cb co
  crc_obj : m[cb]? = some ocrc
  crc_live : ocrc.live = true
  crc_align : co % 4 = 0
  crc_size : co + 1024 ≤ ocrc.bytes.size
  crc_entries : ∀ i < 256,
    readBytes ocrc.bytes (co + 4 * i) 4 = encode 32 (Crc.table[i]!).toBitVec
  crc_state : cb ≠ L.db
  crc_stream : cb ≠ L.sb
  crc_out : 0 < A → cb ≠ ob
  rnums : rnd = true → glob "BZ2_rNums" = .mem rb ro ∧ m[rb]? = some orn ∧ orn.live = true ∧
    ro % 4 = 0 ∧ ro + 2048 ≤ orn.bytes.size ∧
    (∀ i < 512, readBytes orn.bytes (ro + 4 * i) 4 =
      encode 32 (BitVec.ofNat 32 Rand.rNums[i]!)) ∧
    rb ≠ L.db ∧ rb ≠ L.sb ∧ (0 < A → rb ≠ ob)

theorem reg_get {m : Mem} {b o n : Nat} (h : Reg m b o n) :
    ∃ obj, m[b]? = some obj ∧ obj.live = true ∧ obj.writable = true ∧ o + n ≤ obj.bytes.size :=
  h

section emitting
variable {L : Layout} {g : Ghost} {s : OState} {m : Mem}

/-- What both output functions read from the `DState`. -/
theorem Emitting.exitState (h : Emitting L g s m) {mo : Output.State}
    (w : Walking L (cap s.parser) mo m) : ExitState L mo m := by
  obtain ⟨x, r⟩ := h.resume
  have lvl : s.parser.blockSize100k ≤ 9 := (h.inv.level (by decide)).2
  have le : mo.nblock ≤ 100000 * s.parser.blockSize100k := w.le
  exact
    { dreg := h.base.dreg, sreg := h.base.sreg, dalign := h.base.dalign, salign := h.base.salign,
      apart := h.base.ds, strm := h.base.strm,
      level := ⟨_, lvl, le, r.body.level (by decide)⟩,
      nb := by omega,
      state := h.state, rnd := w.rnd, ch := w.ch, len := w.len, first := w.first, crc := w.crc,
      storedCrc := w.storedCrc, tposLt := w.walk.tpos, usedLe := w.usedLe, lenLt := w.lenLt,
      rnLt := w.walk.rn, rtLt := w.walk.rt }

/-- The saved locals with `nblock` the block's. -/
theorem Emitting.saved (h : Emitting L g s m) {mo : Output.State}
    (w : Walking L (cap s.parser) mo m) :
    ∃ x : Locals, x.nblock = Bits.ofBitVec (BitVec.ofNat 32 mo.nblock) ∧ Saved L x m := by
  obtain ⟨x, r⟩ := h.resume
  refine ⟨{ x with nblock := Bits.ofBitVec (BitVec.ofNat 32 mo.nblock) }, rfl, ?_⟩
  have e : At m L.db (L.d + 64080)
      (Bits.ofBitVec (BitVec.ofNat 32 mo.nblock) : Bits 32).bytes := by
    rw [bytes_ofBitVec]
    exact w.nbv
  exact { r.saved (by decide) with nblock := e }

/-- `total_out` as two words. -/
theorem Emitting.totals (h : Emitting L g s m) :
    ∃ lo hi : BitVec 32, At m L.sb (L.s + 36) (encode 32 lo) ∧
      At m L.sb (L.s + 40) (encode 32 hi) := h.base.totalOut

end emitting

/-! ## The Oracle's side -/

/-- The state after one output call of `Decompress.loop` (`Decompress.lean:103-107`,
`bzlib.c:820-823`), halted if the block is found corrupt. -/
def emitted (s : OState) (r : Output.Result) : OState :=
  if r.corrupt then ({ s with out := r.state }).halt .dataError else { s with out := r.state }

/-- Both output calls have `after`'s form: the memory with fields of the `DState` and the stream
and the output written over it. It writes `OutBytes`, the stream's `next_out` and `avail_out`,
and the buffer. -/
def OutWrites (L : Layout) (ob oo A : Nat) : Nat → Nat → Prop := fun b k =>
  OutBytes L b k ∨ Bytes L.sb (L.s + 24) 12 b k ∨ Bytes ob oo A b k

theorem OutWindow.not_stays {glob L p rnd A m} (W : OutWindow glob L p rnd A m)
    (h : Closeable L p m) (arrays : ∀ b k, Held L p b k → ¬ Bytes L.sb (L.s + 24) 12 b k) :
    ∀ b k, OutWrites L W.ob W.oo A b k → ¬ Stays L p b k := by
  rintro b k (o | s | o) ⟨kept, nout⟩
  · exact nout o
  · have ds := h.ds
    rcases kept with held | t | t
    · exact arrays _ _ held s
    · unfold Bytes at s t
      omega
    · unfold Bytes at s t
      omega
  · obtain ⟨rfl, h1, h2⟩ := o
    exact W.outKept k h1 h2 kept

/-- The stream's `next_out` and `avail_out` are not the decompressor's. -/
theorem Base.held_stream {L g p m} (h : Base L g p m) :
    ∀ b k, Held L p b k → ¬ Bytes L.sb (L.s + 24) 12 b k := by
  intro b k held ⟨e, h1, h2⟩
  subst e
  have ds := h.ds
  unfold Disj at ds
  rcases held with ⟨e, a, c⟩ | ⟨-, a, c⟩ | ⟨f, e, a, c⟩ | ⟨f, e, a, c⟩ | ⟨f, e, a, c⟩
  · omega
  · omega
  · have d := (h.ttArr f).s
    unfold Disj at d
    omega
  · have d := (h.llArr f).s
    unfold Disj at d
    omega
  · have d := (h.ll4Arr f).s
    unfold Disj at d
    omega

/-- The output stage again, after a memory with the fields of the state `mo'`: the frame keeps the
table and everything the parser reads. -/
theorem Emitting.step {L g s m m' mo mo' o' W} (h : Emitting L g s m) (F : Frame W m m')
    (hW : ∀ b k, W b k → ¬ Stays L s.parser b k)
    (totals : ∃ lo hi : BitVec 32, At m' L.sb (L.s + 36) (encode 32 lo) ∧
      At m' L.sb (L.s + 40) (encode 32 hi))
    (tab : Tables L s.parser.small mo s.out m) (walk : Walking L (cap s.parser) mo m)
    (tab' : Tables L s.parser.small mo s.out m' → Tables L s.parser.small mo' o' m')
    (walk' : Walking L (cap s.parser) mo' m') :
    Emitting L g { s with out := o' } m' := by
  obtain ⟨x, r⟩ := h.resume
  exact
    { base := h.base.frame F.growing hW totals
      state := keep_stays F.growing hW h.state fun k k1 k2 => by
        rw [enc32_length] at k2
        exact stays_d h.base.ds (by omega) (by omega) (by omega)
      combined := h.combined
      inv := h.inv
      resume := ⟨x, r.frame_blkhdr1 (p := { s.parser with pc := .blkhdr1 })
        (show Base L g { s.parser with pc := .blkhdr1 } m from { h.base with
          blocks := h.base.blocks.like rfl }) F.growing hW⟩
      block := ⟨mo', tab' (tab.frame h.base F.growing hW h.mode walk.le), walk'⟩ }

/-- The relation after an output call that wrote `OutWrites`: the output stage with the new
state, or, on a corrupt block, what teardown reads. -/
theorem Emitting.after {L g s m m' mo mo' ob oo A} (h : Emitting L g s m)
    (stage : s.stage = .output) (F : Frame (OutWrites L ob oo A) m m')
    (hW : ∀ b k, OutWrites L ob oo A b k → ¬ Stays L s.parser b k)
    (totals : ∃ lo hi : BitVec 32, At m' L.sb (L.s + 36) (encode 32 lo) ∧
      At m' L.sb (L.s + 40) (encode 32 hi))
    (tab : Tables L s.parser.small mo s.out m) (walk : Walking L (cap s.parser) mo m)
    (r : Output.Result)
    (tab' : r.corrupt = false → Tables L s.parser.small mo s.out m' →
      Tables L s.parser.small mo' r.state m')
    (walk' : r.corrupt = false → Walking L (cap s.parser) mo' m') :
    Handle L g (emitted s r) m' := by
  unfold emitted
  cases c : r.corrupt with
  | true => exact h.base.toCloseable.frame F.growing hW
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Handle.of_output (h.step F hW totals tab walk (tab' c) (walk' c)) stage

/-! ## Fast mode -/

section fast
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

/-- A field of the `DState` that `cur` writes. -/
theorem fast_field_s {glob : String → Ptr} {m : Mem} {U : Lay} (h : LayOk glob m U)
    {ds zs : List (Nat × List Byte)} {out : List UInt8}
    (hd : unRLE_obuf_to_output_FAST.Disj ds) {o : Nat}
    {v : List Byte} (hm : (o, v) ∈ ds) (ho : o + v.length ≤ 64084) :
    At (cur m U ds zs out) U.sb (U.so + o) v := by
  have hs := h.s_size
  refine at_mapBytes (f := curByte U ds zs out) h.s_obj (by omega) fun j hj => ?_
  have c : U.inState U.sb (U.so + o + j) := ⟨rfl, by omega, by omega⟩
  rw [curByte, ite_eq_left c, put_get! _ _ _ _ (by omega), ite_eq_left (by omega),
    show U.so + o + j - U.so = o + j by omega, fieldAt_of_mem ds hd o v hm j hj,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- A field of the stream that `cur` writes. -/
theorem fast_field_z {glob : String → Ptr} {m : Mem} {U : Lay} (h : LayOk glob m U)
    {ds zs : List (Nat × List Byte)} {out : List UInt8}
    (hd : unRLE_obuf_to_output_FAST.Disj zs) {o : Nat}
    {v : List Byte} (hm : (o, v) ∈ zs) (lo : 24 ≤ o) (ho : o + v.length ≤ 44) :
    At (cur m U ds zs out) U.zb (U.zo + o) v := by
  have hs := h.z_size
  refine at_mapBytes (f := curByte U ds zs out) h.z_obj (by omega) fun j hj => ?_
  have c : U.inStream U.zb (U.zo + o + j) := ⟨rfl, by omega, by omega⟩
  have c' : ¬ U.inState U.zb (U.zo + o + j) := fun s => h.s_z _ _ s c
  rw [curByte, ite_eq_right c', ite_eq_left c, put_get! _ _ _ _ (by omega), ite_eq_left (by omega),
    show U.zo + o + j - U.zo = o + j by omega, fieldAt_of_mem zs hd o v hm j hj,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- What `cur` writes: the fields, and the bytes of the buffer. -/
theorem fast_frame {glob : String → Ptr} {m : Mem} {U : Lay} (h : LayOk glob m U)
    {ds zs : List (Nat × List Byte)} {out : List UInt8} {W : Nat → Nat → Prop}
    (hds : ∀ f ∈ ds, ∀ k, U.so + f.1 ≤ k → k < U.so + f.1 + f.2.length → W U.sb k)
    (hz : ∀ b k, U.inStream b k → W b k) (hb : ∀ b k, U.inBuffer b k → W b k) :
    Frame W m (cur m U ds zs out) := by
  refine frame_mapBytes (f := curByte U ds zs out) fun b o ho k hk nw => ?_
  unfold curByte
  split_ifs with c1 c2 c3
  · obtain ⟨e, c1, _⟩ := c1
    have eo : o = U.os := by
      rw [e, h.s_obj] at ho
      exact (Option.some.inj ho).symm
    subst eo e
    rw [put_get! _ _ _ _ hk, ite_eq_left c1, fieldAt_none, Option.getD_none,
      getElem!_pos U.os.bytes k hk]
    intro f hf ⟨k1, k2⟩
    exact nw (hds f hf k (by omega) (by omega))
  · exact absurd (hz _ _ c2) nw
  · exact absurd (hb _ _ c3) nw
  · rfl

/-- The fields that the output loops write, in either kind of block. -/
theorem fast_dsOf (rnd : Bool) (d : DSv) :
    unRLE_obuf_to_output_FAST.Disj (dsOf rnd d) ∧ (12, [Byte.val d.ch]) ∈ dsOf rnd d ∧
      (16, encode 32 d.len) ∈ dsOf rnd d ∧ (60, encode 32 d.tpos) ∈ dsOf rnd d ∧
      (64, encode 32 d.k0) ∈ dsOf rnd d ∧ (1092, encode 32 d.used) ∈ dsOf rnd d ∧
      (3184, encode 32 d.crc) ∈ dsOf rnd d ∧
      (rnd = true → (24, encode 32 d.rn) ∈ dsOf rnd d ∧ (28, encode 32 d.rt) ∈ dsOf rnd d) := by
  cases rnd
  · exact ⟨fastDs_disj d, by simp [dsOf, fastDs]⟩
  · exact ⟨randDs_disj d, by simp [dsOf, randDs]⟩

/-- **The output stage, fast mode** (`bzlib.c:536-682`): with any new window the memory meets
`Hyps` of `unRLE_obuf_to_output_FAST`, and the memory such a call leaves holds the Oracle's state
after the call. -/
theorem Handle.output_fast {glob : String → Ptr} {L : Layout} {g : Ghost} {s : OState} {m : Mem}
    {A : Nat} (hh : Handle L g s m) (stage : s.stage = .output) (mode : s.parser.small = false)
    (W : OutWindow glob L s.parser s.out.randomised A m) :
    ∃ (U : Lay) (lo hi : BitVec 32), U.sb = L.db ∧ U.so = L.d ∧ U.zb = L.sb ∧ U.zo = L.s ∧
      U.nextOut = W.nextOut ∧ (0 < A → U.ob = W.ob ∧ U.oo = W.oo) ∧
      Hyps glob m U s.out A lo hi ∧
      Handle L g (emitted s (Bzip2.Oracle.Stream.Decompress.Output.run false s.out A))
        (after m U s.out A lo hi) := by
  have h := hh.output stage
  obtain ⟨mo, tab, walk⟩ := h.block
  have tab0 := tab
  unfold Tables at tab
  rw [mode] at tab
  simp only [Bool.false_eq_true, ↓reduceIte] at tab
  obtain ⟨rfl, table, links⟩ := tab
  have hasTt : s.parser.hasTt = true := by rw [h.mode.1, mode]; rfl
  have ta := h.base.ttArr hasTt
  have le : s.out.nblock ≤ cap s.parser := walk.le
  obtain ⟨os, hos, -, -, -⟩ := h.base.dreg
  obtain ⟨oz, hoz, -, -, -⟩ := h.base.sreg
  obtain ⟨ott, hott, -, -, -⟩ := ta.reg
  obtain ⟨lo, hi, hlo, hhi⟩ := h.base.totalOut
  let U : Lay := ⟨L.db, L.d, os, L.sb, L.s, oz, W.nextOut, W.ob, W.oo, W.oo + A, W.obuf,
    L.tb, L.t, ott, W.cb, W.co, W.ocrc, W.rb, W.ro, W.orn⟩
  have hA : W.oo < W.oo + A → 0 < A := fun c => by omega
  have outKept : ∀ b k, U.inBuffer b k → ¬ Kept L s.parser b k := by
    rintro b k ⟨e, h1, h2⟩
    have e : b = W.ob := e
    subst e
    exact W.outKept k h1 h2
  have c : CallerFast glob m U A lo hi s.out.randomised s.out.nblock :=
    { rnums := fun r => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := W.rnums r
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c => h9 (hA c)⟩
      b_ptr := fun c => (W.buffer (hA c)).1
      b_obj := fun c => (W.buffer (hA c)).2.1
      b_live := fun c => (W.buffer (hA c)).2.2.1
      b_wr := fun c => (W.buffer (hA c)).2.2.2.1
      b_size := fun c => (W.buffer (hA c)).2.2.2.2
      c_glob := W.crc_glob
      c_obj := W.crc_obj
      c_live := W.crc_live
      c_align := W.crc_align
      c_size := W.crc_size
      c_entries := W.crc_entries
      s_b := fun b k ⟨e, h1, h2⟩ hb => by
        have e : b = L.db := e
        have h1 : L.d ≤ k := h1
        have h2 : k < L.d + 64084 := h2
        subst e
        exact outKept _ _ hb (Or.inl (held_d h1 (by omega)))
      z_b := fun b k ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => by
        have e : b = L.sb := e
        have h1 : L.s + 24 ≤ k := h1
        have h2 : k < L.s + 44 := h2
        have e' : b = W.ob := e'
        have h3 : W.oo ≤ k := h3
        have h4 : k < W.oo + A := h4
        have d := W.outStream
        unfold BZ2_decompress.Disj at d
        omega
      t_b := fun b k ⟨e, h1, h2⟩ hb => by
        have e : b = L.tb := e
        have h1 : L.t ≤ k := h1
        have h2 : k < L.t + 4 * s.out.nblock := h2
        subst e
        exact outKept _ _ hb (Or.inl (held_tt hasTt h1 (by omega)))
      c_s := W.crc_state
      c_z := W.crc_stream
      c_b := fun c => W.crc_out (hA c)
      next := BZ2_decompress.at_read' W.next hoz (BZ2_decompress.encodePtr_length _)
      avail := BZ2_decompress.at_read' W.avail hoz (enc32_length _)
      lo := BZ2_decompress.at_read' hlo hoz (enc32_length _)
      hi := BZ2_decompress.at_read' hhi hoz (enc32_length _)
      A32 := W.A32
      room := rfl }
  have ex := h.exitState walk
  have fe : FastExit L s.out m :=
    { ex with
      ttp := by
        have t := h.base.tt
        rwa [hasTt] at t
      table := table
      links := links
      talign := h.base.talign
      treg := ta.reg.sub (Nat.le_refl _) (by omega)
      tapartD := by
        have d := ta.d
        unfold BZ2_decompress.Disj at d ⊢
        omega
      tapartS := by
        have d := ta.s
        unfold BZ2_decompress.Disj at d ⊢
        omega }
  obtain ⟨x, hx, saved⟩ := h.saved walk
  have hyps : Hyps glob m U s.out A lo hi :=
    fe.hyps hx (Frame.refl _ m) saved glob U A lo hi rfl rfl rfl rfl rfl rfl hos hoz hott c
  refine ⟨U, lo, hi, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, hyps, ?_⟩
  have lay := hyps.lay
  set r := Bzip2.Oracle.Stream.Decompress.Output.run false s.out A with hr
  set d := dS r.state with hd
  set z := zOut U lo hi r.bytes.size r.avail with hz
  set out := (written s.out A).data.toList with hout
  have em : after m U s.out A lo hi = cur m U (dsOf s.out.randomised d) (zsF z) out := rfl
  rw [em]
  set m' := cur m U (dsOf s.out.randomised d) (zsF z) out with hm'
  obtain ⟨dj, f12, f16, f60, f64, f1092, f3184, frand⟩ := fast_dsOf s.out.randomised d
  have F : Frame (OutWrites L W.ob W.oo A) m m' := by
    refine fast_frame lay (fun f hf k h1 h2 => Or.inl ?_) (fun b k ⟨e, h1, h2⟩ => ?_)
      (fun b k ⟨e, h1, h2⟩ => Or.inr (Or.inr ⟨e, h1, h2⟩))
    · have h1 : L.d + f.1 ≤ k := h1
      have h2 : k < L.d + f.1 + f.2.length := h2
      show OutBytes L L.db k
      unfold OutBytes Bytes
      cases hrnd : s.out.randomised <;> rw [hrnd] at hf <;>
        simp only [dsOf, fastDs, randDs, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hf <;>
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at h1 h2 <;> (try rw [enc32_length] at h2) <;>
        (try rw [List.length_singleton] at h2) <;> omega
    · have e : b = L.sb := e
      have h1 : L.s + 24 ≤ k := h1
      have h2 : k < L.s + 44 := h2
      subst e
      by_cases c : k < L.s + 36
      · exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, by omega, by omega⟩))))))
  have hW := W.not_stays h.base.toCloseable h.base.held_stream
  have fs : ∀ o v, (o, v) ∈ dsOf s.out.randomised d → o + v.length ≤ 64084 →
      At m' L.db (L.d + o) v := fun o v hm ho => fast_field_s lay dj hm ho
  have fz : ∀ o v, (o, v) ∈ zsF z → 24 ≤ o → o + v.length ≤ 44 → At m' L.sb (L.s + o) v :=
    fun o v hm h1 h2 => fast_field_z lay (zsF_disj z) hm h1 h2
  have totals : ∃ lo hi : BitVec 32, At m' L.sb (L.s + 36) (encode 32 lo) ∧
      At m' L.sb (L.s + 40) (encode 32 hi) :=
    ⟨z.lo, z.hi, fz 36 _ (by simp [zsF]) (by omega) (by simp),
      fz 40 _ (by simp [zsF]) (by omega) (by simp)⟩
  have fixed := run_fixed false s.out A
  rw [← hr] at fixed
  obtain ⟨ftt, frnd, fnb, fcrc⟩ := fixed
  have bounds := run_bounds false s.out A links walk.walk walk.usedLe walk.lenLt
  rw [← hr] at bounds
  obtain ⟨bw, bu, bl⟩ := bounds
  refine h.after stage F hW totals tab0 walk r (mo' := r.state) (fun _ _ => ?_) (fun _ => ?_)
  · unfold Tables
    rw [mode]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_, by rw [ftt, fnb]; exact links⟩
    rw [ftt, fnb]
    have := fe.table
    refine fun j hj => F.at_ (this j hj) fun k k1 k2 w => ?_
    rw [enc32_length] at k2
    exact hW _ _ w (ta.stays (k := k) (by omega) (by omega)
      (held_tt hasTt (by omega) (by omega)))
  · have keep : ∀ o bs, At m L.db o bs → L.d + 20 ≤ o →
        (o + bs.length ≤ L.d + 24 ∨ L.d + 3172 ≤ o ∧ o + bs.length ≤ L.d + 3184 ∨
          L.d + 64080 ≤ o ∧ o + bs.length ≤ L.d + 64084) → At m' L.db o bs :=
      fun o bs ha h0 h1 => keep_stays F.growing hW ha fun k k1 k2 =>
        stays_d h.base.ds (by omega) (by omega) (by omega)
    exact
      { le := by rw [fnb]; exact walk.le
        nbv := by
          rw [fnb]
          exact keep _ _ walk.nbv (by omega) (by rw [enc32_length]; omega)
        rnd := by
          rw [frnd]
          exact keep _ _ walk.rnd (by omega) (Or.inl (by simp))
        ch := fs 12 _ f12 (by simp)
        len := fs 16 _ f16 (by rw [enc32_length]; omega)
        first :=
          ⟨fs 60 _ f60 (by rw [enc32_length]; omega), fs 64 _ f64 (by rw [enc32_length]; omega),
            fs 1092 _ f1092 (by rw [enc32_length]; omega),
            fun c => fs 24 _ (frand (frnd ▸ c)).1 (by rw [enc32_length]; omega),
            fun c => fs 28 _ (frand (frnd ▸ c)).2 (by rw [enc32_length]; omega)⟩
        crc := fs 3184 _ f3184 (by rw [enc32_length]; omega)
        storedCrc := by
          rw [fcrc]
          exact keep _ _ walk.storedCrc (by omega) (by rw [enc32_length]; omega)
        walk := by rw [fnb, frnd]; exact bw
        usedLe := by rw [fnb]; exact bu
        lenLt := bl }

end fast

/-! ## Small mode -/

section small
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

/-- A field of the `DState` that `cur` writes. -/
theorem small_field_s {glob : String → Ptr} {m : Mem} {U : Lay} (h : LayOk glob m U)
    {ds zs : List (Nat × List Byte)} {out : List UInt8}
    (hd : unRLE_obuf_to_output_SMALL.Disj ds) {o : Nat}
    {v : List Byte} (hm : (o, v) ∈ ds) (ho : o + v.length ≤ 64084) :
    At (cur m U ds zs out) U.sb (U.so + o) v := by
  have hs := h.s_size
  refine at_mapBytes (f := curByte U ds zs out) h.s_obj (by omega) fun j hj => ?_
  have c : U.inState U.sb (U.so + o + j) := ⟨rfl, by omega, by omega⟩
  rw [curByte, ite_eq_left c, put_get! _ _ _ _ (by omega), ite_eq_left (by omega),
    show U.so + o + j - U.so = o + j by omega, fieldAt_of_mem ds hd o v hm j hj,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- A field of the stream that `cur` writes. -/
theorem small_field_z {glob : String → Ptr} {m : Mem} {U : Lay} (h : LayOk glob m U)
    {ds zs : List (Nat × List Byte)} {out : List UInt8}
    (hd : unRLE_obuf_to_output_SMALL.Disj zs) {o : Nat}
    {v : List Byte} (hm : (o, v) ∈ zs) (lo : 24 ≤ o) (ho : o + v.length ≤ 44) :
    At (cur m U ds zs out) U.zb (U.zo + o) v := by
  have hs := h.z_size
  refine at_mapBytes (f := curByte U ds zs out) h.z_obj (by omega) fun j hj => ?_
  have c : U.inStream U.zb (U.zo + o + j) := ⟨rfl, by omega, by omega⟩
  have c' : ¬ U.inState U.zb (U.zo + o + j) := fun s => h.s_z _ _ s c
  rw [curByte, ite_eq_right c', ite_eq_left c, put_get! _ _ _ _ (by omega), ite_eq_left (by omega),
    show U.zo + o + j - U.zo = o + j by omega, fieldAt_of_mem zs hd o v hm j hj,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- What `cur` writes: the fields, and the bytes of the buffer. -/
theorem small_frame {glob : String → Ptr} {m : Mem} {U : Lay} (h : LayOk glob m U)
    {ds zs : List (Nat × List Byte)} {out : List UInt8} {W : Nat → Nat → Prop}
    (hds : ∀ f ∈ ds, ∀ k, U.so + f.1 ≤ k → k < U.so + f.1 + f.2.length → W U.sb k)
    (hz : ∀ b k, U.inStream b k → W b k) (hb : ∀ b k, U.inBuffer b k → W b k) :
    Frame W m (cur m U ds zs out) := by
  refine frame_mapBytes (f := curByte U ds zs out) fun b o ho k hk nw => ?_
  unfold curByte
  split_ifs with c1 c2 c3
  · obtain ⟨e, c1, _⟩ := c1
    have eo : o = U.os := by
      rw [e, h.s_obj] at ho
      exact (Option.some.inj ho).symm
    subst eo e
    rw [put_get! _ _ _ _ hk, ite_eq_left c1, fieldAt_none, Option.getD_none,
      getElem!_pos U.os.bytes k hk]
    intro f hf ⟨k1, k2⟩
    exact nw (hds f hf k (by omega) (by omega))
  · exact absurd (hz _ _ c2) nw
  · exact absurd (hb _ _ c3) nw
  · rfl

/-- The fields that the output loops write, in either kind of block. -/
theorem small_dsOf (rnd : Bool) (d : DSv) :
    unRLE_obuf_to_output_SMALL.Disj (dsOf rnd d) ∧ (12, [Byte.val d.ch]) ∈ dsOf rnd d ∧
      (16, encode 32 d.len) ∈ dsOf rnd d ∧ (60, encode 32 d.tpos) ∈ dsOf rnd d ∧
      (64, encode 32 d.k0) ∈ dsOf rnd d ∧ (1092, encode 32 d.used) ∈ dsOf rnd d ∧
      (3184, encode 32 d.crc) ∈ dsOf rnd d ∧
      (rnd = true → (24, encode 32 d.rn) ∈ dsOf rnd d ∧ (28, encode 32 d.rt) ∈ dsOf rnd d) := by
  cases rnd
  · exact ⟨fastDs_disj d, by simp [dsOf, fastDs]⟩
  · exact ⟨randDs_disj d, by simp [dsOf, randDs]⟩

/-- **The output stage, small mode** (`bzlib.c:706-804`): with any new window the memory meets
`Hyps` of `unRLE_obuf_to_output_SMALL` for a state `mo` that gives the bytes, room and verdict of
the Oracle's `s.out` (`Related.run`), and the memory such a call leaves holds the Oracle's state
after the call. -/
theorem Handle.output_small {glob : String → Ptr} {L : Layout} {g : Ghost} {s : OState} {m : Mem}
    {A : Nat} (hh : Handle L g s m) (stage : s.stage = .output) (mode : s.parser.small = true)
    (W : OutWindow glob L s.parser s.out.randomised A m) :
    ∃ (U : Lay) (lo hi : BitVec 32) (mo : Output.State), U.sb = L.db ∧ U.so = L.d ∧ U.zb = L.sb ∧
      U.zo = L.s ∧ U.nextOut = W.nextOut ∧ (0 < A → U.ob = W.ob ∧ U.oo = W.oo) ∧
      Hyps glob m U mo A lo hi ∧
      (Output.run true s.out A).bytes = (Output.run true mo A).bytes ∧
      (Output.run true s.out A).avail = (Output.run true mo A).avail ∧
      (Output.run true s.out A).corrupt = (Output.run true mo A).corrupt ∧
      s.out.finished = mo.finished ∧
      Handle L g (emitted s (Output.run true s.out A)) (after m U mo A lo hi) := by
  have h := hh.output stage
  obtain ⟨mo, tab, walk⟩ := h.block
  have tab0 := tab
  unfold Tables at tab
  rw [mode] at tab
  simp only [↓reduceIte] at tab
  obtain ⟨blk, q, rel, hq, hL, hnb, llt, cft, orig⟩ := tab
  have has16 : s.parser.hasLl16 = true := by rw [h.mode.2.1, mode]
  have has4 : s.parser.hasLl4 = true := by rw [h.mode.2.2, mode]
  have la := h.base.llArr has16
  have qa := h.base.ll4Arr has4
  have le : mo.nblock ≤ cap s.parser := walk.le
  have le' : blk.length ≤ cap s.parser := hnb ▸ le
  have same := rel.run hq hL true A
  have fields := rel.fields
  obtain ⟨os, hos, -, -, -⟩ := h.base.dreg
  obtain ⟨oz, hoz, -, -, -⟩ := h.base.sreg
  obtain ⟨oll, holl, -, -, -⟩ := la.reg
  obtain ⟨oq, hoq, -, -, -⟩ := qa.reg
  obtain ⟨lo, hi, hlo, hhi⟩ := h.base.totalOut
  let U : Lay := ⟨L.db, L.d, os, L.sb, L.s, oz, W.nextOut, W.ob, W.oo, W.oo + A, W.obuf,
    L.tb, L.t, oll, L.lb, L.l, oq, W.cb, W.co, W.ocrc, W.rb, W.ro, W.orn⟩
  have hA : W.oo < W.oo + A → 0 < A := fun c => by omega
  have outKept : ∀ b k, U.inBuffer b k → ¬ Kept L s.parser b k := by
    rintro b k ⟨e, h1, h2⟩
    have e : b = W.ob := e
    subst e
    exact W.outKept k h1 h2
  have c : CallerSmall glob m U A lo hi mo.randomised mo.nblock :=
    { rnums := fun r => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := W.rnums (fields.1.trans r)
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c => h9 (hA c)⟩
      b_ptr := fun c => (W.buffer (hA c)).1
      b_obj := fun c => (W.buffer (hA c)).2.1
      b_live := fun c => (W.buffer (hA c)).2.2.1
      b_wr := fun c => (W.buffer (hA c)).2.2.2.1
      b_size := fun c => (W.buffer (hA c)).2.2.2.2
      c_glob := W.crc_glob
      c_obj := W.crc_obj
      c_live := W.crc_live
      c_align := W.crc_align
      c_size := W.crc_size
      c_entries := W.crc_entries
      s_b := fun b k ⟨e, h1, h2⟩ hb => by
        have e : b = L.db := e
        have h1 : L.d ≤ k := h1
        have h2 : k < L.d + 64084 := h2
        subst e
        exact outKept _ _ hb (Or.inl (held_d h1 (by omega)))
      z_b := fun b k ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => by
        have e : b = L.sb := e
        have h1 : L.s + 24 ≤ k := h1
        have h2 : k < L.s + 44 := h2
        have e' : b = W.ob := e'
        have h3 : W.oo ≤ k := h3
        have h4 : k < W.oo + A := h4
        have d := W.outStream
        unfold BZ2_decompress.Disj at d
        omega
      l_b := fun b k ⟨e, h1, h2⟩ hb => by
        have e : b = L.tb := e
        have h1 : L.t ≤ k := h1
        have h2 : k < L.t + 2 * mo.nblock := h2
        subst e
        exact outKept _ _ hb (Or.inl (held_ll16 has16 h1 (by omega)))
      q_b := fun b k ⟨e, h1, h2⟩ hb => by
        have e : b = L.lb := e
        have h1 : L.l ≤ k := h1
        have h2 : k < L.l + (mo.nblock + 1) / 2 := h2
        subst e
        exact outKept _ _ hb (Or.inl (held_ll4 has4 h1 (by omega)))
      c_s := W.crc_state
      c_z := W.crc_stream
      c_b := fun c => W.crc_out (hA c)
      next := BZ2_decompress.at_read' W.next hoz (BZ2_decompress.encodePtr_length _)
      avail := BZ2_decompress.at_read' W.avail hoz (enc32_length _)
      lo := BZ2_decompress.at_read' hlo hoz (enc32_length _)
      hi := BZ2_decompress.at_read' hhi hoz (enc32_length _)
      A32 := W.A32
      room := rfl }
  have ex := h.exitState walk
  obtain ⟨x, r⟩ := h.resume
  have stab : SmallTab L blk q mo m :=
    { ex with
      tt_eq := rel.1
      nblock_eq := hnb
      hp := hq
      hL := hL
      mem := ⟨s.parser.blockSize100k,
        { dreg := h.base.dreg
          dalign := h.base.dalign
          talign := h.base.talign
          treg := la.reg.sub (Nat.le_refl _) (by omega)
          lreg := qa.reg.sub (Nat.le_refl _) (by omega)
          tapart := by
            have d := la.d
            unfold BZ2_decompress.Disj at d ⊢
            omega
          lapart := by
            have d := qa.d
            unfold BZ2_decompress.Disj at d ⊢
            omega
          ltapart := by
            have d := h.base.llApart has4
            unfold BZ2_decompress.Disj at d ⊢
            omega
          l16p := by
            have t := h.base.ll16
            rwa [has16] at t
          l4p := by
            have t := h.base.ll4
            rwa [has4] at t
          orig := orig
          bs := r.body.level (by decide)
          rn := walk.rnd
          cftab := cft }⟩
      links := llt
      tapartS := by
        have d := la.s
        unfold BZ2_decompress.Disj at d ⊢
        omega
      lapartS := by
        have d := qa.s
        unfold BZ2_decompress.Disj at d ⊢
        omega }
  obtain ⟨x, hx, saved⟩ := h.saved walk
  have hyps : Hyps glob m U mo A lo hi :=
    stab.hyps hx (Frame.refl _ m) saved glob U A lo hi rfl rfl rfl rfl rfl rfl rfl rfl hos hoz
      holl hoq c
  refine ⟨U, lo, hi, mo, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, hyps, same.1, same.2.1,
    same.2.2.1, fields.2.2.2.2.2.2.2.2.2, ?_⟩
  have lay := hyps.lay
  set rr := Output.run true s.out A with hrr
  set rm := Output.run true mo A with hrm
  set d := dS rm.state with hd
  set z := zOut U lo hi rm.bytes.size rm.avail with hz
  set out := rm.bytes.data.toList with hout
  have em : after m U mo A lo hi = cur m U (dsOf mo.randomised d) (zsF z) out := rfl
  rw [em]
  set m' := cur m U (dsOf mo.randomised d) (zsF z) out with hm'
  obtain ⟨dj, f12, f16, f60, f64, f1092, f3184, frand⟩ := small_dsOf mo.randomised d
  have F : Frame (OutWrites L W.ob W.oo A) m m' := by
    refine small_frame lay (fun f hf k h1 h2 => Or.inl ?_) (fun b k ⟨e, h1, h2⟩ => ?_)
      (fun b k ⟨e, h1, h2⟩ => Or.inr (Or.inr ⟨e, h1, h2⟩))
    · have h1 : L.d + f.1 ≤ k := h1
      have h2 : k < L.d + f.1 + f.2.length := h2
      show OutBytes L L.db k
      unfold OutBytes Bytes
      cases hrnd : mo.randomised <;> rw [hrnd] at hf <;>
        simp only [dsOf, fastDs, randDs, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hf <;>
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at h1 h2 <;> (try rw [enc32_length] at h2) <;>
        (try rw [List.length_singleton] at h2) <;> omega
    · have e : b = L.sb := e
      have h1 : L.s + 24 ≤ k := h1
      have h2 : k < L.s + 44 := h2
      subst e
      by_cases c : k < L.s + 36
      · exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, by omega, by omega⟩))))))
  have hW := W.not_stays h.base.toCloseable h.base.held_stream
  have fs : ∀ o v, (o, v) ∈ dsOf mo.randomised d → o + v.length ≤ 64084 →
      At m' L.db (L.d + o) v := fun o v hm ho => small_field_s lay dj hm ho
  have fz : ∀ o v, (o, v) ∈ zsF z → 24 ≤ o → o + v.length ≤ 44 → At m' L.sb (L.s + o) v :=
    fun o v hm h1 h2 => small_field_z lay (zsF_disj z) hm h1 h2
  have totals : ∃ lo hi : BitVec 32, At m' L.sb (L.s + 36) (encode 32 lo) ∧
      At m' L.sb (L.s + 40) (encode 32 hi) :=
    ⟨z.lo, z.hi, fz 36 _ (by simp [zsF]) (by omega) (by simp),
      fz 40 _ (by simp [zsF]) (by omega) (by simp)⟩
  have fixed := run_fixed true mo A
  rw [← hrm] at fixed
  obtain ⟨ftt, frnd, fnb, fcrc⟩ := fixed
  have links : LinksLt mo.tt mo.nblock := by
    rw [rel.1, hnb]
    exact BZ2_decompress.smallTT_links blk q hq hL
  have bounds := run_bounds true mo A links walk.walk walk.usedLe walk.lenLt
  rw [← hrm] at bounds
  obtain ⟨bw, bu, bl⟩ := bounds
  refine h.after stage F hW totals tab0 walk rr (mo' := rm.state) (fun _ tab => ?_) (fun _ => ?_)
  · unfold Tables at tab ⊢
    rw [mode] at tab ⊢
    simp only [↓reduceIte] at tab ⊢
    obtain ⟨blk', q', rel', hq', hL', hnb', llt', cft', orig'⟩ := tab
    have rel2 := (rel'.run hq' hL' true A).2.2.2
    rw [← hrr, ← hrm] at rel2
    exact ⟨blk', q', rel2, hq', hL', fnb.trans hnb', llt', cft', orig'⟩
  · have keep : ∀ o bs, At m L.db o bs → L.d + 20 ≤ o →
        (o + bs.length ≤ L.d + 24 ∨ L.d + 3172 ≤ o ∧ o + bs.length ≤ L.d + 3184 ∨
          L.d + 64080 ≤ o ∧ o + bs.length ≤ L.d + 64084) → At m' L.db o bs :=
      fun o bs ha h0 h1 => keep_stays F.growing hW ha fun k k1 k2 =>
        stays_d h.base.ds (by omega) (by omega) (by omega)
    exact
      { le := by rw [fnb]; exact walk.le
        nbv := by
          rw [fnb]
          exact keep _ _ walk.nbv (by omega) (by rw [enc32_length]; omega)
        rnd := by
          rw [frnd]
          exact keep _ _ walk.rnd (by omega) (Or.inl (by simp))
        ch := fs 12 _ f12 (by simp)
        len := fs 16 _ f16 (by rw [enc32_length]; omega)
        first :=
          ⟨fs 60 _ f60 (by rw [enc32_length]; omega), fs 64 _ f64 (by rw [enc32_length]; omega),
            fs 1092 _ f1092 (by rw [enc32_length]; omega),
            fun c => fs 24 _ (frand (frnd ▸ c)).1 (by rw [enc32_length]; omega),
            fun c => fs 28 _ (frand (frnd ▸ c)).2 (by rw [enc32_length]; omega)⟩
        crc := fs 3184 _ f3184 (by rw [enc32_length]; omega)
        storedCrc := by
          rw [fcrc]
          exact keep _ _ walk.storedCrc (by omega) (by rw [enc32_length]; omega)
        walk := by rw [fnb, frnd]; exact bw
        usedLe := by rw [fnb]; exact bu
        lenLt := bl }

end small

end Bzip2.Bridge.Fn.BZ2_bzDecompress

import fn.handle_compress.State

/-!
# The call of `copy_input_until_stop` (`bzlib.c:383`)

`take_in`: the state and the caller's windows meet the callee's precondition, and the memory it
leaves is `Good` for the Oracle's `copyInput`.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Fixed Others Pending Region Reshaped Grown
  InField modeCode charCode StreamFields)
open copy_input_until_stop (layOf afterVals esBytes zBytes)

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
  {s0 : State} {m0 m : Mem} {s : State} {used : Nat} {out : ByteArray} {os ob oz : Obj}

/-- The input is still at the `next_in` the call found: nothing the call has written touches it. -/
theorem input_at (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (hp : 0 < input.size) : ∃ o, m[B.inp.block]? = some o ∧ o.live = true ∧
      B.inp.offset + input.size ≤ o.bytes.size ∧
      ∀ j < input.size, o.bytes[B.inp.offset + j]! = .val (input[j]!).toBitVec := by
  obtain ⟨o, h0, hl, hz, hd⟩ := W.inp hp
  obtain ⟨a, e, z⟩ := g.moved.shape _ _ h0
  refine ⟨_, e, hl, by rw [z]; exact hz, fun j hj => ?_⟩
  rw [← hd j hj]
  refine g.moved.other _ _ _ (W.in_own hp) h0 e _ ?_ ?_
  · rintro ⟨h1, h2⟩
    have := W.in_stream hp h1
    omega
  · rintro ⟨h1, h2⟩
    have := g.moved.out_le
    have := W.apart hp (by omega) h1
    omega

/-- The callee's precondition. -/
theorem take_in_hyps (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (hi : s.outputting = false) (r : Rep E.glob (L.moved used out.size) s m os ob)
    (hz : m[L.stream.block]? = some oz) :
    copy_input_until_stop.Hyps E.glob m
      (layOf (L.moved used out.size) s os ob oz B.inp.block (B.inp.offset + used)) s input used
      (total L.totalInLo L.totalInHi + used) := by
  have hu := g.moved.used_le
  have hlt := W.in_lt
  obtain ⟨o0, h0, -, -, w3, -⟩ := W.fields
  obtain ⟨f1, -, f3, -⟩ := g.moved.fields o0 oz h0 hz
  refine copy_input_until_stop.Rep.copy_hyps (L := L.moved used out.size) r g.inv hi g.mode hz rfl
    rfl hu (by omega) f1 fun hp => ?_
  have hp0 : 0 < input.size := by omega
  obtain ⟨o, e, hl, hs, hd⟩ := input_at g W hp0
  have own := W.in_own hp0
  simp only [Own, not_or] at own
  refine ⟨?_, ⟨o, e, hl, by show B.inp.offset + used + _ ≤ _; omega, fun j hj => ?_⟩,
    fun h => absurd h own.2.2.1, fun h => absurd h own.1, fun h => ?_⟩
  · refine f3.trans ?_
    unfold movedPtr
    split
    · rename_i h
      rw [w3 hp0, h]
      rfl
    · rfl
  · show o.bytes[B.inp.offset + used + j]! = _
    rw [Nat.add_assoc, hd _ (by omega)]
  · have := W.in_stream hp0 h
    show B.inp.offset + used + _ ≤ L.stream.offset ∨ L.stream.offset + 20 ≤ B.inp.offset + used
    omega

/-- Reads of the stream's object that the callee's stores do not touch. -/
theorem read_z_same {a : Array Byte} {zo d n : Nat} {V : copy_input_until_stop.Vals}
    (hs : zo + d + n ≤ a.size) (h : 20 ≤ d) :
    readBytes (zBytes a zo V) (zo + d) n = readBytes a (zo + d) n := by
  apply bsW.readBytes_congr _ _ _ _ (by simp; omega) hs
  intro i hi
  exact copy_input_until_stop.get_z_same (by omega) (by omega)

/-- Reads of the state that the callee's stores do not touch. -/
theorem read_es_keep {a : Array Byte} {so d n : Nat} {V : copy_input_until_stop.Vals}
    (hs : so + d + n ≤ a.size) (h : d + n ≤ 16 ∨ (20 ≤ d ∧ d + n ≤ 92) ∨ (100 ≤ d ∧ d + n ≤ 108) ∨
      (112 ≤ d ∧ d + n ≤ 128) ∨ (384 ≤ d ∧ d + n ≤ 648) ∨ 652 ≤ d) :
    readBytes (esBytes a so V) (so + d) n = readBytes a (so + d) n := by
  apply bsW.readBytes_congr _ _ _ _ (by simp; omega) hs
  intro i hi
  exact copy_input_until_stop.esBytes_get_same (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

-- Unfolding the stores makes unification run away.
attribute [local irreducible] copy_input_until_stop.zBytes copy_input_until_stop.esBytes readBytes

/-- The three objects the callee writes, with the values `V` in place. -/
structure Took (L : Layout) (n : Nat) (d : List UInt8) (os ob oz : Obj)
    (V : copy_input_until_stop.Vals) (m m' : Mem) : Prop where
  sb : m'[L.state.block]? = some { os with bytes := esBytes os.bytes L.state.offset V }
  bk : m'[L.arr2.block]? =
    some { ob with bytes := add_pair_to_block.blk ob.bytes L.arr2.offset n d }
  zb : m'[L.stream.block]? = some { oz with bytes := zBytes oz.bytes L.stream.offset V }
  ne : ∀ b, b ≠ L.state.block → b ≠ L.arr2.block → b ≠ L.stream.block → m'[b]? = m[b]?
  size : m'.size = m.size
  same : Mem.Same m m'

variable {m' : Mem} {V : copy_input_until_stop.Vals} {n : Nat} {t : State}

theorem Took.shape {d : List UInt8} {k : Nat} (K : Took L k d os ob oz V m m')
    (hs : m[L.state.block]? = some os) (hb : m[L.arr2.block]? = some ob)
    (hz : m[L.stream.block]? = some oz) (b : Nat) (o : Obj) (ho : m[b]? = some o) :
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size := by
  by_cases h1 : b = L.state.block
  · subst h1
    rw [hs] at ho
    cases ho
    exact ⟨_, K.sb, by simp⟩
  by_cases h2 : b = L.arr2.block
  · subst h2
    rw [hb] at ho
    cases ho
    exact ⟨_, K.bk, by simp⟩
  by_cases h3 : b = L.stream.block
  · subst h3
    rw [hz] at ho
    cases ho
    exact ⟨_, K.zb, by simp⟩
  · exact ⟨o.bytes, (K.ne b h1 h2 h3).trans ho, rfl⟩

/-- The caller's part, moved on by `n` bytes of input. -/
theorem took_moved {d : List UInt8} {k : Nat} (K : Took L k d os ob oz V m m')
    (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (hshape : ∀ (b : Nat) (o : Obj), m[b]? = some o →
      ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size)
    (hz : m[L.stream.block]? = some oz) (hzz : L.stream.offset + 80 ≤ oz.bytes.size)
    (hn : n ≠ 0) (hu : used + n ≤ input.size)
    (hv : V.next = .mem B.inp.block ((B.inp.offset + used + n : Nat) : Int) ∧
      V.avail = BitVec.ofNat 32 (input.size - used - n)) :
    Moved L B input A (used + n) out m0 m' := by
  obtain ⟨o0, h0, -⟩ := W.fields
  obtain ⟨-, f2, -, f4⟩ := g.moved.fields o0 oz h0 hz
  have rd (d k : Nat) (h20 : 20 ≤ d) (hk : d + k ≤ 80) :
      readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + d) k =
        readBytes oz.bytes (L.stream.offset + d) k := read_z_same (by omega) h20
  exact {
    used_le := hu
    out_le := g.moved.out_le
    fields := fun p0 p e0 e1 => by
      rw [h0] at e0
      obtain rfl := Option.some.inj e0
      rw [K.zb] at e1
      obtain rfl := Option.some.inj e1
      dsimp only
      refine ⟨?_, by rw [rd 32 4 (by omega) (by omega)]; exact f2, ?_,
        by rw [rd 24 8 (by omega) (by omega)]; exact f4⟩
      · rw [copy_input_until_stop.read_z_avail (by omega), hv.2, Nat.sub_sub]
      · rw [copy_input_until_stop.read_z_next (by omega), hv.1, movedPtr,
          ite_neg (by omega), Nat.add_assoc]
    written := fun o e1 i hi' => by
      have hA : 0 < A := by have := g.moved.out_le; omega
      have own := W.out_own hA
      simp only [Own, not_or] at own
      by_cases hb : B.out.block = L.stream.block
      · rw [hb, K.zb] at e1
        obtain rfl := Option.some.inj e1
        rw [← g.moved.written oz (hb ▸ hz) i hi']
        obtain ⟨q, q0, -, -, qs⟩ := W.out hA
        obtain ⟨qa, qe, qz⟩ := g.moved.shape _ _ q0
        rw [hb, hz] at qe
        cases qe
        have := W.out_stream hA hb
        have := g.moved.out_le
        exact copy_input_until_stop.get_z_same (by
          show B.out.offset + i < qa.size
          omega) (by
          show _ < L.stream.offset ∨ L.stream.offset + 20 ≤ _
          omega)
      · exact g.moved.written o ((K.ne _ own.1 own.2.2.1 hb).symm.trans e1) i hi'
    shape := fun b o e0 => by
      obtain ⟨a, e, z⟩ := g.moved.shape b o e0
      obtain ⟨a', e', z'⟩ := hshape b _ e
      exact ⟨a', e', z'.trans z⟩
    other := fun b o o' nb e0 e1 i h1 h2 => by
      obtain ⟨a, e, z⟩ := g.moved.shape b o e0
      rw [← g.moved.other b o _ nb e0 e i h1 h2]
      simp only [Own, not_or] at nb
      by_cases hb : b = L.stream.block
      · subst hb
        rw [K.zb] at e1
        obtain rfl := Option.some.inj e1
        rw [hz] at e
        cases e
        by_cases hp : i < a.size
        · exact copy_input_until_stop.get_z_same hp (by
            show _ < L.stream.offset ∨ L.stream.offset + 20 ≤ _
            simp only [true_and, not_or] at h1
            omega)
        · rw [getElem!_neg _ i (by simpa using hp), getElem!_neg _ i hp]
      · rw [K.ne _ nb.1 nb.2.2.1 hb, e] at e1
        obtain rfl := Option.some.inj e1
        rfl
    same := g.moved.same.trans K.same }

/-- The objects no call writes, with `total_in` moved on. -/
theorem took_others {d : List UInt8} {k lv : Nat} (K : Took L k d os ob oz V m m')
    (oth : Others E.glob (L.moved used out.size) lv m) (ap : BZ2_compressBlock.Apart L)
    (hz : m[L.stream.block]? = some oz)
    (hv : V.lo = BitVec.ofNat 32 (total L.totalInLo L.totalInHi + used + n) ∧
      V.hi = BitVec.ofNat 32 ((total L.totalInLo L.totalInHi + used + n) / 2 ^ 32)) :
    Others E.glob (L.moved (used + n) out.size) lv m' := by
  obtain ⟨oz', ez, fz⟩ := oth.stream
  rw [show (L.moved used out.size).stream = L.stream from rfl, hz] at ez
  cases ez
  have hzz := fz.room.fits
  change L.stream.offset + 80 ≤ _ at hzz
  have a1 := ap.other L.arr1.block (by simp)
  have a2 := ap.other L.ftab.block (by simp)
  have a3 := ap.other L.table.block (by simp)
  have hd := ap.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  have rd (d k : Nat) (h20 : 20 ≤ d) (hk : d + k ≤ 80) :
      readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + d) k =
        readBytes oz.bytes (L.stream.offset + d) k := read_z_same (by omega) h20
  exact {
    stream := ⟨_, K.zb, {
      room := ⟨fz.room.live, fz.room.writable, fz.room.aligned, by
        show _ ≤ (zBytes oz.bytes L.stream.offset V).size
        rw [copy_input_until_stop.zBytes_size]
        exact fz.room.fits⟩
      inLo := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 12) 4 =
          encode 32 (BitVec.ofNat 32 (total L.totalInLo L.totalInHi + (used + n)))
        rw [copy_input_until_stop.read_z_lo (by omega), hv.1, Nat.add_assoc]
      inHi := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 16) 4 =
          encode 32 (BitVec.ofNat 32 ((total L.totalInLo L.totalInHi + (used + n)) / 2 ^ 32))
        rw [copy_input_until_stop.read_z_hi (by omega), hv.2, Nat.add_assoc]
      outLo := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 36) 4 = _
        rw [rd 36 4 (by omega) (by omega)]
        exact fz.outLo
      outHi := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 40) 4 = _
        rw [rd 40 4 (by omega) (by omega)]
        exact fz.outHi
      state := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 48) 8 = _
        rw [rd 48 8 (by omega) (by omega)]
        exact fz.state
      free := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 64) 8 = _
        rw [rd 64 8 (by omega) (by omega)]
        exact fz.free
      opaquePtr := by
        show readBytes (zBytes oz.bytes L.stream.offset V) (L.stream.offset + 72) 8 = _
        rw [rd 72 8 (by omega) (by omega)]
        exact fz.opaquePtr }⟩
    arr1 := by
      obtain ⟨p, hp, hq⟩ := oth.arr1
      exact ⟨p, (K.ne _ a1.1 a1.2 (Ne.symm hd.1.1)).trans hp, hq⟩
    ftab := by
      obtain ⟨p, hp, hq⟩ := oth.ftab
      exact ⟨p, (K.ne _ a2.1 a2.2 (Ne.symm hd.1.2.1)).trans hp, hq⟩
    table := by
      obtain ⟨ot, hot⟩ := oth.table
      exact ⟨ot, { hot with obj := (K.ne _ a3.1 a3.2 (Ne.symm hd.1.2.2)).trans hot.obj }⟩ }

/-- The state again, for the Oracle's `copyInput`. -/
theorem took_rep (K : Took L s.rl.block.size t.rl.block.data.toList os ob oz V m m')
    (r : Rep E.glob (L.moved used out.size) s m os ob) (I : Inv s) (hi : s.outputting = false)
    (F : Filled s input used n t) (J : Inv t)
    (oth : Others E.glob (L.moved (used + n) out.size) s.level m')
    (hv : V.aie = (copy_input_until_stop.expectOf t).map (BitVec.ofNat 32) ∧
      V.ch = copy_input_until_stop.chVal t.rl.ch ∧ V.len = BitVec.ofNat 32 t.rl.len ∧
      V.nb = BitVec.ofNat 32 t.rl.block.size ∧ V.crc = t.rl.crc.toBitVec ∧
      ∀ i, V.u i = t.rl.inUse[i]!) :
    ∃ os' ob', Rep E.glob (L.moved (used + n) out.size) t m' os' ob' := by
  have hsz := r.sroom.fits
  have hbz := r.broom.fits
  change L.state.offset + 55768 ≤ _ at hsz
  obtain ⟨rl, a, ht⟩ := F.shape
  have hpre := F.grown
  have x := r.input hi
  have ti : t.outputting = false := by rw [ht]; exact hi
  have tm : t.mode = s.mode := by rw [ht]
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  have rs (d k : Nat) (hk : d + k ≤ 668) (h : d + k ≤ 16 ∨ (20 ≤ d ∧ d + k ≤ 92) ∨
      (100 ≤ d ∧ d + k ≤ 108) ∨ (112 ≤ d ∧ d + k ≤ 128) ∨ (384 ≤ d ∧ d + k ≤ 648) ∨ 652 ≤ d) :
      readBytes (esBytes os.bytes L.state.offset V) (L.state.offset + d) k =
        readBytes os.bytes (L.state.offset + d) k := read_es_keep (by omega) h
  have tl : t.rl.block.size + 14 ≤ 100000 * s.level := by
    have := J.blockSize
    rw [ht] at this ⊢
    exact this
  have fx : Fixed (L.moved used out.size) s os.bytes := r.fixed
  exact ⟨_, _, rep_input (n' := used + n) (k' := out.size) (s' := t) r K.sb
    (copy_input_until_stop.esBytes_size _ _ _) K.bk (add_pair_to_block.blk_size) oth
    ⟨tm, by rw [ht], by rw [ht], by rw [ht]⟩ ti
    (fun d k hk h => rs d k hk (by omega))
    ((rs 12 4 (by omega) (by omega)).trans (by have := fx.state; rw [hi] at this; exact this))
    (fun hm => by
      refine copy_input_until_stop.read_es_aie (by omega) ?_
      rw [v1]
      have : t.mode ≠ .running := by rcases hm with h | h <;> rw [h] <;> decide
      simp [copy_input_until_stop.expectOf, this])
    ((copy_input_until_stop.read_es_ch (by omega)).trans (by
      rw [v2]
      cases t.rl.ch <;> rfl))
    ((copy_input_until_stop.read_es_len (by omega)).trans (by rw [v3]))
    ((rs 120 4 (by omega) (by omega)).trans (by rw [ht]; exact fx.pos))
    ((rs 660 4 (by omega) (by omega)).trans (by rw [ht]; exact fx.number))
    ((copy_input_until_stop.read_es_nb (by omega)).trans (by rw [v4]))
    ((rs 116 4 (by omega) (by omega)).trans x.numZ)
    ((copy_input_until_stop.read_es_crc (by omega)).trans (by rw [v5]))
    (fun i hi' => by rw [copy_input_until_stop.read_es_u (by omega) hi', v6])
    (fun i hi' => by
      have hc : L.arr2.offset + BZ2_compressBlock.capacity s.level ≤ ob.bytes.size := hbz
      unfold BZ2_compressBlock.capacity at hc
      have hl := I.level
      have hle := hpre.length_le
      rw [Bzip2.Proofs.Rle.Split.length_data, Bzip2.Proofs.Rle.Split.length_data] at hle
      show (add_pair_to_block.blk ob.bytes L.arr2.offset s.rl.block.size
        t.rl.block.data.toList)[L.arr2.offset + i]! = _
      rw [add_pair_to_block.blk_get! (by omega), add_pair_to_block.blkByte,
        Nat.add_sub_cancel_left, Bzip2.Proofs.Rle.Split.length_data]
      split
      · rfl
      · have hib : i < s.rl.block.size := by omega
        have e := x.data i hib
        refine e.trans ?_
        have h1 : i < s.rl.block.data.toList.length := by
          rw [Bzip2.Proofs.Rle.Split.length_data]; exact hib
        have h2 : i < t.rl.block.data.toList.length := by
          rw [Bzip2.Proofs.Rle.Split.length_data]; exact hi'
        rw [getElem!_pos _ i h1, getElem!_pos _ i h2, hpre.getElem h1])
    (fun hb => by rw [ht] at hb ⊢; exact pending_of (x.bits hb))⟩

/-- **The memory `copy_input_until_stop` leaves**, for the Oracle's `copyInput`. -/
theorem take_in (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (hi : s.outputting = false) (r : Rep E.glob (L.moved used out.size) s m os ob)
    (hz : m[L.stream.block]? = some oz) (F : Filled s input used n t)
    (J : Inv t) (ht : s.copyInput input used = (n, t)) :
    Good E L B input A s0 m0 t (used + n) out
      (copy_input_until_stop.after m
        (layOf (L.moved used out.size) s os ob oz B.inp.block (B.inp.offset + used))
        (input.size - used) (total L.totalInLo L.totalInHi + used) t n) := by
  have hy := take_in_hyps g W hi r hz
  by_cases hn : n = 0
  · subst hn
    rw [F.none rfl, copy_input_until_stop.after_zero]
    exact g
  have st := Step.takeIn (glob := E.glob) (L := L) (B := B) (A := A) (out := out) hi ht
    (Nat.pos_of_ne_zero hn) r.state r.block hz
  have ap := apart_of r.apart
  have K : Took L s.rl.block.size t.rl.block.data.toList os ob oz
      (afterVals (layOf (L.moved used out.size) s os ob oz B.inp.block (B.inp.offset + used))
        (input.size - used) (total L.totalInLo L.totalInHi + used) t n) m
      (copy_input_until_stop.after m
        (layOf (L.moved used out.size) s os ob oz B.inp.block (B.inp.offset + used))
        (input.size - used) (total L.totalInLo L.totalInHi + used) t n) :=
    ⟨copy_input_until_stop.after_sb hy.wf hn, copy_input_until_stop.after_bk hy.wf hn,
      copy_input_until_stop.after_zb hy.wf hn,
      fun _ h1 h2 h3 => copy_input_until_stop.after_ne h1 h2 h3,
      by rw [copy_input_until_stop.after_pos hn, copy_input_until_stop.cur_size],
      copy_input_until_stop.after_same hy.wf⟩
  have hv : ∀ x, x = afterVals (layOf (L.moved used out.size) s os ob oz B.inp.block
      (B.inp.offset + used)) (input.size - used) (total L.totalInLo L.totalInHi + used) t n →
      x.next = .mem B.inp.block ((B.inp.offset + used + n : Nat) : Int) ∧
      x.avail = BitVec.ofNat 32 (input.size - used - n) ∧
      x.lo = BitVec.ofNat 32 (total L.totalInLo L.totalInHi + used + n) ∧
      x.hi = BitVec.ofNat 32 ((total L.totalInLo L.totalInHi + used + n) / 2 ^ 32) ∧
      x.aie = (copy_input_until_stop.expectOf t).map (BitVec.ofNat 32) ∧
      x.ch = copy_input_until_stop.chVal t.rl.ch ∧ x.len = BitVec.ofNat 32 t.rl.len ∧
      x.nb = BitVec.ofNat 32 t.rl.block.size ∧ x.crc = t.rl.crc.toBitVec ∧
      ∀ i, x.u i = t.rl.inUse[i]! := by
    rintro x rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  generalize copy_input_until_stop.after m _ _ _ t n = m' at K st ⊢
  generalize afterVals _ _ _ t n = V at K hv
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv V rfl
  obtain ⟨oz', ez, fz⟩ := r.others.stream
  rw [show (L.moved used out.size).stream = L.stream from rfl, hz] at ez
  cases ez
  have hS := K.shape r.state r.block hz
  have hG : Grown m m' := Reshaped.grown ⟨K.size, hS⟩
  have a1 := ap.other L.arr1.block (by simp)
  have hc : closings t = closings s := by
    obtain ⟨rl, a, e⟩ := F.shape
    rw [e]
    rfl
  have a2 := ap.other L.ftab.block (by simp)
  have hd := ap.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  exact {
    rep := took_rep K r g.inv hi F J (took_others K r.others ap hz ⟨v3, v4⟩) v5
    inv := J
    mode := by
      obtain ⟨rl, a, ht⟩ := F.shape
      rw [ht]
      exact g.mode
    moved := took_moved K g W hS hz fz.room.fits hn F.used ⟨v1, v2⟩
    grown := g.grown.trans hG
    trace := g.trace.tail st
    closed := hc ▸ g.closed
    kept := fun e => by
      refine (g.kept (hc.symm.trans e)).next (K.ne _ a1.1 a1.2 (Ne.symm hd.1.1))
        (K.ne _ a2.1 a2.2 (Ne.symm hd.1.2.1)) (fun o ho => ?_)
        (Or.inr ⟨?_, ?_, fun o ho => ?_⟩)
      · obtain rfl := Option.some.inj
          ((show m[L.state.block]? = some os from r.state).symm.trans ho)
        refine ⟨_, K.sb, copy_input_until_stop.esBytes_size _ _ _, fun i hi' => ?_⟩
        unfold fieldWrites InField at hi'
        by_cases hlt : i < os.bytes.size
        · exact copy_input_until_stop.esBytes_get_same hlt (by omega) (by omega) (by omega)
            (by omega) (by omega)
        · rw [getElem!_neg _ i (by rw [copy_input_until_stop.esBytes_size]; exact hlt),
            getElem!_neg _ i hlt]
      · obtain ⟨rl, a, e⟩ := F.shape
        rw [e]
        exact hi
      · have := F.grown.length_le
        rwa [Bzip2.Proofs.Rle.Split.length_data, Bzip2.Proofs.Rle.Split.length_data] at this
      · obtain rfl := Option.some.inj ((show m[L.arr2.block]? = some ob from r.block).symm.trans ho)
        refine ⟨_, K.bk, add_pair_to_block.blk_size, fun i hi' => ?_⟩
        by_cases hlt : i < ob.bytes.size
        · rw [add_pair_to_block.blk_get! hlt, add_pair_to_block.blkByte, ite_neg (by
            rw [Bzip2.Proofs.Rle.Split.length_data]; omega)]
        · rw [getElem!_neg _ i (by rw [add_pair_to_block.blk_size]; exact hlt),
            getElem!_neg _ i hlt]
    setting := g.setting.later hG
      (fun o h1 => g.setting.clean o ((K.ne _ a2.1 a2.2 (Ne.symm hd.1.2.1)).symm.trans h1))
      (fun b _ _ nb ns' _ => by
        simp only [Own, not_or] at nb
        exact K.ne b nb.1 nb.2.2.1 (Ne.symm ns')) }

end

end Bzip2.Bridge.Fn.handle_compress

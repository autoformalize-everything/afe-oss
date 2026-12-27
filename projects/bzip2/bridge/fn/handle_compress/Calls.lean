import fn.handle_compress.Pass
import fn.handle_compress.TakeIn
import fn.handle_compress.Own
import fn.handle_compress.Close
import fn.handle_compress.HandOut

/-!
# The calls and the reads of `handle_compress`

One lemma for each thing a block does in a `Good` memory: it reads a field of the state, or it calls
a function. Each call lemma uses the callee's `Spec`, and gives the memory after it as `Good` for
the Oracle's next state.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Fixed SortDead modeCode withState outputting)

/-- The six functions `handle_compress` calls meet their `Spec`s. `dead` is about a callee of
`BZ2_compressBlock`, whose own `Spec` does not say it (`fn/BZ2_compressBlock/Grown.lean`). -/
structure Callees (E : Env) : Prop where
  out : copy_output_until_stop.Spec E (E.call "copy_output_until_stop")
  empty : isempty_RL.Spec E (E.call "isempty_RL")
  prepare : prepare_new_block.Spec E (E.call "prepare_new_block")
  inp : copy_input_until_stop.Spec E (E.call "copy_input_until_stop")
  flush : flush_RL.Spec E (E.call "flush_RL")
  close : BZ2_compressBlock.Spec E (E.call "BZ2_compressBlock")
  dead : SortDead E (E.call "BZ2_blockSort")

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
  {s0 : State} {m0 m m' : Mem} {s : State} {used : Nat} {out : ByteArray} {os ob : Obj}

theorem Good.room (g : Good E L B input A s0 m0 s used out m) (h : StackRoom E m0 5312) :
    StackRoom E m 5312 := h.of_same g.moved.same

theorem Good.room0 (g : Good E L B input A s0 m0 s used out m) (h : StackRoom E m0 5312) :
    StackRoom E m 0 := by
  have := g.room h
  unfold StackRoom at *
  omega

/-! ## Reads -/

/-- `load` of the state's field at `d`. -/
def Reads (L : Layout) (m : Mem) (d al : Nat) (v : BitVec 32) : Prop :=
  (gep L.state.ptr [(d : Int)]).run m = .ok (.mem L.state.block (L.state.offset + d : Nat), m) ∧
    (load 32 (.mem L.state.block (L.state.offset + d : Nat)) al).run m = .ok (Bits.ofBitVec v, m)

theorem Good.mode_at (g : Good E L B input A s0 m0 s used out m) :
    Reads L m 8 8 (BitVec.ofNat 32 (modeCode s.mode)) := by
  obtain ⟨os, ob, r⟩ := g.rep
  exact field r 8 8 _ rfl (by decide) (by decide) (by decide) r.fixed.mode

theorem Good.state_at (g : Good E L B input A s0 m0 s used out m) :
    Reads L m 12 4 (BitVec.ofNat 32 (if s.outputting then 1 else 2)) := by
  obtain ⟨os, ob, r⟩ := g.rep
  exact field r 12 4 _ rfl (by decide) (by decide) (by decide) r.fixed.state

theorem Good.expect_at (g : Good E L B input A s0 m0 s used out m) (h : s.mode ≠ .running) :
    Reads L m 16 8 (BitVec.ofNat 32 s.availInExpect) := by
  obtain ⟨os, ob, r⟩ := g.rep
  refine field r 16 8 _ rfl (by decide) (by decide) (by decide) (r.fixed.expect ?_)
  have := g.mode
  cases hm : s.mode with
  | idle => exact absurd hm this
  | running => exact absurd hm h
  | flushing => exact Or.inl rfl
  | finishing => exact Or.inr rfl

theorem Good.nblock_at (g : Good E L B input A s0 m0 s used out m) :
    Reads L m 108 4 (BitVec.ofNat 32 s.rl.block.size) ∧
      Reads L m 112 8 (BitVec.ofNat 32 (nblockMax s.level)) := by
  obtain ⟨os, ob, r⟩ := g.rep
  exact ⟨field r 108 4 _ rfl (by decide) (by decide) (by decide) r.nblock,
    field r 112 8 _ rfl (by decide) (by decide) (by decide) r.fixed.limit⟩

theorem Good.pos_at (g : Good E L B input A s0 m0 s used out m) (ho : s.outputting = true) :
    Reads L m 120 8 (BitVec.ofNat 32 s.stateOutPos) ∧
      Reads L m 116 4 (BitVec.ofNat 32 s.zbits.size) := by
  obtain ⟨os, ob, r⟩ := g.rep
  exact ⟨field r 120 8 _ rfl (by decide) (by decide) (by decide) r.fixed.pos,
    field r 116 4 _ rfl (by decide) (by decide) (by decide) (r.output ho).numZ⟩

/-- `s->strm->avail_in` (`bzlib.c:395`). -/
theorem Good.avail_at (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0) :
    (gep L.state.ptr []).run m = .ok (L.state.ptr, m) ∧
      (loadPtr L.state.ptr 8).run m = .ok (L.stream.ptr, m) ∧
      (gep L.stream.ptr [8]).run m = .ok (.mem L.stream.block (L.stream.offset + 8 : Nat), m) ∧
      (load 32 (.mem L.stream.block (L.stream.offset + 8 : Nat)) 8).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (input.size - used)), m) := by
  obtain ⟨os, ob, r⟩ := g.rep
  have hf := r.sroom.fits
  have ha := r.sroom.aligned
  change L.state.offset + 55768 ≤ _ at hf
  change L.state.offset % 8 = 0 at ha
  obtain ⟨oz, hz, fz⟩ := r.others.stream
  change m[L.stream.block]? = some oz at hz
  have hzz := fz.room.fits
  have hza := fz.room.aligned
  change L.stream.offset + 80 ≤ _ at hzz
  change L.stream.offset % 8 = 0 at hza
  obtain ⟨o0, h0, -⟩ := W.fields
  obtain ⟨f1, -⟩ := g.moved.fields o0 oz h0 hz
  exact ⟨copy_input_until_stop.gep_nil r.state r.sroom.live (by omega),
    copy_input_until_stop.loadPtr_field r.state r.sroom.live (by omega) ha r.fixed.back,
    copy_input_until_stop.gep_field hz fz.room.live 8 (by omega),
    copy_input_until_stop.load_field hz fz.room.live (by omega) (by omega) f1⟩

/-! ## Calls -/

/-- The state after `copy_output_until_stop`: `n` more bytes of `zbits` are out. -/
theorem call_out (c : Callees E) (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312) (ho : s.outputting = true)
    {n : Nat} (hn : n = min (A - out.size) (s.zbits.size - s.stateOutPos)) :
    ∃ m', (E.call "copy_output_until_stop" [.ptr L.state.ptr]).run m =
        .ok (.int 8 (Bits.ofBitVec (if 0 < n then 1 else 0)), m') ∧
      (0 < n → Good E L B input A s0 m0 { s with stateOutPos := s.stateOutPos + n } used
        (out ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n)) m') ∧
      (n = 0 → m' = m) := by
  obtain ⟨os, ob, r⟩ := g.rep
  obtain ⟨oz, hz, -⟩ := r.others.stream
  change m[L.stream.block]? = some oz at hz
  have hoo : ∃ oo : Obj, 0 < A → m[B.out.block]? = some oo := by
    by_cases hA : 0 < A
    · obtain ⟨q, q0, -⟩ := W.out hA
      obtain ⟨a, e, -⟩ := g.moved.shape _ _ q0
      exact ⟨_, fun _ => e⟩
    · exact ⟨oz, fun h => absurd h hA⟩
  obtain ⟨oo, hoo⟩ := hoo
  have hy := hand_hyps g W ho r hz hoo
  have hc : copy_output_until_stop.count (A - out.size) s.stateOutPos s.zbits.size = n := by
    rw [hn, copy_output_until_stop.count, Nat.min_comm]
  obtain ⟨v, m', e, p⟩ := c.out [.ptr L.state.ptr] m (g.room0 hs) ⟨_, _, _, _, _, rfl, hy⟩
  obtain ⟨p1, p2⟩ := p _ _ _ _ _ rfl hy
  rw [hc] at p1
  refine ⟨m', ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rw [e, p1]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega)]
    · rw [ite_eq_right h0, ite_eq_left (by omega)]
  · rw [p2]
    exact hand_out g W ho r hz hoo hn h0
  · rw [p2, copy_output_until_stop.after, ite_eq_left (hc.trans h0)]

theorem call_empty (c : Callees E) (g : Good E L B input A s0 m0 s used out m)
    (hs : StackRoom E m0 5312) :
    (E.call "isempty_RL" [.ptr L.state.ptr]).run m =
      .ok (.int 8 (Bits.ofBitVec (if s.rlEmpty then 1 else 0)), m) := by
  obtain ⟨os, ob, r⟩ := g.rep
  have hy := empty_hyps r g.inv
  obtain ⟨v, m', e, p1, p2⟩ := c.empty [.ptr L.state.ptr] m (g.room0 hs) ⟨_, _, _, _, rfl, hy⟩
  rw [e, p1, p2 _ _ _ _ rfl hy]
  cases s.rlEmpty <;> rfl

/-- `prepare_new_block (s); s->state = BZ_S_INPUT;` (`bzlib.c:375-376`). -/
theorem call_prepare (c : Callees E) (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312) (ho : s.outputting = true)
    (hn : s.blockNo + 1 < 2 ^ 31)
    (hne : ¬ (s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true))
    (read : s.zbits.size ≤ s.stateOutPos) :
    ∃ m1 m', (E.call "prepare_new_block" [.ptr L.state.ptr]).run m = .ok (.void, m1) ∧
      (gep L.state.ptr [((12 : Nat) : Int)]).run m1 =
        .ok (.mem L.state.block (L.state.offset + 12 : Nat), m1) ∧
      (store (Bits.ofBitVec (2 : BitVec 32)) (.mem L.state.block (L.state.offset + 12 : Nat)) 4).run
        m1 = .ok ((), m') ∧
      Good E L B input A s0 m0 s.prepareNewBlock used out m' := by
  obtain ⟨os, ob, r⟩ := g.rep
  have hy := prepare_hyps r hn
  obtain ⟨v, m1, e, p⟩ := c.prepare [.ptr L.state.ptr] m (g.room0 hs) ⟨_, _, _, _, rfl, hy⟩
  obtain ⟨rfl, p2⟩ := p _ _ _ _ rfl hy
  have hz : (prepare_new_block.est os.bytes L.state.offset s.prepareNewBlock).size =
      os.bytes.size := by simp
  obtain ⟨o1, -, o3⟩ := BZ2_compressBlock.withState_ops (L := L) r.state r.sroom hz 12 4 _ rfl
    (by decide) (by decide) (by decide)
  refine ⟨m1, _, e, ?_, ?_, good_prepare g W r ho hn hne read⟩
  · rw [p2]
    exact o1
  · rw [p2]
    exact o3 _

theorem call_in (c : Callees E) (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312) (hi : s.outputting = false)
    (hf : s.rl.block.size < nblockMax s.level) :
    ∃ m', (E.call "copy_input_until_stop" [.ptr L.state.ptr]).run m =
        .ok (.int 8 (Bits.ofBitVec (if 0 < (s.copyInput input used).1 then 1 else 0)), m') ∧
      Good E L B input A s0 m0 (s.copyInput input used).2 (used + (s.copyInput input used).1) out
        m' := by
  obtain ⟨os, ob, r⟩ := g.rep
  obtain ⟨oz, hz, -⟩ := r.others.stream
  change m[L.stream.block]? = some oz at hz
  have hy := take_in_hyps g W hi r hz
  obtain ⟨v, m', e, p⟩ := c.inp [.ptr L.state.ptr] m (g.room0 hs) ⟨_, _, _, _, _, rfl, hy⟩
  obtain ⟨rfl, p2⟩ := p _ _ _ _ _ rfl hy
  refine ⟨m', e, ?_⟩
  rw [p2]
  exact take_in g W hi r hz (fill_core s g.moved.used_le) (fill_inv g.inv g.moved.used_le hf).1 rfl

theorem call_flush (c : Callees E) (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312) (hi : s.outputting = false)
    (hp : BZ2_compressBlock.PairRoom (nblockMax s.level) s.rl)
    (last : s.mode ≠ .running ∧ s.availInExpect = 0) :
    ∃ m', (E.call "flush_RL" [.ptr L.state.ptr]).run m = .ok (.void, m') ∧
      Good E L B input A s0 m0 s.flushRL used out m' := by
  obtain ⟨os, ob, r⟩ := g.rep
  have hy := flush_hyps r g.inv hi
  obtain ⟨v, m', e, p⟩ := c.flush [.ptr L.state.ptr] m (g.room0 hs) ⟨_, _, _, _, _, _, _, rfl, hy⟩
  obtain ⟨rfl, p2⟩ := p _ _ _ _ _ _ _ rfl hy
  refine ⟨m', e, ?_⟩
  rw [p2]
  exact good_flush g W r hi hp last

/-- `BZ2_compressBlock (s, v); s->state = BZ_S_OUTPUT;` (`bzlib.c:386-387` and `391-392`). -/
theorem call_close (c : Callees E) (g : Good E L B input A s0 m0 s used out m)
    (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312) (hi : s.outputting = false)
    (v : BitVec 8)
    (hl : (v != 0) = true → s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true)
    (why : nblockMax s.level ≤ s.rl.block.size ∨ (s.mode ≠ .running ∧ s.availInExpect = 0)) :
    ∃ m1 m', (E.call "BZ2_compressBlock" [.ptr L.state.ptr, .int 8 (Bits.ofBitVec v)]).run m =
        .ok (.void, m1) ∧
      (gep L.state.ptr [((12 : Nat) : Int)]).run m1 =
        .ok (.mem L.state.block (L.state.offset + 12 : Nat), m1) ∧
      (store (Bits.ofBitVec (1 : BitVec 32)) (.mem L.state.block (L.state.offset + 12 : Nat)) 4).run
        m1 = .ok ((), m') ∧
      Good E L B input A s0 m0 (s.compressBlock (v != 0)) used out m' := by
  have hy := close_hyps g hi c.dead
  obtain ⟨w, m1, e, rfl, p⟩ := c.close [.ptr L.state.ptr, .int 8 (Bits.ofBitVec v)] m (g.room hs)
    ⟨L.moved used out.size, s, v, rfl, hy⟩
  obtain ⟨⟨os, ob, l⟩, f, ch, gr⟩ := p (L.moved used out.size) s v rfl hy
  have hf : BZ2_compressBlock.Frame L m m1 := ⟨f.other, f.same, f.clean⟩
  have h1 : m1[L.state.block]? = some os := l.state
  obtain ⟨p', q', r⟩ := g.rep
  have hr := l.rep r.apart g.inv hl
  have hb : (outputting L os.bytes).size = os.bytes.size := bsW.writeBytes_size _ _ _
  have hro : BZ2_compressBlock.Region L.state 8 55768 os :=
    ⟨hr.sroom.live, hr.sroom.writable, hr.sroom.aligned, by
      have := hr.sroom.fits
      change _ ≤ (outputting L os.bytes).size at this
      rw [hb] at this
      exact this⟩
  refine ⟨m1, _, e, BZ2_compressBlock.field_gep (L := L) h1 hro 12 (by decide),
    BZ2_compressBlock.field_store (L := L) h1 hro 12 4 (by decide) (by decide) (by decide) _,
    good_close (L := L) g W hi hl why l hf ch (gr c.dead)⟩

end

end Bzip2.Bridge.Fn.handle_compress

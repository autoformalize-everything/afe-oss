import fn.handle_compress.Fill
import fn.handle_compress.Window
import fn.copy_input_until_stop.Caller
import fn.copy_output_until_stop.Spec
import fn.flush_RL.Spec
import fn.prepare_new_block.Spec
import fn.isempty_RL.Spec
import Mathlib.Logic.Relation

/-!
# What the callees do to the memory

`Step` is one call that changes the memory, with the callee's own description of what it leaves, and
`Trace` the calls of one invocation, one after the other. It loses nothing of what the callees'
`Spec`s say: for four of them it is the exact memory, and for `BZ2_compressBlock` it is `Leaves`,
`Frame` and `Changed`. (`isempty_RL` changes nothing.) Each step has the conditions under which the
Oracle, and the C, get to it.

Two things that a caller can read off a trace are proved here and in `State.lean`:

* `Trace.still`: a call that finds nothing to do (`NoWork`) leaves the memory as it was.
* `Kept`: a call that closes no block leaves `arr1` and `ftab` alone. In the state only the
  fields of `fieldWrites` change, and in `arr2` only bytes of the block.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Leaves Frame Changed InField withState outputting)

/-- `copy_output_until_stop`'s layout. `oo` is the output's object. -/
def outLay (L : Layout) (B : Buffers) (s : State) (out : ByteArray) (os ob oz oo : Obj) :
    copy_output_until_stop.Lay where
  sb := L.state.block
  so := L.state.offset
  os := os
  zb := L.stream.block
  zo := L.stream.offset
  oz := oz
  cb := L.arr2.block
  co := L.arr2.offset + s.rl.block.size
  oc := ob
  ob := B.out.block
  oo := B.out.offset + out.size
  oout := oo

/-- The state's bytes after `prepare_new_block` and `s->state = BZ_S_INPUT` (`bzlib.c:376`). -/
def freshBytes (L : Layout) (s : State) (a : Array Byte) : Array Byte :=
  writeBytes (prepare_new_block.est a L.state.offset s.prepareNewBlock) (L.state.offset + 12)
    (encode 32 (2 : BitVec 32))

/-- A point between two calls: the Oracle's state, the bytes of input taken, the bytes handed out,
and the memory. -/
structure Stage where
  s : State
  used : Nat
  out : ByteArray
  m : Mem

/-- A call that changes the memory, and the store of `s->state` after it. -/
inductive Step (glob : String → Ptr) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) :
    Stage → Stage → Prop
  /-- `copy_output_until_stop` (`bzlib.c:370`), when it copies `n > 0` bytes. -/
  | copyOut {s : State} {used : Nat} {out : ByteArray} {m : Mem} {os ob oz oo : Obj} {n : Nat}
      (ho : s.outputting = true) (hn : n = min (A - out.size) (s.zbits.size - s.stateOutPos))
      (h0 : 0 < n) (hs : m[L.state.block]? = some os) (hb : m[L.arr2.block]? = some ob)
      (hz : m[L.stream.block]? = some oz) (hoo : m[B.out.block]? = some oo) :
      Step glob L B input A ⟨s, used, out, m⟩
        ⟨{ s with stateOutPos := s.stateOutPos + n }, used,
          out ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n),
          copy_output_until_stop.after m (outLay L B s out os ob oz oo) (A - out.size)
            s.stateOutPos s.zbits.size (total L.totalOutLo L.totalOutHi + out.size)⟩
  /-- `prepare_new_block`, and `s->state = BZ_S_INPUT` (`bzlib.c:375-376`). -/
  | prepare {s : State} {used : Nat} {out : ByteArray} {m : Mem} {os : Obj}
      (ho : s.outputting = true) (read : s.zbits.size ≤ s.stateOutPos)
      (go : ¬ (s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true))
      (hs : m[L.state.block]? = some os) :
      Step glob L B input A ⟨s, used, out, m⟩ ⟨s.prepareNewBlock, used, out,
        m.set! L.state.block { os with bytes := freshBytes L s os.bytes }⟩
  /-- `copy_input_until_stop` (`bzlib.c:383`), when it takes `n > 0` bytes. -/
  | takeIn {s t : State} {used : Nat} {out : ByteArray} {m : Mem} {os ob oz : Obj} {n : Nat}
      (hi : s.outputting = false) (ht : s.copyInput input used = (n, t)) (h0 : 0 < n)
      (hs : m[L.state.block]? = some os) (hb : m[L.arr2.block]? = some ob)
      (hz : m[L.stream.block]? = some oz) :
      Step glob L B input A ⟨s, used, out, m⟩ ⟨t, used + n, out,
        copy_input_until_stop.after m (copy_input_until_stop.layOf (L.moved used out.size) s
          os ob oz B.inp.block (B.inp.offset + used)) (input.size - used)
          (total L.totalInLo L.totalInHi + used) t n⟩
  /-- `flush_RL` (`bzlib.c:385`). -/
  | flush {s : State} {used : Nat} {out : ByteArray} {m : Mem}
      (hi : s.outputting = false) (last : s.mode ≠ .running ∧ s.availInExpect = 0) :
      Step glob L B input A ⟨s, used, out, m⟩ ⟨s.flushRL, used, out,
        flush_RL.after m L.state.block L.state.offset L.arr2.block L.arr2.offset
          s.rl.block.size s.flushRL.rl⟩
  /-- `BZ2_compressBlock`, and `s->state = BZ_S_OUTPUT` (`bzlib.c:386-387`, `391-392`). The callee
  leaves `m1`. -/
  | close {s : State} {used : Nat} {out : ByteArray} {m m1 : Mem} {os ob : Obj} (last : Bool)
      (hi : s.outputting = false)
      (why : nblockMax s.level ≤ s.rl.block.size ∨ (s.mode ≠ .running ∧ s.availInExpect = 0))
      (leaves : Leaves glob (L.moved used out.size) s last (closeBlock s.level s.workFactor
        s.blockNo s.combinedCRC s.bits s.rl last) m1 os ob)
      (frame : Frame L m m1)
      (changed : Changed (L.moved used out.size) s (closeBlock s.level s.workFactor
        s.blockNo s.combinedCRC s.bits s.rl last).zbits.size m m1) :
      Step glob L B input A ⟨s, used, out, m⟩ ⟨s.compressBlock last, used, out,
        withState m1 L os (outputting L os.bytes)⟩

/-- The calls that change the memory, one after the other. -/
abbrev Trace (glob : String → Ptr) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) :
    Stage → Stage → Prop := Relation.ReflTransGen (Step glob L B input A)

/-- The call finds nothing to do: there is no room for the output that waits (`bzlib.c:371`), or the
stream is finished (`bzlib.c:372-374`), or there is no input, and no flush or finish is at its
end (`bzlib.c:395`). -/
def NoWork (s : State) (input : ByteArray) (A : Nat) : Prop :=
  (s.outputting = true ∧ s.stateOutPos < s.zbits.size ∧ A = 0) ∨
  (s.outputting = true ∧ s.zbits.size ≤ s.stateOutPos ∧ s.mode = .finishing ∧
    s.availInExpect = 0 ∧ s.rlEmpty = true) ∨
  (s.outputting = false ∧ input.size = 0 ∧ (s.mode = .running ∨ s.availInExpect ≠ 0))

/-- **Without work, nothing changes.** -/
theorem Trace.still {glob : String → Ptr} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
    {s : State} {m : Mem} {y : Stage}
    (h : Trace glob L B input A ⟨s, 0, .empty, m⟩ y) (w : NoWork s input A)
    (room : s.outputting = false → s.rl.block.size < nblockMax s.level) :
    y = ⟨s, 0, .empty, m⟩ := by
  induction h with
  | refl => rfl
  | tail _ st ih =>
    subst ih
    exfalso
    have he : (ByteArray.empty).size = 0 := rfl
    cases st with
    | copyOut ho hn h0 =>
      rcases w with ⟨-, -, w⟩ | ⟨-, w, -⟩ | ⟨w, -⟩
      · omega
      · omega
      · rw [ho] at w; cases w
    | prepare ho read go =>
      rcases w with ⟨-, w, -⟩ | ⟨-, -, w⟩ | ⟨w, -⟩
      · omega
      · exact go w
      · rw [ho] at w; cases w
    | takeIn hi ht h0 =>
      rcases w with ⟨w, -⟩ | ⟨w, -⟩ | ⟨-, w, -⟩
      · rw [hi] at w; cases w
      · rw [hi] at w; cases w
      · have := (fill_core s (input := input) (pos := 0) (Nat.zero_le _)).used
        rw [ht] at this
        dsimp only at this
        omega
    | flush hi last =>
      rcases w with ⟨w, -⟩ | ⟨w, -⟩ | ⟨-, -, w⟩
      · rw [hi] at w; cases w
      · rw [hi] at w; cases w
      · exact w.elim last.1 fun h => h last.2
    | close _ hi why =>
      rcases w with ⟨w, -⟩ | ⟨w, -⟩ | ⟨-, -, w⟩
      · rw [hi] at w; cases w
      · rw [hi] at w; cases w
      · have := room hi
        rcases why with h | h
        · omega
        · exact w.elim h.1 fun e => e h.2

/-- The number of the block that is being filled, or of the next one if the block is closed. It
goes up when a block is closed, and at no other time. -/
def closings (s : State) : Nat := s.blockNo + if s.outputting then 1 else 0

/-- The bytes of the state that a call which closes no block may change: `state` and
`avail_in_expect`, the pending run, `nblock`, `numZ` and `state_out_pos`, `inUse`, `blockCRC` and
`blockNo` (`bzlib_private.h:195-250`). -/
def fieldWrites (L : Layout) (i : Nat) : Prop :=
  InField L 12 8 i ∨ InField L 92 8 i ∨ InField L 108 4 i ∨ InField L 116 8 i ∨
    InField L 128 256 i ∨ InField L 648 4 i ∨ InField L 660 4 i

/-- What a call that closes no block leaves alone in the compressor's objects. `s` is the state
after it. -/
structure Kept (L : Layout) (s : State) (m0 m : Mem) : Prop where
  arr1 : m[L.arr1.block]? = m0[L.arr1.block]?
  ftab : m[L.ftab.block]? = m0[L.ftab.block]?
  state : ∀ o, m0[L.state.block]? = some o → ∃ a : Array Byte,
    m[L.state.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ fieldWrites L i → a[i]! = o.bytes[i]!
  /-- Only bytes of the block that is being filled have changed. -/
  arr2 : ∀ o, m0[L.arr2.block]? = some o → ∃ a : Array Byte,
    m[L.arr2.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ (L.arr2.offset ≤ i ∧ i < L.arr2.offset + s.rl.block.size) → a[i]! = o.bytes[i]!
  /-- If the block is still being copied out, none has. -/
  out : s.outputting = true → m[L.arr2.block]? = m0[L.arr2.block]?

theorem Kept.refl (L : Layout) (s : State) (m : Mem) : Kept L s m m where
  arr1 := rfl
  ftab := rfl
  state o h := ⟨o.bytes, h, rfl, fun _ _ => rfl⟩
  arr2 o h := ⟨o.bytes, h, rfl, fun _ _ => rfl⟩
  out _ := rfl

/-- One more call that closes no block. -/
theorem Kept.next {L : Layout} {s s' : State} {m0 m m' : Mem} (h : Kept L s m0 m)
    (h1 : m'[L.arr1.block]? = m[L.arr1.block]?) (h2 : m'[L.ftab.block]? = m[L.ftab.block]?)
    (h3 : ∀ o, m[L.state.block]? = some o → ∃ a : Array Byte,
      m'[L.state.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
      ∀ i, ¬ fieldWrites L i → a[i]! = o.bytes[i]!)
    (h4 : m'[L.arr2.block]? = m[L.arr2.block]? ∧ s.outputting = true ∨
      s'.outputting = false ∧ s.rl.block.size ≤ s'.rl.block.size ∧
      ∀ o, m[L.arr2.block]? = some o → ∃ a : Array Byte,
        m'[L.arr2.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
        ∀ i, ¬ (L.arr2.offset ≤ i ∧ i < L.arr2.offset + s'.rl.block.size) →
          a[i]! = o.bytes[i]!) : Kept L s' m0 m' where
  arr1 := h1.trans h.arr1
  ftab := h2.trans h.ftab
  state o ho := by
    obtain ⟨a, e, z, k⟩ := h.state o ho
    obtain ⟨a', e', z', k'⟩ := h3 _ e
    exact ⟨a', e', z'.trans z, fun i hi => (k' i hi).trans (k i hi)⟩
  arr2 o ho := by
    rcases h4 with ⟨e, ho'⟩ | ⟨-, le, h4⟩
    · exact ⟨o.bytes, (e.trans (h.out ho')).trans ho, rfl, fun _ _ => rfl⟩
    · obtain ⟨a, e, z, k⟩ := h.arr2 o ho
      obtain ⟨a', e', z', k'⟩ := h4 _ e
      exact ⟨a', e', z'.trans z, fun i hi => (k' i hi).trans (k i fun hc => hi (by omega))⟩
  out ho := by
    rcases h4 with ⟨e, ho'⟩ | ⟨hn, -⟩
    · exact e.trans (h.out ho')
    · rw [ho] at hn; cases hn

end Bzip2.Bridge.Fn.handle_compress

import fn.BZ2_compressBlock.Proof
import fn.BZ2_compressBlock.After

/-! # What a caller may assume of `BZ2_compressBlock`

`BZ2_compressBlock (s, is_last_block)` is called by `handle_compress` (`bzlib.c:386`, `391`) on the
compressor's state with its block open: `Rep` and `Inv` (`StateMem.lean`, `StateInv.lean`), with
`outputting = false` (`s->state = BZ_S_INPUT`), and `Caller` (`Sort.lean`). It leaves what the
Oracle's `closeBlock` returns (`Leaves`, `Closed.lean`) and the caller's other objects as they were
(`Frame`). `Changed` (`Scratch.lean`) accounts for the other bytes of the state and the workspaces.
The objects it adds are dead if those that `BZ2_blockSort` adds are (`Grown`, `SortDead`).
`After.lean` turns that into `Rep` and `Inv` of the Oracle's `State.compressBlock` once the caller
has set `s->state`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)

/-- The arguments of a call: `s` and `is_last_block`, a `Bool` (`UChar`), true if not zero. -/
def callArgs (L : Layout) (v : BitVec 8) : List Val :=
  [.ptr L.state.ptr, .int 8 (Bits.ofBitVec v)]

/-- What a call needs: the memory represents the state `s`, whose block is open. -/
structure Hyps (E : Env) (L : Layout) (s : State) (m : Mem) : Prop where
  rep : ∃ os ob, Rep E.glob L s m os ob
  inv : Inv s
  input : s.outputting = false
  caller : Caller E L m

/-- The calls `Spec` speaks of. -/
def Pre (E : Env) (args : List Val) (m : Mem) : Prop :=
  ∃ L s v, args = callArgs L v ∧ Hyps E L s m

/-- What such a call does: it returns `void` and, for every state the memory represents, leaves
the Oracle's closing of it. -/
def Post (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .void ∧ ∀ L s v, args = callArgs L v → Hyps E L s m →
    (∃ os ob, Leaves E.glob L s (v != 0) (closeBlock s.level s.workFactor s.blockNo
      s.combinedCRC s.bits s.rl (v != 0)) m' os ob) ∧ Frame L m m' ∧
      Changed L s (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl
        (v != 0)).zbits.size m m' ∧
      (SortDead E (E.call "BZ2_blockSort") → Grown m m')

/-- What a caller may assume of `E.call "BZ2_compressBlock"`, from a memory with room for the
5312 bytes of its deepest callee (`Stack.lean`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 5312 → Pre E args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E args m r m'

/-- Blocks of fuel that are enough. -/
def fuelBound : Nat := 13

/-- `entry` on `callArgs`: `BZ2_compressBlock_refines`. -/
theorem entry_run (E : Env) (c : Callees E) (L : Layout) (s : State) (m : Mem) (v : BitVec 8)
    (hs : StackRoom E m 5312) (h : Hyps E L s m) :
    ∃ m', (∀ fuel, fuelBound ≤ fuel → (entry E fuel (callArgs L v)).run m = .ok (.void, m')) ∧
      (∃ os ob, Leaves E.glob L s (v != 0) (closeBlock s.level s.workFactor s.blockNo
        s.combinedCRC s.bits s.rl (v != 0)) m' os ob) ∧ Frame L m m' ∧
      Changed L s (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl
        (v != 0)).zbits.size m m' ∧
      (SortDead E (E.call "BZ2_blockSort") → Grown m m') := by
  obtain ⟨os, ob, r⟩ := h.rep
  obtain ⟨k, hk, m', cl, f, ch, gr, e⟩ := BZ2_compressBlock_refines E c.sort c.init c.putUChar
    c.putUInt32 c.bits c.mtf c.send c.finish L s m os ob r h.inv h.input hs h.caller v
  refine ⟨m', fun fuel hf => ?_, cl, f, ch, gr⟩
  have e' := e (fuel - k)
  rw [Nat.sub_add_cancel (hk.trans hf)] at e'
  simp only [entry, callArgs, Val.asPtr, Val.asInt, dite_true, pure_bind, run_bind, e', run_pure]

/-- **`entry` meets `Spec`**, given `fuelBound` blocks of fuel, in every `E` whose callees meet
their `Spec`s (and `bsPutUInt32` `PutUInt32`). -/
theorem entry_spec (E : Env) (c : Callees E) (fuel : Nat) (hf : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hs ⟨L, s, v, rfl, h⟩
  obtain ⟨m', e, -⟩ := entry_run E c L s m v hs h
  refine ⟨.void, m', e fuel hf, rfl, fun L' s' v' ha h' => ?_⟩
  obtain ⟨m'', e', p⟩ := entry_run E c L' s' m v' hs h'
  have e2 := e' fuel hf
  rw [← ha, e fuel hf] at e2
  have : m' = m'' := (Prod.mk.inj (Except.ok.inj e2)).2
  subst this
  exact p

end Bzip2.Bridge.Fn.BZ2_compressBlock

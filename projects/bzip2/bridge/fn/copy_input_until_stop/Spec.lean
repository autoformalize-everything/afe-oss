import fn.copy_input_until_stop.Proof

/-!
# What a caller may assume of `copy_input_until_stop`

`copy_input_until_stop (s)` has one caller, `handle_compress` (`bzlib.c:383`), with the `EState`
pointer of the stream it was given. `Spec E call` says what `E.call "copy_input_until_stop"` must
do: called with `callArgs L` on a memory that meets `Hyps` for some Oracle state `s`, input
`input` from `pos` on and `total_in = T`, with room for the function's stack objects
(`StackRoom E m 0`: it has none, and neither has its callee), it returns whether
`s.copyInput input pos` takes a byte and leaves `after`, the memory of
`copy_input_until_stop_refines`.

`Post` holds for every reading of the memory that meets `Hyps`: the run is one run, so two
readings give the same result.

`entry_spec`: the lifted `entry` meets it, given that `add_pair_to_block` meets its own `Spec`,
with `fuelBound` blocks of fuel or more.

For a caller's proof: `after_zero`, `after_sb`, `after_bk`, `after_zb` and `after_ne` say what each
object holds afterwards, `read_es_ch`, `read_es_nb`, `read_z_avail`, ... (`Layout.lean`) read the
fields back, and `after_same` keeps the room on the stack.
-/

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge
open Bzip2.Oracle

/-- The argument of a call: `s` at byte `so` of object `sb`. -/
def callArgs (L : Lay) : List Val := [.ptr (.mem L.sb (L.so : Int))]

/-- Enough fuel for every call that meets `Hyps`: 12 blocks for each of the fewer than `2 ^ 32`
bytes of `avail_in`, and 5. -/
def fuelBound : Nat := 12 * 2 ^ 32 + 5

/-- The calls `Spec` speaks of: those whose argument and memory meet `Hyps`. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Lay) (s : Stream.Compress.State) (input : ByteArray) (pos T : Nat),
    args = callArgs L ∧ Hyps glob m L s input pos T

/-- What such a call does: it returns whether it took a byte, and leaves `after`. -/
def Post (glob : String → Ptr) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Lay) (s : Stream.Compress.State) (input : ByteArray) (pos T : Nat),
    args = callArgs L → Hyps glob m L s input pos T →
      r = .int 8 (Bits.ofBitVec (if 0 < (s.copyInput input pos).1 then (1 : BitVec 8) else 0)) ∧
      m' = after m L (input.size - pos) T (s.copyInput input pos).2 (s.copyInput input pos).1

/-- What a caller may assume of `E.call "copy_input_until_stop"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E.glob args m r m'

/-- `entry`, as `Env.call` runs it, on a call that meets `Hyps`:
`copy_input_until_stop_refines`'s result. -/
theorem entry_run (E : Env) (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block")) {m : Mem}
    {L : Lay} {s : Stream.Compress.State} {input : ByteArray} {pos T : Nat}
    (hs : StackRoom E m 0) (h : Hyps E.glob m L s input pos T) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs L)).run m =
      .ok (.int 8 (Bits.ofBitVec (if 0 < (s.copyInput input pos).1 then (1 : BitVec 8) else 0)),
        after m L (input.size - pos) T (s.copyInput input pos).2 (s.copyInput input pos).1) := by
  obtain ⟨k, hk, hrun⟩ := copy_input_until_stop_refines E hc m L s input pos T hs h
  have hA := h.avail_lt
  have e := hrun (fuel - k)
  rw [show fuel - k + k = fuel by unfold fuelBound at hfuel; omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "copy_input_until_stop"`), in any
`Env` where `add_pair_to_block` meets its `Spec`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block"))
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs ⟨L, s, input, pos, T, rfl, h⟩
  refine ⟨_, _, entry_run E hc hs h fuel hfuel, ?_⟩
  intro L' s' input' pos' T' hargs h'
  have e := entry_run E hc hs h' fuel hfuel
  rw [← hargs, entry_run E hc hs h fuel hfuel] at e
  simpa only [Except.ok.injEq, Prod.mk.injEq] using e

/-! ## Reading `after` -/

section
variable {glob : String → Ptr} {m : Mem} {L : Lay} {A T n : Nat} {s' : Stream.Compress.State}

/-- The values of the fields after `n > 0` bytes. -/
def afterVals (L : Lay) (A T : Nat) (s' : Stream.Compress.State) (n : Nat) : Vals :=
  vals ((expectOf s').map (BitVec.ofNat 32)) s'.rl (.mem L.ib ((L.io + n : Nat) : Int)) (A - n)
    (T + n)

theorem after_zero : after m L A T s' 0 = m := by simp [after]

theorem after_pos (hn : n ≠ 0) : after m L A T s' n = cur m L (afterVals L A T s' n) := by
  rw [after, ite_neg hn, afterVals]

theorem after_sb (h : Wf glob m L) (hn : n ≠ 0) : (after m L A T s' n)[L.sb]? =
    some { L.os with bytes := esBytes L.os.bytes L.so (afterVals L A T s' n) } := by
  rw [after_pos hn, cur_sb h]

theorem after_bk (h : Wf glob m L) (hn : n ≠ 0) : (after m L A T s' n)[L.bk]? =
    some { L.ob with
      bytes := add_pair_to_block.blk L.ob.bytes L.bo L.n0 s'.rl.block.data.toList } := by
  rw [after_pos hn, cur_bk h]
  rfl

theorem after_zb (h : Wf glob m L) (hn : n ≠ 0) : (after m L A T s' n)[L.zb]? =
    some { L.oz with bytes := zBytes L.oz.bytes L.zo (afterVals L A T s' n) } := by
  rw [after_pos hn, cur_zb h]

/-- The other objects are as they were. -/
theorem after_ne {b : Nat} (h1 : b ≠ L.sb) (h2 : b ≠ L.bk) (h3 : b ≠ L.zb) :
    (after m L A T s' n)[b]? = m[b]? := by
  unfold after
  split
  · rfl
  · exact cur_ne _ h1 h2 h3

/-- The stack objects are the same, so there is as much room as before. -/
theorem after_same (h : Wf glob m L) : Mem.Same m (after m L A T s' n) := by
  unfold after
  split
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · exact cur_same h _

end

end Bzip2.Bridge.Fn.copy_input_until_stop

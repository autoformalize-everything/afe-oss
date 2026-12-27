import fn.handle_compress.Proof

/-!
# `handle_compress` for its caller (`bzlib.c:360-403`)

`Spec E (E.call "handle_compress")` is what `BZ2_bzCompress` may assume. `entry_spec` proves it of
the lifted function, in any `Env` whose callees meet their `Spec`s and whose `BZ2_blockSort` adds
only dead objects (`SortDead`, `fn/BZ2_compressBlock/Grown.lean`), which no `Spec` says yet.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout SortDead)

/-- The arguments of a call: the `bz_stream *`. -/
def callArgs (L : Layout) : List Val := [.ptr L.stream.ptr]

/-- The calls `Spec` speaks of. -/
def Pre (E : Env) (args : List Val) (m : Mem) : Prop :=
  ∃ L B s input availOut, args = callArgs L ∧ Hyps E L B s input availOut m

/-- What such a call does, for every state and windows the memory represents: it returns the
Oracle's progress, and leaves the Oracle's state and output. -/
def Post (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Layout) (B : Buffers) (s : State) (input : ByteArray) (availOut : Nat),
    args = callArgs L → Hyps E L B s input availOut m →
      r = .int 8 (Bits.ofBitVec (if (s.handleCompress input availOut).1 then 1 else 0)) ∧
      Left E L B s input availOut (s.handleCompress input availOut) m m'

/-- What a caller may assume of `E.call "handle_compress"`, from a memory with room for the 5312
bytes of its deepest callee (`Stack.lean`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 5312 → Pre E args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E args m r m'

/-- Blocks of fuel that are enough for every call: `avail_in < 2 ^ 32`. -/
def fuelBound : Nat := 28 * 2 ^ 32 + 30

/-- `entry`, as `Env.call` runs it: `handle_compress_refines`'s result. -/
theorem entry_run (E : Env) (c : Callees E) (L : Layout) (B : Buffers) (s : State)
    (input : ByteArray) (availOut : Nat) (m : Mem) (hs : StackRoom E m 5312)
    (h : Hyps E L B s input availOut m) :
    ∃ m', Left E L B s input availOut (s.handleCompress input availOut) m m' ∧
      ∀ fuel, fuelBound ≤ fuel → (entry E fuel (callArgs L)).run m =
        .ok (.int 8 (Bits.ofBitVec (if (s.handleCompress input availOut).1 then 1 else 0)),
          m') := by
  obtain ⟨k, hk, m', l, e⟩ := handle_compress_refines E c.out c.empty c.prepare c.inp c.flush
    c.close c.dead L B s input availOut m hs h
  refine ⟨m', l, fun fuel hf => ?_⟩
  have hA := h.windows.in_lt
  have e := e (fuel - k)
  rw [Nat.sub_add_cancel (by unfold fuelBound at hf; omega)] at e
  simp only [entry, callArgs, Val.run_asPtr, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** in any `Env` whose callees meet theirs, under `SortDead`, given
`fuelBound` fuel. -/
theorem entry_spec (E : Env)
    (hout : copy_output_until_stop.Spec E (E.call "copy_output_until_stop"))
    (hempty : isempty_RL.Spec E (E.call "isempty_RL"))
    (hprep : prepare_new_block.Spec E (E.call "prepare_new_block"))
    (hin : copy_input_until_stop.Spec E (E.call "copy_input_until_stop"))
    (hflush : flush_RL.Spec E (E.call "flush_RL"))
    (hclose : BZ2_compressBlock.Spec E (E.call "BZ2_compressBlock"))
    (hdead : SortDead E (E.call "BZ2_blockSort"))
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  have c : Callees E := ⟨hout, hempty, hprep, hin, hflush, hclose, hdead⟩
  rintro args m hs ⟨L, B, s, input, availOut, rfl, h⟩
  obtain ⟨m', -, e⟩ := entry_run E c L B s input availOut m hs h
  refine ⟨_, m', e fuel hfuel, ?_⟩
  intro L' B' s' input' availOut' ha h'
  obtain ⟨m2, l2, e2⟩ := entry_run E c L' B' s' input' availOut' m hs h'
  have := (e fuel hfuel).symm.trans (ha ▸ e2 fuel hfuel)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj this)
  exact ⟨h1, h2 ▸ l2⟩

end Bzip2.Bridge.Fn.handle_compress

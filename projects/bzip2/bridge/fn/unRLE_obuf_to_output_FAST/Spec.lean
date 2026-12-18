import fn.unRLE_obuf_to_output_FAST.Proof

/-!
# What a caller may assume of `unRLE_obuf_to_output_FAST`

`unRLE_obuf_to_output_FAST (s)` is called by `BZ2_bzDecompress` (`bzlib.c:820-823`) with its
`DState` pointer, when `s->smallDecompress` is false. `Spec E call` says what
`E.call "unRLE_obuf_to_output_FAST"` must do (the function reads `BZ2_crc32Table` and, for a
randomised block, `BZ2_rNums`, so it depends on `E.glob`): called with `callArgs sb so` on a
memory that meets `Hyps` for some layout `L` (with `L.sb = sb`, `L.so = so`), Oracle state `o`,
room `A` and `total_out` `lo`, `hi`, and has room for the function's stack objects
(`StackRoom E m 0`: it has none), it returns the `Bool` `1` exactly when
`Output.run false o A` reports the block corrupt, and leaves `after`, the memory of
`unRLE_obuf_to_output_FAST_refines`. The state, stream, output and table ranges may be
disjoint slices of one allocation. The stream range covers its four output fields.
At zero capacity the post-state preserves the input `next_out` and requires no output object.
`Fits` accounts for all the writes and remaining room.
`after_output` reads the written bytes back from the resulting object when capacity is positive.
`entry_spec`: the lifted `entry` meets it, with `fuelBound` (`2 ^ 40`) blocks of fuel or more.

`Post` holds for every reading of the arguments that meets `Hyps`: the run is one run, so two
readings give the same result and leave the same memory.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress.Output

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32),
    args = callArgs L.sb L.so ∧ Hyps glob m L o A lo hi

/-- What such a call does: it returns whether the Oracle reports the block corrupt, as a byte,
and leaves `after` with the byte counts specified by `Fits`. -/
def Post (glob : String → Ptr) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32),
    args = callArgs L.sb L.so → Hyps glob m L o A lo hi →
      Fits o A ∧ r = .int 8 (if (run false o A).corrupt then 1 else 0) ∧ m' = after m L o A lo hi

/-- What a caller may assume of `E.call "unRLE_obuf_to_output_FAST"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E.glob args m r m'

section
variable {m : Mem} {L : Lay} {o : State} {A : Nat} {lo hi : BitVec 32}

/-- With positive capacity, the output slice of the post-state gives all physical writes,
including those on a corrupt plain block, even in an object shared with the structures or `tt`. -/
theorem after_output {glob : String → Ptr} (h : Hyps glob m L o A lo hi) (hA : 0 < A)
    (hf : Fits o A) :
    ∃ obj, (after m L o A lo hi)[L.ob]? = some obj ∧
      readBytes obj.bytes L.oo (written o A).size = outBytes (written o A).data.toList := by
  unfold after
  have := h.room
  have hb : L.oo < L.limit := by omega
  refine ⟨_, cur_obj (h.lay.b_obj hb) _ _ _ _, ?_⟩
  have hl : (outBytes (written o A).data.toList).length = (written o A).size := by simp
  have := h.lay.b_size hb
  have := hf.1
  rw [← hl]
  apply readBytes_of_get! _ _ _ (by simp; omega)
  intro i hi
  have hb : L.inBuffer L.ob (L.oo + i) := ⟨rfl, by omega, by omega⟩
  rw [curBytes_get _ _ _ _ _ _ _ (by omega), curByte,
    ite_neg (fun hs => h.lay.s_b _ _ hs hb), ite_neg (fun hz => h.lay.z_b _ _ hz hb),
    ite_pos hb, writeBytes_get! _ _ _ _ (by omega), ite_pos (by omega), Nat.add_sub_cancel_left]

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `unRLE_obuf_to_output_FAST_refines`'s result. -/
theorem entry_run (E : Env) (h : Hyps E.glob m L o A lo hi) (hroom : StackRoom E m 0)
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs L.sb L.so)).run m =
      .ok (.int 8 (if (run false o A).corrupt then 1 else 0), after m L o A lo hi) := by
  obtain ⟨-, k, hk, hkf⟩ := unRLE_obuf_to_output_FAST_refines E h hroom
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "unRLE_obuf_to_output_FAST"`),
in any `Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hroom ⟨L, o, A, lo, hi, rfl, h⟩
  refine ⟨_, _, entry_run E h hroom fuel hfuel, ?_⟩
  intro L' o' A' lo' hi' hargs h'
  refine ⟨(unRLE_obuf_to_output_FAST_refines E h' hroom).1, ?_⟩
  have e := entry_run E h' hroom fuel hfuel
  rw [← hargs, entry_run E h hroom fuel hfuel] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  exact e

end

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

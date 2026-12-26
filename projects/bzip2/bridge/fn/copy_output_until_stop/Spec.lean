import fn.copy_output_until_stop.Proof

/-!
# What a caller may assume of `copy_output_until_stop`

`handle_compress` calls `copy_output_until_stop (s)` when `s->state` is `BZ_S_OUTPUT`
(`bzlib.c:369-370`) and combines the result with `progress_out`. `Spec E call` says what
`E.call "copy_output_until_stop"` must do: called with a pointer to an `EState` in a memory that
meets `Hyps` for a layout `L`, `avail_out = A`, `state_out_pos = P`, `numZ = Z` and 64-bit
`total_out = T`, with room for its stack objects (`StackRoom E m 0`: it has none), it returns the
byte 1 if it copied anything and 0 if not, and leaves `after m L A P Z T`.

With `n = count A P Z = min (Z - P) A`, `after` is `m` when `n = 0`. Otherwise the lemmas below
read it back:

* `after_out`: the `n` bytes at the old `next_out` are the bytes `P, ..., P + n - 1` of `zbits`;
* `after_state`: `state_out_pos = P + n`, and `strm`, `zbits` and `numZ` are as they were;
* `after_stream`: `next_out` is `n` further, `avail_out = A - n` and the halves of `total_out` are
  those of `T + n`;
* `after_same`: every byte outside those ranges is as it was.

This is the output branch of `Bzip2.Oracle.Stream.Compress.State.handleCompress`, with `A` the
room left, `P` its `stateOutPos` and `Z` its `zbits.size`.

`entry_spec`: the lifted `entry` meets it, with `fuelBound` blocks of fuel or more. `Post` holds
for every reading of the arguments that meets `Hyps`: the run is one run, so two readings leave
the same memory.
-/

namespace Bzip2.Bridge.Fn.copy_output_until_stop

open Bzip2.Bridge

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb (so : Int))]

/-- Enough fuel for every call: at most five blocks for each of fewer than `2 ^ 31` bytes. -/
def fuelBound : Nat := 5 * 2 ^ 31 + 4

/-- The calls `Spec` speaks of: those whose argument and memory meet `Hyps`. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Lay) (A P Z T : Nat), args = callArgs L.sb L.so ∧ Hyps m L A P Z T

/-- What such a call does: it returns whether it copied a byte, and leaves `after`. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Lay) (A P Z T : Nat), args = callArgs L.sb L.so → Hyps m L A P Z T →
    r = .int 8 (if count A P Z = 0 then (0 : BitVec 8) else (1 : BitVec 8)) ∧
      m' = after m L A P Z T

/-- What a caller may assume of `E.call "copy_output_until_stop"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

section
variable {m : Mem} {L : Lay} {A P Z T : Nat}

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `copy_output_until_stop_safe`'s result. -/
theorem entry_run (E : Env) (hroom : StackRoom E m 0) (h : Hyps m L A P Z T) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs L.sb L.so)).run m =
      .ok (.int 8 (if count A P Z = 0 then (0 : BitVec 8) else (1 : BitVec 8)),
        after m L A P Z T) := by
  have := h.head.numZ_lt
  have e := copy_output_until_stop_safe E m L A P Z T hroom h fuel
    (by unfold fuelBound at hfuel; unfold count; omega)
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "copy_output_until_stop"`), in
any `Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hroom ⟨L, A, P, Z, T, rfl, h⟩
  refine ⟨_, _, entry_run E hroom h fuel hfuel, ?_⟩
  intro L' A' P' Z' T' hargs h'
  have e := entry_run E hroom h' fuel hfuel
  rw [← hargs, entry_run E hroom h fuel hfuel] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  exact e

/-! ## Reading `after` back -/

/-- An object after the call: only its bytes can change. -/
theorem after_obj (hn : 0 < count A P Z) {b : Nat} {o : Obj} (h : m[b]? = some o) :
    (after m L A P Z T)[b]? =
      some { o with bytes := curBytes L P (vals L A P T (count A P Z)) b o.bytes } := by
  unfold after
  rw [ite_neg (by omega), cur_obj h]

/-- The `n` bytes copied, at the `next_out` the call found. They are raw bytes: `zbits` need not
be defined for the copy. -/
theorem after_out (h : Hyps m L A P Z T) (hn : 0 < count A P Z) :
    ∃ o, (after m L A P Z T)[L.ob]? = some o ∧
      readBytes o.bytes L.oo (count A P Z) = readBytes L.oc.bytes (L.co + P) (count A P Z) := by
  have c := h.copying hn
  have ho := c.o_size
  have hc := c.c_size
  have hl := readBytes_length _ _ _ hc
  refine ⟨_, after_obj hn c.o_obj, ?_⟩
  have e := read_new (L := L) (P := P) (v := vals L A P T (count A P Z)) (b := L.ob) (o := L.oo)
    (a := L.oout.bytes) (w := readBytes L.oc.bytes (L.co + P) (count A P Z)) (by omega) (by
      intro p x h1 h2
      rw [hl] at h2
      unfold byteAt
      rw [ite_pos ⟨rfl, h1, h2⟩]
      exact get!_of_readBytes hc rfl _ (by omega))
  rwa [hl] at e

/-- The `EState`'s fields after the call. -/
theorem after_state (h : Hyps m L A P Z T) (hn : 0 < count A P Z) :
    ∃ o, (after m L A P Z T)[L.sb]? = some o ∧
      readBytes o.bytes L.so 8 = encodePtr (.mem L.zb L.zo) ∧
      readBytes o.bytes (L.so + 80) 8 = encodePtr (.mem L.cb L.co) ∧
      readBytes o.bytes (L.so + 116) 4 = encode 32 (BitVec.ofNat 32 Z) ∧
      readBytes o.bytes (L.so + 120) 4 = encode 32 (BitVec.ofNat 32 (P + count A P Z)) := by
  have r := cur_reads h.head (h.copying hn) (vals L A P T (count A P Z)) le_rfl
  exact ⟨_, after_obj hn h.head.s_obj, r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩

/-- The `bz_stream`'s output fields after the call. -/
theorem after_stream (h : Hyps m L A P Z T) (hn : 0 < count A P Z) :
    ∃ o, (after m L A P Z T)[L.zb]? = some o ∧
      readBytes o.bytes (L.zo + 24) 8 =
        encodePtr (.mem L.ob ((L.oo + count A P Z : Nat) : Int)) ∧
      readBytes o.bytes (L.zo + 32) 4 = encode 32 (BitVec.ofNat 32 (A - count A P Z)) ∧
      readBytes o.bytes (L.zo + 36) 4 = encode 32 (BitVec.ofNat 32 (T + count A P Z)) ∧
      readBytes o.bytes (L.zo + 40) 4 =
        encode 32 (BitVec.ofNat 32 ((T + count A P Z) / 2 ^ 32)) := by
  have r := cur_reads h.head (h.copying hn) (vals L A P T (count A P Z)) le_rfl
  exact ⟨_, after_obj hn h.head.z_obj, r.2.2.2.2⟩

/-- A range that shares no byte with the output, `state_out_pos` and the stream's four output
fields reads as before. -/
theorem after_same (hn : 0 < count A P Z) {b d k : Nat} {o : Obj} (ho : m[b]? = some o)
    (hk : d + k ≤ o.bytes.size) (h1 : Apart b d k L.ob L.oo (count A P Z))
    (h2 : Apart b d k L.sb (L.so + 120) 4) (h3 : Apart b d k L.zb (L.zo + 24) 20) :
    ∃ o', (after m L A P Z T)[b]? = some o' ∧ readBytes o'.bytes d k = readBytes o.bytes d k := by
  refine ⟨_, after_obj hn ho, read_same hk rfl ?_⟩
  unfold Apart at h1 h2 h3
  have hv : (vals L A P T (count A P Z)).k = count A P Z := rfl
  intro p x p1 p2
  unfold byteAt
  split_ifs <;> first | (exfalso; omega) | rfl

end

end Bzip2.Bridge.Fn.copy_output_until_stop

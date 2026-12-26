import fn.sendMTFValues.Proof

/-!
# What a caller may assume of `sendMTFValues`

`sendMTFValues (s)` is called by `BZ2_compressBlock` (`compress.c:652`), right after
`generateMTFValues (s)`, with the `EState` pointer it was given; the lifted code passes
`[.ptr arg]`. `Spec E call` says what `E.call "sendMTFValues"` must do: called with `callArgs sb so`
on a memory with room for the function's stack objects and its deepest callee
(`StackRoom E m 5312`, `Stack.lean`) that meets `Hyps` and `Room` (`State.lean`) for a call `c`
with `s` at byte `so` of object `sb`, it returns `void` and leaves a memory that

* holds the bit writer of the Oracle (`WriterAt`): `blockWrite`, the Oracle's `writeMap`,
  `writeSelectors`, `writeLengths` and `writeSymbols` over the tables `choose mtfv (nInUse + 2)`,
  after the writer at the entry, with the whole bytes before the last `bsW` call's bits
  (`blockLast`) in `zbits[0..numZ)`: what `Stream.Compress.Block.closeBlock` releases;
* holds those tables in `len`, `code`, `selector` and `selectorMtf` (`TablesAt`);
* changes no byte of the caller's objects but those `callWrites` names (`numZ`, `bsBuff`,
  `bsLive`, `selector`, `selectorMtf`, `len`, `code`, `rfreq`, `len_pack`, and `zbits` from
  `numZ` on), keeps their sizes, kinds and flags, and adds only dead objects (`Unchanged`).

`entry_spec`: `entry` meets it with `fuelBound` blocks of fuel or more, in every `E` whose `bsW`,
`BZ2_hbMakeCodeLengths` and `BZ2_hbAssignCodes` meet their `Spec`s (`sendMTFValues_refines`).

`Post` holds for every reading of the argument and the memory that meets `Hyps` and `Room`: the
run is one run, so two readings leave the same memory.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (choose)

/-- The argument of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose argument and memory meet `Hyps` and `Room` for some
call `c`. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ c : Call, args = callArgs c.sb c.so ∧ Hyps m c ∧ Room m c

/-- What such a call does: it returns `void` and, for every such `c`, leaves the Oracle's bit
writer and tables, and every other byte as it was. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .void ∧ ∀ c : Call, args = callArgs c.sb c.so → Hyps m c → Room m c →
    WriterAt m' c (blockWrite c (choose c.mtfv (c.nInUse + 2)) (bsW.writer c.Z c.buff c.live))
        (blockLast c (choose c.mtfv (c.nInUse + 2))) ∧
      TablesAt m' c (choose c.mtfv (c.nInUse + 2)) ∧ Unchanged (callWrites c) m m'

/-- What a caller may assume of `E.call "sendMTFValues"`, from a memory with room for the
function's 5312 bytes of stack (`Stack.lean`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 5312 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

theorem run_asPtr (p : Ptr) (m : Mem) : (Val.asPtr (.ptr p)).run m = .ok (p, m) := rfl

/-- `entry` on `callArgs`, with `fuelBound` blocks of fuel or more: `sendMTFValues_refines`. -/
theorem entry_run (E : Env) (hb : bsW.Spec E (E.call "bsW"))
    (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
    (hac : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) (c : Call) (m : Mem)
    (hs : StackRoom E m 5312) (h : Hyps m c) (hr : Room m c) :
    ∃ m', (∀ fuel, fuelBound ≤ fuel →
        (entry E fuel (callArgs c.sb c.so)).run m = .ok (.void, m')) ∧
      WriterAt m' c (blockWrite c (choose c.mtfv (c.nInUse + 2)) (bsW.writer c.Z c.buff c.live))
        (blockLast c (choose c.mtfv (c.nInUse + 2))) ∧
      TablesAt m' c (choose c.mtfv (c.nInUse + 2)) ∧ Unchanged (callWrites c) m m' := by
  obtain ⟨m', hrun, rest⟩ := sendMTFValues_refines E hb hmk hac c m hs h hr
  refine ⟨m', fun fuel hfuel => ?_, rest⟩
  simp only [entry, callArgs, run_bind, run_asPtr, hrun fuel hfuel, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "sendMTFValues"`), in every `E`
whose callees meet their `Spec`s, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (hb : bsW.Spec E (E.call "bsW"))
    (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
    (hac : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs ⟨c, rfl, h, hr⟩
  obtain ⟨m', hrun, -⟩ := entry_run E hb hmk hac c m hs h hr
  refine ⟨.void, m', hrun fuel hfuel, rfl, fun c' hargs h' hr' => ?_⟩
  obtain ⟨m'', hrun', rest⟩ := entry_run E hb hmk hac c' m hs h' hr'
  have e := hrun' fuel hfuel
  rw [← hargs, hrun fuel hfuel] at e
  have : m' = m'' := (Prod.mk.inj (Except.ok.inj e)).2
  subst this
  exact rest

end Bzip2.Bridge.Fn.sendMTFValues

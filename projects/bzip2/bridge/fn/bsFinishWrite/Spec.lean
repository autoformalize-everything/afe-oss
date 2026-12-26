import fn.bsFinishWrite.Proof

/-!
# What a caller may assume of `bsFinishWrite`

`bsFinishWrite (s)` is called once, by `BZ2_compressBlock` after the stream trailer
(`compress.c:665`), with the `EState` pointer it was given; its lifted code passes `[.ptr arg]`.
`Spec E call` says what `E.call "bsFinishWrite"` must do: called with `callArgs sb so` on a
memory that meets `Hyps` for some writer `(Z, buff, live)` and has room for the function's
stack objects (`StackRoom E m 0`: it has none), it returns `void` and leaves `after`, the
memory of `bsFinishWrite_refines`, in which `zbits[0..numZ)` holds the bytes of the Oracle's
`BitWriter.finish` of the writer. `entry_spec`: the lifted `entry` meets it, with `fuelBound`
(11) blocks of fuel or more.

`Post` holds for every reading of the arguments and the memory that meets `Hyps`: the run is one
run, so two readings leave the same memory.
-/

namespace Bzip2.Bridge.Fn.bsFinishWrite

open Bzip2.Bridge
open Bzip2.Bridge.Fn.bsW (zbk est writer)

/-- The bytes `bsFinishWrite` leaves in `zbits[0..numZ)`: the Oracle's `finish` of the writer,
`Z` followed by the `emitted live` top bytes of `buff` (`finish_writer`). -/
def finalZ (Z : List UInt8) (buff : BitVec 32) (live : Nat) : List UInt8 :=
  (writer Z buff live).finish.data.toList

/-- The memory `bsFinishWrite` leaves (`bsFinishWrite_refines`): `m` with the `EState`'s
`numZ`, `bsBuff` and `bsLive` holding `(finalZ Z buff live).length`, `buff <<< 8 * emitted live`
and `live - 8 * emitted live`, and `zbits[Z.length ..]` holding the `emitted live` top bytes of
`buff`; every other byte unchanged. -/
def after (m : Mem) (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32)
    (live : Nat) : Mem :=
  (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 (finalZ Z buff live).length)
      (buff <<< (8 * emitted live))
      (BitVec.ofInt 32 ((live : Int) - ((8 * emitted live : Nat) : Int)))) }).set! zb
    { oz with bytes := zbk oz.bytes zo Z.length (finalZ Z buff live) }

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose argument and memory meet `Hyps`, for some writer
`(Z, buff, live)` the `EState` holds. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32) (live : Nat),
    args = callArgs sb so ∧ Hyps m sb so zb zo os oz Z buff live

/-- What such a call does: it returns `void` and leaves `after`. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32) (live : Nat),
    args = callArgs sb so → Hyps m sb so zb zo os oz Z buff live →
      r = .void ∧ m' = after m sb so zb zo os oz Z buff live

/-- What a caller may assume of `E.call "bsFinishWrite"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8} {buff : BitVec 32}
  {live : Nat}

/-- `bsFinishWrite_refines`'s memory is `after`. -/
theorem run_after (E : Env) (h : Hyps m sb so zb zo os oz Z buff live)
    (hstack : StackRoom E m 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem sb so)).run m =
        .ok ((), after m sb so zb zo os oz Z buff live) := by
  obtain ⟨k, hk, m', Z', buff', live', hrun, hZo, -, hbuff', hlive', -, -, hm', -⟩ :=
    bsFinishWrite_refines E h hstack
  subst hbuff' hlive' hm'
  rw [hZo] at hrun
  exact ⟨k, hk, hrun⟩

/-- `entry`, as `Env.call` runs it, with the argument of a call that meets `Hyps` and at least
`fuelBound` fuel: `bsFinishWrite_refines`'s result. -/
theorem entry_run (E : Env) (h : Hyps m sb so zb zo os oz Z buff live)
    (hstack : StackRoom E m 0) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so)).run m =
      .ok (.void, after m sb so zb zo os oz Z buff live) := by
  obtain ⟨k, hk, hkf⟩ := run_after E h hstack
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "bsFinishWrite"`), in any
`Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hstack ⟨sb, so, zb, zo, os, oz, Z, buff, live, rfl, h⟩
  refine ⟨.void, _, entry_run E h hstack fuel hfuel, ?_⟩
  intro sb' so' zb' zo' os' oz' Z' buff' live' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E h' hstack fuel hfuel
  rw [← hargs, entry_run E h hstack fuel hfuel] at e
  simpa using e

end

end Bzip2.Bridge.Fn.bsFinishWrite

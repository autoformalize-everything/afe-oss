import fn.bsPutUChar.Proof

/-!
# What a caller may assume of `bsPutUChar`

`bsPutUChar (s, c)` is called only by `BZ2_compressBlock`, with the `EState` pointer it was
given: the stream header `BZh` and the block size digit (`compress.c:624-627`), the block magic
(`compress.c:632-634`) and the end-of-stream magic (`compress.c:659-661`). Its lifted code passes
`[.ptr arg, .int 8 c]`, which is `callArgs` for the byte `c`.
`Spec E call` says what `E.call "bsPutUChar"` must do: called with `callArgs sb so c` on a memory
that meets `bsW`'s `Hyps` for the call `bsW (s, 8, c)` it makes, and has room for the function's
stack objects (`StackRoom E m 0`: it has none, nor has `bsW`), it returns `void` and leaves
`Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32`, the memory of `bsPutUChar_refines`.
`entry_spec`: the lifted `entry` meets it, with one block of fuel or more, in any `Env` whose
`bsW` meets `bsW`'s `Spec`.

`Post` holds for every reading of the arguments and the memory that meets `Hyps`: the run is one
run, so two readings leave the same memory.

For a caller's proof, `bsW`'s `after_sb`, `after_zb`, `after_ne`, `holds_after` and `hyps_after`
(`fn/bsW/Spec.lean`) apply to the memory `Post` gives, and `writer_after_byte` says that the
Oracle's writer of it is `writeByte c` of the old one.
-/

namespace Bzip2.Bridge.Fn.bsPutUChar

open Bzip2.Bridge
open Bzip2.Oracle.BitIO

/-- The arguments of a call: `s` at byte `so` of object `sb`, and the byte `c`. -/
def callArgs (sb so : Nat) (c : UInt8) : List Val :=
  [.ptr (.mem sb so), .int 8 c.toBitVec]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `bsW`'s `Hyps` for
`bsW (s, 8, c)`, for some writer `(Z, buff, live)` the `EState` holds. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32) (live : Nat)
    (c : UInt8), args = callArgs sb so c ∧ Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32

/-- What such a call does: it returns `void` and leaves `bsW`'s `after` for `bsW (s, 8, c)`. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32) (live : Nat)
    (c : UInt8), args = callArgs sb so c →
      Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32 →
      r = .void ∧ m' = Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32

/-- What a caller may assume of `E.call "bsPutUChar"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

/-- The least fuel `entry` needs: the one block of `bsPutUChar` (the call of `bsW` takes none of
it). -/
def fuelBound : Nat := 1

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8} {buff : BitVec 32}
  {live : Nat} {c : UInt8}

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `bsPutUChar_refines`'s result. -/
theorem entry_run (E : Env) (hbsW : Fn.bsW.Spec E (E.call "bsW"))
    (h : Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32)
    (hstack : StackRoom E m 0) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so c)).run m =
      .ok (.void, Fn.bsW.after m sb so zb zo os oz Z buff live 8 c.toUInt32) := by
  have e := run_eq E hbsW h hstack (fuel - 1)
  rw [show fuel - 1 + 1 = fuel by unfold fuelBound at hfuel; omega] at e
  simp only [entry, callArgs, Val.asPtr, Val.asInt, dite_true, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "bsPutUChar"`), in any `Env`
whose `bsW` meets `bsW`'s `Spec`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (hbsW : Fn.bsW.Spec E (E.call "bsW")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hstack ⟨sb, so, zb, zo, os, oz, Z, buff, live, c, rfl, h⟩
  refine ⟨.void, _, entry_run E hbsW h hstack fuel hfuel, ?_⟩
  intro sb' so' zb' zo' os' oz' Z' buff' live' c' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E hbsW h' hstack fuel hfuel
  rw [← hargs, entry_run E hbsW h hstack fuel hfuel] at e
  simpa using e

/-- The Oracle's writer of the state `bsPutUChar` leaves is `writeByte c` of the old one's. -/
theorem writer_after_byte (h : Fn.bsW.Hyps m sb so zb zo os oz Z buff live 8 c.toUInt32) :
    Fn.bsW.writer (Fn.bsW.newZ Z buff live) (Fn.bsW.newBuff buff live 8 c.toUInt32)
        (live % 8 + 8) = (Fn.bsW.writer Z buff live).writeByte c :=
  Fn.bsW.writer_after h

end

end Bzip2.Bridge.Fn.bsPutUChar

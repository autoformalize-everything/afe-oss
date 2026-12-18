import fn.BZ2_hbMakeCodeLengths.Proof

/-!
# What a caller may assume of `BZ2_hbMakeCodeLengths`

`Spec E call`: called with `len`, `freq`, `alphaSize`, `maxLen` as `callArgs` gives them, on a
memory with room for the function's stack objects (`StackRoom E m 5216`) that meets `Hyps`
(`Proof.lean`) for the counts `F` (`alphaSize = F.size`), with `15 ≤ maxLen < 2 ^ 31`, the call
returns `void` and leaves `after`: `len`'s `alphaSize` bytes hold the Oracle's lengths
(`Oracle.Compress.Huffman.makeCodeLengths F maxLen`), every other byte of the caller's objects as
it was, and three dead stack objects pushed after them, at the addresses the placement gave them.
`entry_spec`: `entry` meets it with `fuelBound` blocks of fuel or more
(`hbMakeCodeLengths_refines`).

`CallPost` holds for every reading of the arguments that meets the preconditions: `entry_run`
gives the same run for each, so they agree on what it leaves.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (makeCodeLengths)

/-- The arguments of a call: `len` at byte `lo` of object `lb`, `freq` at byte `fo` of object
`fb`, `alphaSize = F.size`, `maxLen = mx`. -/
def callArgs (lb lo fb fo : Nat) (F : Array Nat) (mx : Nat) : List Val :=
  [.ptr (.mem lb lo), .ptr (.mem fb fo), .int 32 (BitVec.ofNat 32 F.size),
    .int 32 (BitVec.ofNat 32 mx)]

/-- A call's precondition: its arguments are `callArgs` of counts `F` and arrays that, with the
memory, meet `Hyps`, and `15 ≤ maxLen < 2 ^ 31` (`sendMTFValues` passes 17,
`compress.c:450-451`). -/
def CallPre (args : List Val) (m : Mem) : Prop :=
  ∃ (lb lo fb fo : Nat) (ol ofr : Obj) (F : Array Nat) (mx : Nat),
    args = callArgs lb lo fb fo F mx ∧ Hyps m lb lo fb fo ol ofr F ∧ 15 ≤ mx ∧ mx < 2 ^ 31

/-- A call's postcondition: it returns `void` and leaves `after`: the Oracle's lengths in `len`'s
`alphaSize` bytes, every other byte of the caller's objects unchanged, and the three local arrays
dead after them, at the addresses the placement `E` gave them. -/
def CallPost (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .void ∧ ∀ (lb lo fb fo : Nat) (ol ofr : Obj) (F : Array Nat) (mx : Nat),
    args = callArgs lb lo fb fo F mx → Hyps m lb lo fb fo ol ofr F → 15 ≤ mx → mx < 2 ^ 31 →
    ∃ H W P : Nat → Option Nat,
      m' = after E m lb ol (putLens ol.bytes lo (makeCodeLengths F mx) F.size) H W P

/-- What a caller may assume of `E.call "BZ2_hbMakeCodeLengths"`, from a memory with room for the
function's 5216 bytes of stack objects (`Stack.lean`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 5216 → CallPre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ CallPost E args m r m'

theorem run_asPtr (p : Ptr) (m : Mem) : (Val.asPtr (.ptr p)).run m = .ok (p, m) := rfl

theorem run_asInt32 (v : BitVec 32) (m : Mem) : (Val.asInt 32 (.int 32 v)).run m = .ok (v, m) :=
  rfl

/-- `entry` on `callArgs`, with `fuelBound` blocks of fuel or more: `hbMakeCodeLengths_refines`. -/
theorem entry_run (E : Env) {m : Mem} {lb lo fb fo : Nat} {ol ofr : Obj} {F : Array Nat}
    {mx : Nat} (h : Hyps m lb lo fb fo ol ofr F) (hs : StackRoom E m 5216) (hmx15 : 15 ≤ mx)
    (hmx : mx < 2 ^ 31) :
    ∃ H W P : Nat → Option Nat, ∀ fuel, fuelBound ≤ fuel →
      (entry E fuel (callArgs lb lo fb fo F mx)).run m =
        .ok (.void, after E m lb ol (putLens ol.bytes lo (makeCodeLengths F mx) F.size) H W P) := by
  obtain ⟨k, hk, H, W, P, hrun⟩ := hbMakeCodeLengths_refines E h hs hmx15 hmx
  refine ⟨H, W, P, fun fuel hfuel => ?_⟩
  have hrun' := hrun (fuel - k)
  rw [show fuel - k + k = fuel by omega] at hrun'
  simp only [entry, callArgs, run_bind, run_asPtr, run_asInt32, hrun', run_pure]

/-- `entry` meets `Spec` with `fuelBound` blocks of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hs ⟨lb, lo, fb, fo, ol, ofr, F, mx, rfl, h, hmx15, hmx⟩
  obtain ⟨H, W, P, hrun⟩ := entry_run E h hs hmx15 hmx
  refine ⟨.void, _, hrun fuel hfuel, rfl, ?_⟩
  intro lb' lo' fb' fo' ol' ofr' F' mx' hargs h' hmx15' hmx'
  obtain ⟨H', W', P', hrun'⟩ := entry_run E h' hs hmx15' hmx'
  have e := hrun' fuel hfuel
  rw [← hargs, hrun fuel hfuel] at e
  exact ⟨H', W', P', (Prod.mk.inj (Except.ok.inj e)).2⟩

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

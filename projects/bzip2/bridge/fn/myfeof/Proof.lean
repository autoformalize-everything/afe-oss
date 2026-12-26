import Bzip2.Bridge.Proofs.Ops
import fn.myfeof.Lifted
import fn.myfeof.Spec

/-!
# `myfeof` refines `File.atEof` (`bzlib.c:905-912`)

The lifted comparison uses the 32-bit value -1 for EOF, which no byte `fgetc` returns is equal
to. On that path the entry block jumps straight to the return block. The other path spends one
more block calling `ungetc`, whose result it ignores, and returns false.
-/

namespace Bzip2.Bridge.Fn.myfeof

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (File)

/-- A byte is not EOF. -/
theorem char_ne_eof (c : UInt8) : Lib.charOrEof (some c) ≠ BitVec.ofInt 32 (-1) := by
  intro h
  have hc := congrArg BitVec.toNat h
  have hlt : c.toBitVec.toNat < 256 := c.toBitVec.isLt
  simp only [Lib.charOrEof, BitVec.toNat_setWidth] at hc
  rw [show (BitVec.ofInt 32 (-1)).toNat = 4294967295 by decide] at hc
  omega

/-- Three blocks suffice on both paths. The result and final memory are independent of
the extra fuel. -/
theorem myfeof_returns (E : Env) (L : Lib) (hc : Callees E L) (m : Mem) (f : Ptr) (F : File)
    (_hroom : StackRoom E m 0) (hf : L.Holds .read f F m) (ho : F.closed = false) :
    ∃ r m', Post L f F m r m' ∧
      ∀ fuel, (lifted E (fuel + 3) f).run m = .ok (Bits.ofBitVec r, m') := by
  obtain ⟨m₁, hget, hh, hs, hot⟩ := hc.1 f F m hf ho
  dsimp only at hget
  have heq (x : BitVec 32) : Bits.eq (Bits.ofBitVec x) (Bits.ofBitVec (BitVec.ofInt 32 (-1))) =
      Bits.ofBool (x == BitVec.ofInt 32 (-1)) := by
    simp [Bits.eq, Bits.icmp]
  obtain ⟨⟨c, F₁⟩, hF⟩ : ∃ p, F.fgetc = p := ⟨_, rfl⟩
  rw [hF] at hget hh
  cases c with
  | none =>
    have hE : F.atEof = (true, F₁) := by simp only [File.atEof, hF]
    refine ⟨1, m₁, ⟨by rw [hE]; rfl, by rw [hE]; exact hh, hs, hot⟩, fun fuel => ?_⟩
    simp only [lifted, Step.run, step, bb, run_bind, hget, Val.asInt, ↓reduceDIte, run_pure,
      heq, Bits.run_branch, Lib.charOrEof, beq_self_eq_true, ↓reduceIte]
    rfl
  | some c =>
    have hE : F.atEof = (false, F₁.ungetc c) := by simp only [File.atEof, hF]
    obtain ⟨u, m₂, hput, hh', hs', hot'⟩ := hc.2 f F c m m₁ hf ho (by rw [hF]) hget
    dsimp only at hput
    rw [hF] at hh'
    refine ⟨0, m₂, ⟨by rw [hE]; rfl, by rw [hE]; exact hh', hs.trans_none hs', hot.trans hot'⟩,
      fun fuel => ?_⟩
    simp only [lifted, Step.run, step, bb, bb3, run_bind, run_pure, hget, Val.asInt,
      ↓reduceDIte, heq, Bits.run_branch, beq_iff_eq, char_ne_eof, ↓reduceIte, hput]
    rfl

/-- **`myfeof` refines `File.atEof`** in every environment that meets the contract for C's stdio:
on a stream open for reading that holds `F`, it returns whether `F` is at its end and leaves the
stream holding the file the oracle leaves. No byte outside the C library's footprint changes, and
every other stream holds what it held. -/
theorem myfeof_refines (E : Env) (L : Lib) (hc : Contract E L) (m : Mem) (f : Ptr) (F : File)
    (hroom : StackRoom E m 0) (hf : L.Holds .read f F m) (ho : F.closed = false) :
    ∃ m', L.Holds .read f F.atEof.2 m' ∧ L.Step Stdio.Region.none m m' ∧ L.Others f m m' ∧
      ∀ fuel, (lifted E (fuel + 3) f).run m =
        .ok (Bits.ofBitVec (if F.atEof.1 then 1 else 0), m') := by
  obtain ⟨r, m', ⟨rfl, hh, hs, hot⟩, hrun⟩ :=
    myfeof_returns E L (.of_contract hc) m f F hroom hf ho
  exact ⟨m', hh, hs, hot, hrun⟩

/-- No undefined behaviour, and termination, on every stream open for reading. -/
theorem myfeof_safe (E : Env) (L : Lib) (hc : Contract E L) (m : Mem) (f : Ptr) (F : File)
    (hroom : StackRoom E m 0) (hf : L.Holds .read f F m) (ho : F.closed = false) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) f).run m = .ok (r, m') := by
  obtain ⟨m', -, -, -, hrun⟩ := myfeof_refines E L hc m f F hroom hf ho
  exact ⟨3, fun fuel => ⟨_, m', hrun fuel⟩⟩

/-- The lifted entry point meets the caller's specification with at least three blocks. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 3 ≤ fuel) : Spec E (entry E fuel) := by
  intro L hc f F m hroom hf ho
  obtain ⟨r, m', hpost, hrun⟩ := myfeof_returns E L hc m f F hroom hf ho
  refine ⟨r, m', ?_, hpost⟩
  rw [← Nat.sub_add_cancel hfuel]
  simp only [entry, Val.asPtr, pure_bind, StateT.run_bind, hrun]
  rfl

end Bzip2.Bridge.Fn.myfeof

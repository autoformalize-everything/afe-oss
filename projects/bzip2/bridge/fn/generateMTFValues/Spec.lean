import fn.generateMTFValues.Proof
import Bzip2.Proofs.Compress.MtfFacts

/-!
# What a caller may assume of `generateMTFValues` (`compress.c:119-231`)

`BZ2_compressBlock` calls `generateMTFValues(s)` after `BZ2_blockSort(s)` (`compress.c:616`,
`compress.c:651`), then `sendMTFValues(s)` (`compress.c:652`). `Spec E call`: called with `s` on
a memory with room for the function's 272 bytes of stack (`StackRoom E m 272`) and objects as `Hyps` describes them (`CallPre`), the
call returns `void` and leaves the memory `generateMTFValues_refines` gives (`CallPost`): `yy`
dead, `arr1`'s `mtfv[0 .. nMTF)` holding the Oracle's symbols `symsOf c`, every later byte of
`arr1` as it was, and in the `EState` `nMTF`, `mtfFreq[0 .. nInUse + 1]`, every other byte as
`makeMaps_e` leaves it. Stated for `sendMTFValues` (`TASK.md`):
* `mtfFreq[x]` is the count of `x` in `mtfv[0 .. nMTF)` for every `x < nInUse + 2`;
* `1 ≤ nMTF ≤ nblock + 1`;
* every symbol is below `nInUse + 2`.

`entry_spec`: `entry` meets it with `fuelBound` blocks of fuel or more, given `makeMaps_e`'s own
`Spec`. `CallPost` holds for every reading of the arguments that meets the preconditions:
`entry_run` gives the same run for each, so they agree on what it leaves.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (generateMtf)

/-- The Oracle's symbols for the call on `c`, as numbers: `s->mtfv[0 .. nMTF)`. -/
def symsOf (c : Ctx) : List Nat :=
  (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).syms.toList.map UInt16.toNat

/-- A call's precondition: its argument is `s` of objects `c` that, with the memory, meet
`Hyps` (`Mem.lean`). -/
def CallPre (E : Env) (args : List Val) (m : Mem) : Prop :=
  ∃ c : Ctx, c.m = m ∧ args = [.ptr (.mem c.sb (c.so : Int))] ∧ Hyps E c

/-- What the call leaves, for objects `c` that meet `Hyps`: `yy` dead after the caller's
objects, `arr1` with the symbols in `mtfv`, the `EState` with `nMTF` and their counts in
`mtfFreq`, and the three facts `sendMTFValues` relies on. -/
def Leaves (c : Ctx) (m' : Mem) : Prop :=
  ∃ Y P B, m' = killStack c.m.size (memA c Y P B) ∧ Y.size = 256 ∧ PR c P (symsOf c) ∧
    SR c B (symsOf c).length (fun x => (symsOf c).count x) ∧ At32 B (c.so + 124) (N c) ∧
    (∀ x < N c + 2,
      (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).freq[x]! = (symsOf c).count x) ∧
    1 ≤ (symsOf c).length ∧ (symsOf c).length ≤ c.n + 1 ∧ ∀ x ∈ symsOf c, x < N c + 2

/-- A call's postcondition: it returns `void` and leaves `Leaves c` for every reading `c` of the
arguments that meets the preconditions. -/
def CallPost (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .void ∧ ∀ c : Ctx, c.m = m → args = [.ptr (.mem c.sb (c.so : Int))] → Hyps E c →
    Leaves c m'

/-- What a caller may assume of `E.call "generateMTFValues"`, from a memory with room for the
function's 272 bytes of stack objects (`Stack.lean`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 272 → CallPre E args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ CallPost E args m r m'

theorem run_asPtr (p : Ptr) (m : Mem) : (Val.asPtr (.ptr p)).run m = .ok (p, m) := rfl

/-- The facts about the Oracle's result that `sendMTFValues` relies on. -/
theorem syms_facts {E : Env} {c : Ctx} (h : Hyps E c) :
    (∀ x < N c + 2,
      (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).freq[x]! = (symsOf c).count x) ∧
    1 ≤ (symsOf c).length ∧ (symsOf c).length ≤ c.n + 1 ∧ ∀ x ∈ symsOf c, x < N c + 2 := by
  obtain ⟨hsy, hcnt, -⟩ := generateMtf_eq (bwtOf c) (makeMaps_e.inUseOf c.u) (inUse_bwtOf h)
  obtain ⟨-, Q, hQ, hQlt⟩ := Bzip2.Proofs.Compress.MtfFacts.generateMtf_facts (bwtOf c)
    (makeMaps_e.inUseOf c.u) (inUse_bwtOf h)
  have hn : (Bzip2.Proofs.Rle.MtfEncode.usedOf (makeMaps_e.inUseOf c.u)).length = N c :=
    (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1.symm
  rw [hn] at hQ hQlt
  refine ⟨fun x hx => hcnt.2 x hx, ?_, ?_, ?_⟩
  · rw [symsOf, hQ]; simp
  · have := mfinal_length_le (llsOf (bwtOf c) (makeMaps_e.inUseOf c.u)) (N c)
    rw [symsOf, hsy]
    rw [llsOf_bwtOf] at this ⊢
    simpa using this
  · intro x hx
    rw [symsOf, hQ] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hQlt x hx; omega
    · rw [List.mem_singleton.1 hx]; omega

/-- `entry` on `s`, with `fuelBound` blocks of fuel or more: `generateMTFValues_refines`. -/
theorem entry_run (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e")) {c : Ctx}
    (hs : StackRoom E c.m 272) (h : Hyps E c) :
    ∃ m', Leaves c m' ∧ ∀ fuel, fuelBound ≤ fuel →
      (entry E fuel [.ptr (.mem c.sb (c.so : Int))]).run c.m = .ok (.void, m') := by
  obtain ⟨k, hk, Y, P, B, hY, hP, hB, hnu, hrun⟩ := generateMTFValues_refines E hmm c hs h
  obtain ⟨hfreq, hrest⟩ := syms_facts h
  have hnu' : (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).nInUse = N c :=
    (generateMtf_eq (bwtOf c) (makeMaps_e.inUseOf c.u) (inUse_bwtOf h)).2.2
  have hlen : (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).syms.size = (symsOf c).length := by
    simp [symsOf]
  refine ⟨_, ⟨Y, P, B, rfl, hY, hP, ?_, hnu' ▸ hnu, hfreq, hrest⟩, fun fuel hfuel => ?_⟩
  · refine ⟨hB.1, hB.2.1, hlen ▸ hB.2.2.1, fun x hx => ?_⟩
    show At32 B _ ((symsOf c).count x)
    rw [← hfreq x hx]
    exact hB.2.2.2 x hx
  · have hr := hrun (fuel - k)
    rw [show fuel - k + k = fuel by omega] at hr
    simp only [entry, run_bind, run_asPtr, hr, run_pure]

/-- `entry` meets `Spec` with `fuelBound` blocks of fuel or more, for an `Env` whose
`makeMaps_e` meets its own `Spec`. -/
theorem entry_spec (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs ⟨c, rfl, rfl, h⟩
  obtain ⟨m', hm', hrun⟩ := entry_run E hmm hs h
  refine ⟨.void, m', hrun fuel hfuel, rfl, ?_⟩
  intro c' hm hargs h'
  obtain ⟨m'', hm'', hrun'⟩ := entry_run E hmm (hm ▸ hs) h'
  have e := hrun' fuel hfuel
  rw [← hargs, hm, hrun fuel hfuel] at e
  have : m' = m'' := (Prod.mk.inj (Except.ok.inj e)).2
  rw [this]
  exact hm''

end Bzip2.Bridge.Fn.generateMTFValues

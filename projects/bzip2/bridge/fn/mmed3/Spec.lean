import fn.mmed3.Proof

/-!
# What a caller may assume of `mmed3`

`mmed3` is called only by `mainQSort3`, on the three bytes `block[ptr[lo]+d]`,
`block[ptr[hi]+d]` and `block[ptr[(lo+hi)>>1]+d]` (`blocksort.c:656-659`). Its lifted code
passes them as `[.int 8 i65, .int 8 i72, .int 8 i81]` (`fn/mainQSort3/Lifted.lean:772`), the
bytes it loaded from the block. For fully defined bytes these are `callArgs a b c`
(`callArgs_ofBitVec` restates them from the loaded `BitVec 8`s).

`Spec E call`: called with three fully defined bytes, with no stack room needed
(`StackRoom E m 0`), `call` returns the byte `med3 a b c` of the Oracle and leaves the memory
as it was. `entry_spec`: the lifted `entry` meets it with one block of fuel or more, in any `Env`.
-/

namespace Bzip2.Bridge.Fn.mmed3

open Bzip2.Bridge
open private med3 from Bzip2.Oracle.Compress.MainSort

/-- The arguments of a call on the bytes `a`, `b` and `c`. -/
def callArgs (a b c : Nat) : List Val :=
  [.int 8 (BitVec.ofNat 8 a), .int 8 (BitVec.ofNat 8 b), .int 8 (BitVec.ofNat 8 c)]

/-- Three fully defined bytes, as a caller holds them after loading them, are `callArgs`. -/
theorem callArgs_ofBitVec (x y z : BitVec 8) :
    [Val.int 8 (Bits.ofBitVec x), .int 8 (Bits.ofBitVec y), .int 8 (Bits.ofBitVec z)] =
      callArgs x.toNat y.toNat z.toNat := by
  simp only [callArgs, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The calls `Spec` speaks of: three fully defined bytes. -/
def Pre (args : List Val) (_m : Mem) : Prop :=
  ∃ a b c : Nat, a < 256 ∧ b < 256 ∧ c < 256 ∧ args = callArgs a b c

/-- What such a call does, for every reading of the arguments: it returns the byte
`med3 a b c` and leaves the memory unchanged. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  m' = m ∧ ∀ a b c : Nat, a < 256 → b < 256 → c < 256 → args = callArgs a b c →
    r = .int 8 (BitVec.ofNat 8 (med3 a b c))

/-- What a caller may assume of `E.call "mmed3"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

theorem entry_run (E : Env) {m : Mem} (hs : StackRoom E m 0) (a b c : Nat)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (fuel : Nat) :
    (entry E (fuel + 1) (callArgs a b c)).run m =
      .ok (.int 8 (BitVec.ofNat 8 (med3 a b c)), m) := by
  simp only [entry, callArgs, Val.asInt, dite_true, pure_bind, run_bind,
    mmed3_refines E hs a b c ha hb hc, run_pure]

/-- The lifted `entry` meets `Spec` with one block of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  rintro args m hs ⟨a, b, c, ha, hb, hc, rfl⟩
  refine ⟨_, _, entry_run E hs a b c ha hb hc n, rfl, ?_⟩
  intro a' b' c' ha' hb' hc' hargs
  have e := entry_run E hs a' b' c' ha' hb' hc' n
  rw [← hargs, entry_run E hs a b c ha hb hc n] at e
  exact (Prod.mk.inj (Except.ok.inj e)).1

end Bzip2.Bridge.Fn.mmed3

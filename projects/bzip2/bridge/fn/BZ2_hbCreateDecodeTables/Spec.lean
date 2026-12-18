import fn.BZ2_hbCreateDecodeTables.Proof

/-!
# What a caller may assume of `BZ2_hbCreateDecodeTables`

`Spec E call`: called with `limit`, `base`, `perm`, `length`, `minLen`, `maxLen`, `alphaSize` as
`callArgs` gives them, on a memory that meets `Pre` (`Proof.lean`) for the lengths `L`
(`alphaSize = L.size`) and has room for the function's stack objects (`StackRoom E m 0`: it has
none), the call returns `void` and leaves `tablesMem`: the Oracle's tables
(`Oracle.Decompress.Huffman.createDecodeTables L minLen maxLen`) in the three arrays, every other
byte as it was. `entry_spec`: `entry` meets it with 24000 blocks of fuel or more.

`CallPost` holds for every reading of the arguments that meets `Pre`: the arguments and the
memory determine the lengths and the arrays (`tablesMem_of_callArgs`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Bridge
open Bzip2.Oracle.Decompress.Huffman

/-- The arguments of a call: `limit`, `base`, `perm`, `length` at byte `oL` of object `bL`, `oB`
of `bB`, `oP` of `bP`, `oN` of `bN`; `minLen = mn`, `maxLen = mx`, `alphaSize = n`. -/
def callArgs (bL oL bB oB bP oP bN oN mn mx n : Nat) : List Val :=
  [.ptr (.mem bL oL), .ptr (.mem bB oB), .ptr (.mem bP oP), .ptr (.mem bN oN),
    .int 32 (BitVec.ofNat 32 mn), .int 32 (BitVec.ofNat 32 mx), .int 32 (BitVec.ofNat 32 n)]

/-- A call's precondition: its arguments are `callArgs` of lengths `L` (`alphaSize = L.size`)
and arrays that, with the memory, meet `Pre`. -/
def CallPre (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Array UInt8) (mn mx bL oL bB oB bP oP bN oN : Nat),
    args = callArgs bL oL bB oB bP oP bN oN mn mx L.size ∧ Pre m L mn mx bL oL bB oB bP oP bN oN

/-- A call's postcondition: it returns `void` and leaves the Oracle's tables in the arrays of its
arguments, every other byte unchanged. -/
def CallPost (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .void ∧ ∀ (L : Array UInt8) (mn mx bL oL bB oB bP oP bN oN : Nat),
    args = callArgs bL oL bB oB bP oP bN oN mn mx L.size →
    Pre m L mn mx bL oL bB oB bP oP bN oN →
    m' = tablesMem m bL oL bB oB bP oP (createDecodeTables L mn mx) (nPerm L mn mx)

/-- What a caller may assume of `E.call "BZ2_hbCreateDecodeTables"`: from a memory with room for
its stack objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → CallPre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ CallPost args m r m'

theorem ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The arguments and the memory determine what the call leaves: two readings of the same
arguments that meet `Pre` on the same memory are about the same lengths and arrays. -/
theorem tablesMem_of_callArgs {m : Mem} {L L' : Array UInt8}
    {mn mx bL oL bB oB bP oP bN oN mn' mx' bL' oL' bB' oB' bP' oP' bN' oN' : Nat}
    (h : Pre m L mn mx bL oL bB oB bP oP bN oN)
    (h' : Pre m L' mn' mx' bL' oL' bB' oB' bP' oP' bN' oN')
    (he : callArgs bL oL bB oB bP oP bN oN mn mx L.size =
      callArgs bL' oL' bB' oB' bP' oP' bN' oN' mn' mx' L'.size) :
    tablesMem m bL oL bB oB bP oP (createDecodeTables L mn mx) (nPerm L mn mx) =
      tablesMem m bL' oL' bB' oB' bP' oP' (createDecodeTables L' mn' mx') (nPerm L' mn' mx') := by
  simp only [callArgs, List.cons.injEq, Val.ptr.injEq, Ptr.mem.injEq, Val.int.injEq, heq_eq_eq,
    true_and, and_true, Nat.cast_inj, Bits.ofBitVec_inj] at he
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, e1, e2, e3⟩ := he
  have := h.minLen
  have := h'.minLen
  have := h.maxLen
  have := h'.maxLen
  have := h.alphaSize
  have := h'.alphaSize
  obtain rfl := ofNat32_inj (by omega) (by omega) e1
  obtain rfl := ofNat32_inj (by omega) (by omega) e2
  have hsz := ofNat32_inj (by omega) (by omega) e3
  obtain rfl : L = L' := by
    obtain ⟨o, ho, -, hv⟩ := h.regions.length
    obtain ⟨o', ho', -, hv'⟩ := h'.regions.length
    rw [ho, Option.some.injEq] at ho'
    subst ho'
    apply Array.ext hsz
    intro j hj hj'
    have hb := hv' j hj'
    rw [hv j hj, Option.some.injEq, Byte.val.injEq] at hb
    rw [← getElem!_pos L j hj, ← getElem!_pos L' j hj']
    exact UInt8.toBitVec_inj.mp hb
  rfl

theorem run_asPtr (p : Ptr) (m : Mem) : (Val.asPtr (.ptr p)).run m = .ok (p, m) := rfl

theorem run_asInt32 (v : BitVec 32) (m : Mem) : (Val.asInt 32 (.int 32 v)).run m = .ok (v, m) :=
  rfl

/-- `entry` meets `Spec` with 24000 blocks of fuel or more (`hbCreateDecodeTables_refines`). -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 24000 ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hroom ⟨L, mn, mx, bL, oL, bB, oB, bP, oP, bN, oN, rfl, h⟩
  obtain ⟨k, hk, hrun⟩ := hbCreateDecodeTables_refines E h hroom
  have hrun' := hrun (fuel - k)
  rw [show fuel - k + k = fuel by omega] at hrun'
  refine ⟨.void, tablesMem m bL oL bB oB bP oP (createDecodeTables L mn mx) (nPerm L mn mx), ?_,
    rfl, fun L' mn' mx' bL' oL' bB' oB' bP' oP' bN' oN' he h' =>
      tablesMem_of_callArgs h h' he⟩
  simp only [entry, callArgs, run_bind, run_asPtr, run_asInt32, hrun', run_pure]

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

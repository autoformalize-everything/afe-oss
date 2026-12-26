import fn.fallbackQSort3.Spec
import fn.fallbackSort.Lifted
import fn.BZ2_blockSort.Lifted

/-!
# What `fallbackQSort3.Spec` does not say, and `BZ2_blockSort` needs

`BZ2_blockSort` asserts that some `ptr[i]` is 0 (`blocksort.c:1083-1088`, `AssertH` 1003). Below
10000 bytes, and after a spent budget, `ptr` is what `fallbackSort` leaves, whose last writer is
`fallbackQSort3` (`blocksort.c:297`). `fallbackQSort3.Spec` says that the words of the bucket stay
below `N`, not that they are the words that were there. `zero_not_kept`: from every callee that
meets the `Spec` one gets a callee that meets it too and that, on a bucket that holds 0 and 1,
leaves 1 and 1. So no proof that takes only `fallbackQSort3.Spec` about that callee can show that
the call keeps the 0.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge
open fallbackSimpleSort (fm Win Out Hyps)
open fallbackQSort3 (stk)

/-- `fmap` with the words `a` and `b`. -/
def gapObj (a b : BitVec 32) : Obj :=
  { bytes := (encode 32 a ++ encode 32 b).toArray, kind := .heap }

/-- `fmap` holds 0 and 1, `eclass` holds 0 and 0: a bucket of two equal keys, `N = 2`. -/
def gapMem : Mem := #[gapObj 0 1, gapObj 0 0]

/-- The arguments `fallbackQSort3 (fmap, eclass, 0, 1)`. -/
def gapArgs : List Val :=
  [.ptr (.mem 0 0), .ptr (.mem 1 0), .int 32 (BitVec.ofInt 32 0), .int 32 (BitVec.ofInt 32 1)]

/-- The memory the bad callee leaves: `fmap` holds 1 and 1. -/
def gapAfter (E : Env) : Mem :=
  killStack 2 (fm (stk E gapMem (fun _ => none) (fun _ => none)) 0 (gapObj 0 1) (gapObj 1 1).bytes)

open Classical in
/-- `call`, but for the one call of `gapArgs` from `gapMem`. -/
noncomputable def gapCall (E : Env) (call : List Val → M Val) : List Val → M Val := fun args m =>
  if args = gapArgs ∧ m = gapMem then .ok (.void, gapAfter E) else call args m

theorem gap_hyps : Hyps gapMem 0 1 (gapObj 0 1) (gapObj 0 0) 1 2 := by
  refine ⟨rfl, rfl, rfl, by decide, rfl, rfl, by decide, by decide, fun x hx => ?_, by decide⟩
  interval_cases x <;> exact ⟨0, by decide⟩

theorem gap_win (a b : BitVec 32) (ha : a.toNat < 2) (hb : b.toNat < 2) :
    Win (gapObj a b).bytes 0 1 2 := by
  intro j h0 h1
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact ⟨a, by simp [gapObj, encode, readBytes, List.range_succ], ha⟩
  · exact ⟨b, by simp [gapObj, encode, readBytes, List.range_succ], hb⟩

/-- **`fallbackQSort3.Spec` allows a call to lose the 0 of `fmap`.** -/
theorem zero_not_kept (E : Env) (call : List Val → M Val) (h : fallbackQSort3.Spec E call) :
    fallbackQSort3.Spec E (gapCall E call) ∧
      ∃ m', (gapCall E call gapArgs).run gapMem = .ok (.void, m') ∧
        ∀ i < 2, ∃ o, m'[0]? = some o ∧
          decode 32 (readBytes o.bytes (4 * i) 4) = some (1 : BitVec 32) := by
  refine ⟨?_, gapAfter E, ?_, ?_⟩
  · intro m bf be of oe loSt hiSt N hs hy he h0 hlo h30 hw
    by_cases hc : ([.ptr (.mem bf 0), .ptr (.mem be 0), .int 32 (BitVec.ofInt 32 loSt),
        .int 32 (BitVec.ofInt 32 hiSt)] : List Val) = gapArgs ∧ m = gapMem
    · obtain ⟨ha, rfl⟩ := hc
      simp only [gapArgs, List.cons.injEq, Val.ptr.injEq, Ptr.mem.injEq, and_true] at ha
      obtain ⟨rfl, rfl, h3, h4⟩ := ha
      have e3 : BitVec.ofInt 32 loSt = BitVec.ofInt 32 0 := by
        simpa [Bits.ofBitVec] using h3
      have e4 : BitVec.ofInt 32 hiSt = BitVec.ofInt 32 1 := by
        simpa [Bits.ofBitVec] using h4
      have g3 := congrArg BitVec.toInt e3
      have g4 := congrArg BitVec.toInt e4
      rw [fallbackSimpleSort.toInt_ofInt32 _ (by omega) (by omega),
        fallbackSimpleSort.toInt_ofInt32 _ (by omega) (by omega)] at g3 g4
      subst g3 g4
      obtain rfl : gapObj 0 1 = of := Option.some.inj hy.f_obj
      obtain rfl : gapObj 0 0 = oe := Option.some.inj hy.e_obj
      have hN : N = 2 := by
        have h1 : 4 * N ≤ 8 := hy.e_size
        obtain ⟨v, hv, hlt⟩ := hw 1 (by omega) (by omega)
        have : v = 1 := by
          have hd := congrArg (decode 32) hv
          rw [show decode 32 (readBytes (gapObj 0 1).bytes (4 * (1 : Int).toNat) 4) =
            some (1 : BitVec 32) by decide,
            fallbackSimpleSort.decode_encode32] at hd
          exact (Option.some.inj hd).symm
        subst this
        have : (1 : BitVec 32).toNat = 1 := rfl
        omega
      subst hN
      refine ⟨fun _ => none, fun _ => none, (gapObj 1 1).bytes, by decide,
        gap_win 1 1 (by decide) (by decide), ⟨by decide, fun i hi => ?_⟩, ?_⟩
      · have : 8 ≤ i := by omega
        rw [getElem!_neg _ _ (by show ¬ i < 8; omega), getElem!_neg _ _ (by show ¬ i < 8; omega)]
      · show gapCall E call gapArgs gapMem = _
        unfold gapCall
        rw [ite_eq_left ⟨rfl, rfl⟩]
        rfl
    · obtain ⟨L, H, bs', r1, r2, r3, r4⟩ := h m bf be of oe loSt hiSt N hs hy he h0 hlo h30 hw
      refine ⟨L, H, bs', r1, r2, r3, ?_⟩
      show gapCall E call _ m = _
      unfold gapCall
      rw [ite_eq_right hc]
      exact r4
  · show gapCall E call gapArgs gapMem = _
    unfold gapCall
    rw [ite_eq_left ⟨rfl, rfl⟩]
  · intro i hi
    refine ⟨gapObj 1 1, ?_, ?_⟩
    · rfl
    · interval_cases i <;> decide

/-- The call `zero_not_kept` is about meets the preconditions of `fallbackQSort3.Spec`. -/
theorem gap_pre : Hyps gapMem 0 1 (gapObj 0 1) (gapObj 0 0) 1 2 ∧
    Win (gapObj 0 1).bytes 0 1 2 :=
  ⟨gap_hyps, gap_win 0 1 (by decide) (by decide)⟩

/-! ## A run of the whole function that fails the assertion

The block is two equal bytes. `fallbackSort` is the lifted one. Its callee does on every call what
`gapCall` does on the one of `gapArgs`: `fmap` gets 1 and 1, and the rest is what the `Spec` says.
The search then finds no 0, and `BZ2_blockSort` calls `BZ2_bz__AssertH__fail (1003)`. This is one
run, not a theorem. -/

/-- `fmap[0 .. 1]` becomes 1 and 1. -/
def badQSort3 (E : Env) (_ : List Val) : M Val := fun m =>
  .ok (.void, killStack m.size
    (fm (stk E m (fun _ => none) (fun _ => none)) 0 m[0]! (gapObj 1 1).bytes))

def gapEnv0 : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

def gapEnv1 : Env where
  glob _ := .null
  call f args := if f = "fallbackQSort3" then badQSort3 gapEnv0 args else ub "no call"
  arb _ := 0

def gapEnv : Env where
  glob _ := .null
  call f args :=
    if f = "fallbackSort" then fallbackSort.entry gapEnv1 100000 args
    else if f = "BZ2_bz__AssertH__fail" then throw (.exit 3)
    else ub "no call"
  arb _ := 0

/-- The fields of the `EState` that the run reads: `arr1`, `arr2`, `ftab`, `ptr`, `block`,
`workFactor`, `nblock` and `verbosity`, by offset. -/
def gapFields : List (Nat × List Byte) :=
  [(24, encodePtr (.mem 0 0)), (32, encodePtr (.mem 1 0)), (40, encodePtr (.mem 2 0)),
    (56, encodePtr (.mem 0 0)), (64, encodePtr (.mem 1 0)), (88, encode 32 (30 : BitVec 32)),
    (108, encode 32 (2 : BitVec 32)), (656, encode 32 (0 : BitVec 32))]

/-- `arr1`, `arr2` with the block, `ftab`, and the `EState`. -/
def gapState : Mem :=
  #[{ bytes := Array.replicate 8 .undef, kind := .heap },
    { bytes := #[.val 5, .val 5] ++ Array.replicate 6 .undef, kind := .heap },
    { bytes := Array.replicate 12 .undef, kind := .heap },
    { bytes := gapFields.foldl (fun b f => writeBytes b f.1 f.2) (Array.replicate 1704 .undef),
      kind := .heap }]

#guard match (entry gapEnv 1000 [.ptr (.mem 3 0)]).run gapState with
  | .error e => e == .exit 3
  | .ok _ => false

end Bzip2.Bridge.Fn.BZ2_blockSort

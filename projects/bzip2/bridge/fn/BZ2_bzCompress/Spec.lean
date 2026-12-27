import fn.BZ2_bzCompress.Proof

/-! What a caller can use at each call of BZ2_bzCompress. For initialized
streams, Hyps includes Ready.setting.fits (the placement of yy). Leaves
gives Ready again with the totals advanced, including that same placement
condition, and the pointer fields read by BZ2_bzCompressEnd. The caller
supplies the windows and the signed block number bound for the next call. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status Alloc)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep Inv Grown modeCode)
open handle_compress (Buffers Windows Setting Moved Own)

def callArgs (ptr : Ptr) (v : Bits 32) : List Val := [.ptr ptr, .int 32 v]

def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ m ptr v, StackRoom E m 5312 → BZ2_bzCompressEnd.BadParameter m ptr →
    (call (callArgs ptr v)).run m = .ok (.int 32 (code .paramError), m)) ∧
  (∀ (L : Layout) B s (v : BitVec 32) input A alloc m,
    StackRoom E m 5312 → Hyps E L B s v input A m →
    ∃ r, r = Bzip2.Oracle.Stream.Compress.step s (action v) input A alloc ∧
      ∃ m', (call (callArgs L.stream.ptr v)).run m = .ok (.int 32 (code r.1.status), m') ∧
        Leaves E L B s v input A alloc m r m')

theorem entry_spec (E : Env)
    (hc : handle_compress.Spec E (E.call "handle_compress"))
    (he : isempty_RL.Spec E (E.call "isempty_RL"))
    (fuel : Nat) (hf : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  constructor
  · intro m ptr v hs h
    have e := BZ2_bzCompress_param_error E h hs v (fuel - 4)
    rw [Nat.sub_add_cancel (by unfold fuelBound at hf; omega)] at e
    simp only [entry, callArgs, Val.run_asPtr, Val.run_asInt, run_bind, e, run_pure]
    rfl
  · intro L B s v input A alloc m hs h
    obtain ⟨r, e, m', leaves, run⟩ := BZ2_bzCompress_refines E hc he L B s v input A alloc m hs h
    refine ⟨r, e, m', ?_, leaves⟩
    have eq := run (fuel - fuelBound)
    rw [Nat.sub_add_cancel hf] at eq
    simp only [entry, callArgs, Val.run_asPtr, Val.run_asInt, run_bind, eq, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzCompress

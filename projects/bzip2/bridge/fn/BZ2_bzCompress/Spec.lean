import fn.BZ2_bzCompress.Proof

/-! What a caller can use at each call of BZ2_bzCompress. For initialized
streams, Hyps includes Ready.setting.fits (the placement of yy). Leaves
gives Ready again with the totals advanced, including that same placement
condition, and the pointer fields read by BZ2_bzCompressEnd. The caller
supplies the windows and the signed block number bound for the next call. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open BZ2_compressBlock (Layout)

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

private theorem replace_bytes {m : Mem} {b : Nat} {o : Obj}
    (ho : m[b]? = some o) (a : Array Byte) (sz : a.size = o.bytes.size) :
    BZ2_compressBlock.Reshaped m (m.set! b { o with bytes := a }) := by
  refine ⟨by simp, fun i o' e => ?_⟩
  by_cases eq : i = b
  · subst i
    obtain rfl := Option.some.inj (ho.symm.trans e)
    exact ⟨a, copy_input_until_stop.get?_set!_eq ho, sz⟩
  exact ⟨o'.bytes, (copy_input_until_stop.get?_set!_ne eq).trans e, rfl⟩

private theorem replace_setting {E : Env} {L : Layout} {m : Mem} {o : Obj}
    (ap : BZ2_compressBlock.Apart L) (h : handle_compress.Setting E L m)
    (ho : m[L.stream.block]? = some o) (a : Array Byte) (sz : a.size = o.bytes.size) :
    handle_compress.Setting E L (m.set! L.stream.block { o with bytes := a }) := by
  apply h.later (replace_bytes ho a sz).grown
  · have ne : L.ftab.block ≠ L.stream.block :=
      fun eq => handle_compress.stream_not_own ap (.inr (.inr (.inr eq.symm)))
    exact fun o' e => h.clean o' ((copy_input_until_stop.get?_set!_ne ne).symm.trans e)
  · exact fun _ _ _ _ ne _ => copy_input_until_stop.get?_set!_ne ne.symm

/-- A caller may replace both pointers and counts between calls. Only
Windows for those buffers and the next number bound remain to be checked. -/
theorem Ready.windows {E : Env} {L : Layout} {s : Bzip2.Oracle.Stream.Compress.State}
    {m : Mem} {o : Obj} (h : Ready E L s m) (ho : m[L.stream.block]? = some o)
    (ni : Ptr) (ai : BitVec 32) (no : Ptr) (ao : BitVec 32) :
    Ready E L s (m.set! L.stream.block (BZ2_compressBlock.windows L o ni ai no ao)) := by
  obtain ⟨os, ob, r⟩ := h.rep
  refine ⟨⟨os, ob, r.windows ho ni ai no ao⟩, h.inv, h.room, ?_⟩
  unfold BZ2_compressBlock.windows
  apply replace_setting r.apart h.setting ho
  rw [bsW.writeBytes_size, bsW.writeBytes_size]

/-- Refusal before handle_compress leaves every byte unchanged. -/
theorem Post.unchanged {E L B input A a s m r m'} (h : Post E L B input A a s m r m')
    (no : ¬ accepts s a input) : m' = m := by
  cases h.effect with
  | refused => rfl
  | work ok => exact absurd ok no
  | start running request =>
    rcases request with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [accepts, running] at no

end Bzip2.Bridge.Fn.BZ2_bzCompress

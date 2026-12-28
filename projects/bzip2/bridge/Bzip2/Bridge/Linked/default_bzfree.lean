import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Callback
import fn.default_bzfree.Proof
import fn.default_bzfree.Spec

/-! # The specification of linked `default_bzfree` -/

namespace Bzip2.Bridge.Linked.default_bzfree

open Fn.default_bzfree

/-- External allocation calls are supplied by the base environment. -/
theorem linked_spec (base : Env) (n : Nat) (hn : max 3 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "default_bzfree") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have hentry : 3 ≤ fuel := (Nat.le_max_left 3 1).trans hfuel
  have hpos : 0 < fuel := (Nat.le_max_right 3 1).trans hfuel
  have hcall := call_link_eq base (Nat.succ_pos fuel) hpos "free" (fun _ _ _ => rfl)
  simpa only [Spec, StackRoom, link_stack, Free, hcall] using
    entry_spec (Library.link base fuel) fuel hentry

open Library (link)

/-- All paths return or stop within three blocks. The only call is external, so at
positive environment depth even an arbitrary effect of `free` is independent of depth. -/
private theorem run_default (base : Env) (n extra : Nat) (ctx p : Ptr) :
    lifted (link base (n + 1)) (extra + 3) ctx p =
      lifted base 3 ctx p := by
  have cmp : ptrNe (link base (n + 1)) p .null = ptrNe base p .null := by
    simp only [ptrNe, cmpOperand, ptrSame, Ptr.sameAddr, Ptr.addr?, Env.addr,
      link_quirks, link_addrBase]
  have free := callExt_link_succ base n "free" (fun _ _ _ => rfl) [.ptr p]
  funext m
  change (lifted _ _ _ _).run m = (lifted _ _ _ _).run m
  simp only [lifted, run_step_succ, step, bb, run_bind, cmp]
  cases (ptrNe base p .null).run m with
  | error => rfl
  | ok pair =>
    obtain ⟨i, m'⟩ := pair
    simp only
    cases i.branch.run m' with
    | error => rfl
    | ok pair =>
      obtain ⟨b, m''⟩ := pair
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, run_pure, bb2, bb3, run_bind, free]
      cases (callExt base "free" [.ptr p]).run m'' with
      | error => rfl
      | ok pair => cases pair; rfl

private theorem call_default (base : Env) (n : Nat) (hn : 4 ≤ n) (ctx p : Ptr) :
    (link base n).call "default_bzfree" [.ptr ctx, .ptr p] =
      entry base 3 [.ptr ctx, .ptr p] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  change entry (link base (k + 3)) (k + 3) [.ptr ctx, .ptr p] = _
  simp only [entry, Val.asPtr, pure_bind, run_default base (k + 2) k]

/-- Transport the exact callback effect, including argument checks. A teardown may
use an arena, so we cannot require the stronger premises of a heap-specific contract. -/
theorem callback_eq (base : Env) {n : Nat} (hn : 4 ≤ n) {name : String}
    (h : Callback.Free name) (ctx p : Ptr) :
    callExt (link base (n + 1)) name [.ptr ctx, .ptr p] =
      callExt (link base n) name [.ptr ctx, .ptr p] := by
  unfold callExt
  rcases h with rfl | ext
  · rw [call_default base _ (by omega), call_default base n hn]
  · rw [call_link_eq base (Nat.succ_pos n) (by omega : 0 < n) name ext]

end Bzip2.Bridge.Linked.default_bzfree

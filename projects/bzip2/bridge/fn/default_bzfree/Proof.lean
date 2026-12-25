import fn.default_bzfree.Lifted
import Bzip2.Bridge.Link
import Bzip2.Bridge.Proofs.Ops

/-!
# Safety and termination of `default_bzfree` (`bzlib.c:108-112`)

The null path skips the external call and returns in two blocks. The heap path
returns in three blocks. The external call contract describes the change to
the heap object's lifetime and is proved for the bridge's libc model.
-/

namespace Bzip2.Bridge.Fn.default_bzfree

open Bzip2.Bridge

/-- The modeled libc call on a live heap base ends that object's lifetime. -/
theorem libc_free_live (other : String → List Val → M Val) (m : Mem) (b : Nat) (obj : Obj)
    (hobj : m[b]? = some obj) (hkind : obj.kind = .heap) (hlive : obj.live = true) :
    (Libc.ext other "free" [.ptr (.mem b 0)]).run m =
      .ok (.void, m.set! b { obj with live := false }) := by
  simp only [Libc.ext, Val.asPtr, pure_bind, Libc.free, run_bind, run_get, hobj, hkind, hlive,
    and_self, ↓reduceIte, run_pure]
  rfl

/-- A null address takes the two-block path, with no assumption on the external call. -/
theorem default_bzfree_null (E : Env) (m : Mem) (opaquePtr : Ptr) (_hs : StackRoom E m 0)
    (fuel : Nat) :
    (lifted E (fuel + 2) opaquePtr .null).run m = .ok ((), m) := by
  simp only [lifted, run_step_succ, step, bb, run_bind, run_ptrNe (usable_null m) (usable_null m),
    Bits.run_branch, bb3]
  rfl

/-- A live heap base takes the three-block path and leaves exactly the memory returned
by the external `free` contract. -/
theorem default_bzfree_heap (E : Env) (m : Mem) (opaquePtr : Ptr) (b : Nat) (obj : Obj)
    (_hs : StackRoom E m 0) (hobj : m[b]? = some obj) (_hkind : obj.kind = .heap)
    (hlive : obj.live = true)
    (hfree : (E.call "free" [.ptr (.mem b 0)]).run m =
      .ok (.void, m.set! b { obj with live := false })) (fuel : Nat) :
    (lifted E (fuel + 3) opaquePtr (.mem b 0)).run m =
      .ok ((), m.set! b { obj with live := false }) := by
  have hp : Usable m (.mem b 0) := usable_mem hobj hlive
  have harg : ∀ a ∈ ([.ptr (.mem b 0)] : List Val), ArgOk m a := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact hp
  have hcmp : (Ptr.mem b 0 != Ptr.null) = true := rfl
  simp only [lifted, run_step_succ, step, bb, run_bind, run_ptrNe hp (usable_null m), hcmp,
    Bits.run_branch, ↓reduceIte, run_pure, bb2, run_callExt harg, hfree, bb3]

/-- The lifted function is safe and terminates for null or a valid heap base whose
external release meets the libc contract. The opaque argument is ignored. -/
theorem default_bzfree_safe (E : Env) (m : Mem) (opaquePtr addr : Ptr) (hs : StackRoom E m 0)
    (hpre : addr = .null ∨ ∃ b obj, addr = .mem b 0 ∧ m[b]? = some obj ∧
      obj.kind = .heap ∧ obj.live = true ∧
      (E.call "free" [.ptr addr]).run m = .ok (.void, m.set! b { obj with live := false })) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) opaquePtr addr).run m = .ok (r, m') := by
  rcases hpre with rfl | ⟨b, obj, rfl, hobj, hkind, hlive, hfree⟩
  · exact ⟨2, fun fuel => ⟨(), m, default_bzfree_null E m opaquePtr hs fuel⟩⟩
  · exact ⟨3, fun fuel =>
      ⟨(), _, default_bzfree_heap E m opaquePtr b obj hs hobj hkind hlive hfree fuel⟩⟩

end Bzip2.Bridge.Fn.default_bzfree

import fn.default_bzfree.Proof

/-!
# What a caller of `default_bzfree` may assume (`bzlib.c:108-112`)

```c
static
void default_bzfree ( void* opaque, void* addr )
{
   if (addr != NULL) free ( addr );
}
```

`opaque` is never used, so nothing is assumed of it. A null `addr` returns at once, with no call.
Any other `addr` goes to `free`: the call returns when `free` does, with the memory `free` leaves.

`BZ2_bzCompressInit` and `BZ2_bzDecompressInit` install `default_bzfree` when the caller gave no
`bzfree` (`bzlib.c:166`, `bzlib.c:506`), and `BZFREE(ppp)`, which is
`(strm->bzfree)(strm->opaque,(ppp))` (`bzlib_private.h:103`), calls it: `callInd`, which checks
the arguments (`callExt`) before `E.call "default_bzfree"` runs.
-/

namespace Bzip2.Bridge.Fn.default_bzfree

open Bzip2.Bridge

/-- `free(p)` returns and leaves the memory `m'`, from `m`. -/
def Free (E : Env) (p : Ptr) (m m' : Mem) : Prop :=
  (E.call "free" [.ptr p]).run m = .ok (.void, m')

/-- What a caller may assume of `E.call "default_bzfree"`, for any `opaque` (`op`), from a memory
with room for the function's stack objects (`StackRoom E m 0`: it has none):

* with a null address it returns and changes nothing;
* with a non-null address that may be used (`Usable`: comparing it with `NULL` is a use, C11
  6.2.4p2) and that `free` accepts in `m`, it returns with the memory that `free` leaves. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ (op : Ptr) (m : Mem), StackRoom E m 0 →
    (call [.ptr op, .ptr .null]).run m = .ok (.void, m)) ∧
  (∀ (op p : Ptr) (m m' : Mem), StackRoom E m 0 → p ≠ .null → Usable m p → Free E p m m' →
    (call [.ptr op, .ptr p]).run m = .ok (.void, m'))

/-- **A non-null address goes to `free`**: three blocks, and `free`'s memory. -/
theorem default_bzfree_frees (E : Env) (m m' : Mem) (op p : Ptr) (_hs : StackRoom E m 0)
    (hn : p ≠ .null) (hp : Usable m p) (hfree : Free E p m m') (fuel : Nat) :
    (lifted E (fuel + 3) op p).run m = .ok ((), m') := by
  have harg : ∀ a ∈ ([.ptr p] : List Val), ArgOk m a := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact hp
  have hcmp : (p != Ptr.null) = true := bne_iff_ne.mpr hn
  unfold Free at hfree
  simp only [lifted, run_step_succ, step, bb, run_bind, run_ptrNe hp (usable_null m), hcmp,
    Bits.run_branch, ↓reduceIte, run_pure, bb2, run_callExt harg, hfree, bb3]

/-- **`entry` meets `Spec`**, with at least 3 blocks of fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 3 ≤ fuel) : Spec E (entry E fuel) := by
  refine ⟨fun op m hs => ?_, fun op p m m' hs hn hp hfree => ?_⟩
  · have e := default_bzfree_null E m op hs (fuel - 2)
    rw [show fuel - 2 + 2 = fuel by omega] at e
    simp only [entry, Val.asPtr, pure_bind, run_bind, e, run_pure]
  · have e := default_bzfree_frees E m m' op p hs hn hp hfree (fuel - 3)
    rw [show fuel - 3 + 3 = fuel by omega] at e
    simp only [entry, Val.asPtr, pure_bind, run_bind, e, run_pure]

end Bzip2.Bridge.Fn.default_bzfree

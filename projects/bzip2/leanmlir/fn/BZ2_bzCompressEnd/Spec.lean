import BZ2_bzCompressEnd.Refines

/-!
# Using the close proof at a call site

The buffer-to-buffer and stdio callers (`bzlib.c:1288-1296`, `bzlib.c:1084`) call with one
pointer and receive an i32. At these types `callee_eq` lets callers apply
`bzCompressEnd_refines`, or `param_error` for a rejected input.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

open LeanMLIR Bzip2LeanMLIR.CFG

theorem callee_eq (X : Env) (p : Pointer) :
    fn.callee (env X) [.ptr] [SLLVM.Ty.bitvec 32] (.cons (ptr p) .nil) =
      sem X (args p) := by
  rw [Fn.callee, dite_eq_left ⟨rfl, rfl⟩]
  rfl

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

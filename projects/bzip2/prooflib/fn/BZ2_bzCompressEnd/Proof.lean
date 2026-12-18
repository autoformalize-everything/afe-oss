import fn.BZ2_bzCompressEnd.Spec
import fn.BZ2_bzCompressEnd.Machine

/-! Oracle refinement for the AArch64 implementation of `BZ2_bzCompressEnd`
(`bzlib.c:468-484`), including the three parameter-error returns. -/

namespace Bzip2ProofLib.Fn.BZ2_bzCompressEnd

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2.Oracle.Stream
open Bzip2ProofLib.Atoms.Bzlib

/-- The compiled `BZ2_bzCompressEnd` returns to its caller. The `bzfree` contracts also
require normal returns. On the initialized-stream path it returns `BZ_OK`, clears
`strm->state`, and yields the allocator resource given by `Compress.close`.
The three parameter-error paths return `BZ_PARAM_ERROR` and preserve the fields they
read (`bzlib.c:471-483`). -/
theorem bzCompressEnd_refines (pl : LinkPlacement)
    (stack : Nat) (f : CloseFields) (s : Compress.State)
    (allocOwn : Alloc → SepProp) (alloc : Alloc) (arr1Own arr2Own ftabOwn stateRest : SepProp) :
    StrictAbiCallOk (fun _ => False) (pl.atomAddr bZ2_bzCompressEndAtom.id)
      (CodeAtomLoaded bZ2_bzCompressEndAtom pl)
      (bzCompressEndSpec (fun _ => False) stack f s allocOwn alloc
        arr1Own arr2Own ftabOwn stateRest).toAbiSpec :=
  bzCompressEnd_machine (fun _ => False) pl stack f (allocOwn alloc) (allocOwn alloc.give)
    (allocOwn alloc.give.give) (allocOwn alloc.give.give.give) (allocOwn alloc.give.give.give.give)
    arr1Own arr2Own ftabOwn stateRest

end Bzip2ProofLib.Fn.BZ2_bzCompressEnd

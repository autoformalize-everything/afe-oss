import fn.BZ2_bzCompressEnd.Spec
import fn.BZ2_bzCompressEnd.Machine

namespace Bzip2ProofLib.Fn.BZ2_bzCompressEnd

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2.Oracle.Stream
open Bzip2ProofLib.Atoms.Bzlib

/-- The compiled `BZ2_bzCompressEnd` returns safely. On the initialized-stream path it
returns `BZ_OK`, clears `strm->state`, and yields the allocator resource given by
`Compress.close`. The three parameter-error paths return `BZ_PARAM_ERROR` and preserve
the fields they read (bzlib.c:471-483). -/
theorem bzCompressEnd_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stack : Nat) (f : CloseFields) (s : Compress.State)
    (allocOwn : Alloc → SepProp) (alloc : Alloc) (arr1Own arr2Own ftabOwn stateRest : SepProp) :
    AbiCallOk onExit (pl.atomAddr bZ2_bzCompressEndAtom.id)
      (CodeAtomLoaded bZ2_bzCompressEndAtom pl)
      (bzCompressEndSpec onExit stack f s allocOwn alloc arr1Own arr2Own ftabOwn stateRest).toAbiSpec :=
  bzCompressEnd_machine onExit pl stack f (allocOwn alloc) (allocOwn alloc.give)
    (allocOwn alloc.give.give) (allocOwn alloc.give.give.give) (allocOwn alloc.give.give.give.give)
    arr1Own arr2Own ftabOwn stateRest

end Bzip2ProofLib.Fn.BZ2_bzCompressEnd

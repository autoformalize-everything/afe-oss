import Bzip2.Oracle.Stream.Compress
import Bzip2ProofLib.StrictABI
import fn.BZ2_bzCompressEnd.MachineSpec

namespace Bzip2ProofLib.Fn.BZ2_bzCompressEnd

open Arm64.Process AtomSep AtomSep.ABI.V2
open Bzip2.Oracle.Stream

/-- The machine contract instantiated with the Oracle's allocator transitions. -/
def bzCompressEndSpec (onExit : ProcessOutcome → Prop) (stack : Nat)
    (f : CloseFields) (s : Compress.State) (allocOwn : Alloc → SepProp) (alloc : Alloc)
    (arr1Own arr2Own ftabOwn stateRest : SepProp) : CallSpec :=
  bzCompressEndMachineSpec onExit stack f (allocOwn alloc) (allocOwn alloc.give)
    (allocOwn alloc.give.give) (allocOwn alloc.give.give.give) (allocOwn (Compress.close s alloc))
    arr1Own arr2Own ftabOwn stateRest StrictFnSpecAt

end Bzip2ProofLib.Fn.BZ2_bzCompressEnd

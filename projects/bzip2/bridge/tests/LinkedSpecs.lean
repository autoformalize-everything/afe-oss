import Lean
import Bzip2.Bridge.Linked.BZ2_bz__AssertH__fail
import Bzip2.Bridge.Linked.BZ2_bzlibVersion
import Bzip2.Bridge.Linked.BZ2_hbAssignCodes
import Bzip2.Bridge.Linked.BZ2_hbCreateDecodeTables
import Bzip2.Bridge.Linked.BZ2_hbMakeCodeLengths
import Bzip2.Bridge.Linked.BZ2_indexIntoF
import Bzip2.Bridge.Linked.add_pair_to_block
import Bzip2.Bridge.Linked.bsW
import Bzip2.Bridge.Linked.mainGtU
import Bzip2.Bridge.Linked.makeMaps_d
import Bzip2.Bridge.Linked.myfeof
import Bzip2.Bridge.Linked.unRLE_obuf_to_output_FAST

/-! # Axiom audit for the linked specifications -/

open Lean Elab Command Bzip2.Bridge.Linked in
#eval show CommandElabM Unit from do
  let theorems := [
    ``BZ2_bz__AssertH__fail.linked_spec,
    ``BZ2_bzlibVersion.linked_spec,
    ``BZ2_hbAssignCodes.linked_spec,
    ``BZ2_hbCreateDecodeTables.linked_spec,
    ``BZ2_hbMakeCodeLengths.linked_spec,
    ``BZ2_indexIntoF.linked_spec,
    ``add_pair_to_block.linked_spec,
    ``bsW.linked_spec,
    ``mainGtU.linked_spec,
    ``makeMaps_d.linked_spec,
    ``myfeof.linked_spec,
    ``unRLE_obuf_to_output_FAST.linked_spec]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in theorems do
    let axioms ← liftCoreM (Lean.collectAxioms thm)
    IO.println s!"{thm} axioms: {axioms.toList}"
    let extra := axioms.filter (fun ax => !allowed.contains ax)
    unless extra.isEmpty do
      logError m!"{thm} depends on unexpected axioms: {extra.toList}"

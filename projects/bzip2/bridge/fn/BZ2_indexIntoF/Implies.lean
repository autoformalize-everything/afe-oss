import fn.BZ2_indexIntoF.Spec
import fn.unRLE_obuf_to_output_SMALL.Walk
import Bzip2.Bridge.Proofs.Ops

/-!
# `Spec` gives the assumption of `unRLE_obuf_to_output_SMALL`

`IndexIntoF` (`fn/unRLE_obuf_to_output_SMALL/Walk.lean`) is what that caller's proof assumes of
`E.call "BZ2_indexIntoF"`: on a table whose 257 words are all defined, with
`cftab[0] <= indx < cftab[256]`, the result is the bucket of `indx`. It follows from `Spec`
(`Spec.lean`): the two bounds that the search does not establish at the ends of the table
are the caller's hypotheses.
-/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF

open Bzip2.Bridge Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

theorem indexIntoF_of_spec (E : Env) (h : Spec E (E.call "BZ2_indexIntoF")) : IndexIntoF E := by
  intro X b off obj indx c hroom hobj hlive halign hfits hwords h0 h256
  have hword : ∀ j ≤ 256, decode 32 (readBytes obj.bytes (off + 4 * j) 4) = some (c j) :=
    fun j hj => by rw [hwords j hj]; exact decode_encode32 _
  have hc : CftabAt X b off obj :=
    ⟨hobj, hlive, by omega, hfits, fun i _ hi => ⟨c i, hword i (by omega)⟩⟩
  obtain ⟨r, hr, hrun, hle, hlt⟩ := h X indx b off obj hroom hc
  refine ⟨r, hr, hrun, ?_, ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0; exact h0
    · exact hle (by omega) _ (hword r (by omega))
  · by_cases hr255 : r = 255
    · subst hr255; exact h256
    · exact hlt (by omega) _ (hword (r + 1) (by omega))

end Bzip2.Bridge.Fn.BZ2_indexIntoF

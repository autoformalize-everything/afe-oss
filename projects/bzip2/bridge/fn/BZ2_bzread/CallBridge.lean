import fn.BZ2_bzRead.Contract

/-!
# Reading the local error slot after `BZ2_bzRead`

`BZ2_bzread` passes its local `bzerr` as the first argument of `BZ2_bzRead`
(`bzlib.c:1485`). This lemma extracts the defined error code and the
slot's liveness from the callee's postcondition. It applies to every code,
including the error returns at `bzlib.c:1486-1490`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg)

/-- The callee's error-slot write is a defined, readable word in a live object. -/
theorem read_error_slot {E : Env} {L : Bzip2.Bridge.Stdio.Lib}
    {m m' : Mem} {a : BZ2_bzRead.Args} {R : Bzip2.Oracle.Stdio.Reply ByteArray}
    {r : Bits 32} {b o : Nat}
    (pre : BZ2_bzRead.Pre E L m a)
    (post : BZ2_bzRead.Post L m a R r m')
    (herr : a.err = some (b, o)) :
    ∃ (c : Bzip2.Oracle.Stdio.Code) (obj : Obj),
      R.code = some c ∧ m'[b]? = some obj ∧ obj.live = true ∧
      o + 4 ≤ obj.bytes.size ∧
      decode 32 (readBytes obj.bytes o 4) = some (BZ2_bzReadOpen.codeBits c) := by
  obtain ⟨c, hc, hcode⟩ := post.code
  obtain ⟨old, hold, hlive, _, hsize⟩ := (pre.toGiven.err b o herr).1
  have hapart : ¬ L.Own m b o := (pre.toGiven.err b o herr).2.2 o (by omega) (by omega) |>.1
  obtain ⟨new, hnew, shape, _⟩ := post.step.keeps b o old hold hapart
  obtain ⟨written, hwritten, hbytes, hread⟩ := At.bytes (hcode b o herr)
  have heq : written = new := by
    rw [hnew] at hwritten
    exact (Option.some.inj hwritten).symm
  subst written
  refine ⟨c, new, hc, hnew, ?_, ?_, ?_⟩
  · exact shape.live.trans hlive
  · simpa [encode] using hbytes
  · have hlen : (encode 32 (BZ2_bzReadOpen.codeBits c)).length = 4 := by simp [encode]
    rw [hlen] at hread
    rw [hread]
    exact BZ2_hbCreateDecodeTables.decode_encode32 _

end Bzip2.Bridge.Fn.BZ2_bzread

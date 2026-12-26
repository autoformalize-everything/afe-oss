import fn.BZ2_bzDecompress.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge

/-- The parser call is the only block that borrows stack space. -/
theorem bb96_within (E : Env) (hc : E.CallsFit
    [("unRLE_obuf_to_output_SMALL", 0), ("unRLE_obuf_to_output_FAST", 0),
      ("BZ2_decompress", 16), ("fprintf", 0)]) (i6 : Ptr) :
    StackWithin E 16 (fun _ => True) (step E (.bb96 i6)) := by
  unfold step bb96
  apply StackWithin.bind
  · apply StackWithin.bind
    · exact StackWithin.call (hc _ 16 (.inl (by decide))) (by decide) _
    · intro _ _
      exact (by stack_neutral : StackNeutral E (fun _ => True) (Val.asInt 32 _)).within 16
  · intro _ _
    apply StackNeutral.within 16
    stack_neutral

/-- Every lifted block stays within the parser's 16-byte stack budget. -/
theorem step_within (E : Env) (hc : E.CallsFit
    [("unRLE_obuf_to_output_SMALL", 0), ("unRLE_obuf_to_output_FAST", 0),
      ("BZ2_decompress", 16), ("fprintf", 0)]) :
    ∀ l, StackWithin E 16 (fun _ => True) (step E l)
  | .bb .. => by
      unfold step bb
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb3 .. => by
      unfold step bb3
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb9 .. => by
      unfold step bb9
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb15 .. => by
      unfold step bb15
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb20 .. => by
      unfold step bb20
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb24 .. => by
      unfold step bb24
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb28 .. => by
      unfold step bb28
      exact (by stack_neutral_calls hc : StackNeutral E (fun _ => True) _).within 16
  | .bb30 .. => by
      unfold step bb30
      exact (by stack_neutral_calls hc : StackNeutral E (fun _ => True) _).within 16
  | .bb32 .. => by
      unfold step bb32
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb35 .. => by
      unfold step bb35
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb42 .. => by
      unfold step bb42
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb46 .. => by
      unfold step bb46
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb54 .. => by
      unfold step bb54
      exact (by stack_neutral_calls hc : StackNeutral E (fun _ => True) _).within 16
  | .bb61 .. => by
      unfold step bb61
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb65 .. => by
      unfold step bb65
      exact (by stack_neutral_calls hc : StackNeutral E (fun _ => True) _).within 16
  | .bb68 .. => by
      unfold step bb68
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb75 .. => by
      unfold step bb75
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb92 .. => by
      unfold step bb92
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb96 i6 => bb96_within E hc i6
  | .bb99 .. => by
      unfold step bb99
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb103 .. => by
      unfold step bb103
      exact (by stack_neutral_calls hc : StackNeutral E (fun _ => True) _).within 16
  | .bb110 .. => by
      unfold step bb110
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb118 .. => by
      unfold step bb118
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb124 .. => by
      unfold step bb124
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  | .bb125 .. => by
      unfold step bb125
      exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16

/-- On every input and with any fuel, the wrapper cannot exhaust 16 bytes of
stack room and restores the live stack objects on return. -/
theorem BZ2_bzDecompress_stack (E : Env) (hc : E.CallsFit
    [("unRLE_obuf_to_output_SMALL", 0), ("unRLE_obuf_to_output_FAST", 0),
      ("BZ2_decompress", 16), ("fprintf", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 16) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 16) (m := m) (hm := hs)
  unfold entry
  split
  · apply StackWithin.bind
    · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
    · intro p _
      apply StackWithin.bind
      · exact StackWithin.stepRun (step E) (fun _ => True)
          (fun l _ => by simpa using step_within E hc l) fuel (.bb p) trivial
      · intro _ _
        exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16

end Bzip2.Bridge.Fn.BZ2_bzDecompress

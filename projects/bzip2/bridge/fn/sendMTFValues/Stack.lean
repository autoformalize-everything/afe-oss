import fn.sendMTFValues.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `sendMTFValues` needs 5312 bytes of stack

`sendMTFValues_stack` is the stack bound of `sendMTFValues` (`bridge/README.md`, "The stack").
The function has four stack objects of its own, which clang allocates in the entry block: `cost`
(`UInt16 cost[BZ_N_GROUPS]`, 12 bytes, `compress.c:256`), `fave` (`Int32 fave[BZ_N_GROUPS]`, 24,
`compress.c:257`), `pos` (`UChar pos[BZ_N_GROUPS]`, 6, `compress.c:463`) and `inUse16`
(`Bool inUse16[16]`, 16, `compress.c:496`); the layout reserves `Mem.reserve` 16 + 32 + 16 + 32 =
96 bytes for them. Its deepest callee is `BZ2_hbMakeCodeLengths` (`compress.c:450-451`), whose
bound is 5216 (its record); `BZ2_hbAssignCodes`, `bsW` and `BZ2_bz__AssertH__fail` have 0 and
`fprintf` (the messages for `verbosity >= 2`, external) 0. So the bound is 96 + 5216 = 5312.

From a memory with room for them (`StackRoom E m 5312`), in an `Env` whose calls fit
(`Env.CallsFit`), on every input, undefined behaviour included, and with any fuel, the run never
stops with `Stop.stack`, and when it returns the live stack objects are those it started with.

The proof: the entry block `bb` is the four `alloca`s (`bb_grows`: it grows the stack by 96), each
of the other 160 blocks stays within 5216 bytes and none jumps back to the entry block
(`step_within`): `bb2096`, the call of `BZ2_hbMakeCodeLengths`, by its bound
(`StackWithin.call`), every other block is neutral (`stack_neutral_calls`); and `frame` gives the
96 bytes back (`StackGrows.of_frame`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

-- the largest blocks (`bb320`, `bb1501`, `bb2410`) need more than the default depth, as in
-- `Lifted.lean`
set_option maxRecDepth 100000

/-- The calls of `sendMTFValues`, with their bounds: the literal list of `sendMTFValues_stack`. -/
abbrev Calls : List (String × Nat) :=
  [("BZ2_hbMakeCodeLengths", 5216), ("BZ2_hbAssignCodes", 0), ("bsW", 0),
    ("BZ2_bz__AssertH__fail", 0), ("fprintf", 0)]

/-- The labels a run is at after the entry block: every one but `bb`, which no block jumps to. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- What a block leaves: a jump to a block that is not the entry block, or a return. -/
abbrev StackNext (s : Step Label Unit) : Prop := ∀ l', s = .jump l' → AfterEntry l'

/-! ## Each block but the entry block stays within 5216 bytes

One lemma per block, each its own declaration. -/

theorem within_bb59 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb59 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb59
  stack_neutral_calls hc

theorem within_bb68 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb68 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb68
  stack_neutral

theorem within_bb72 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb72 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb72
  stack_neutral

theorem within_bb75 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb75 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb75
  stack_neutral

theorem within_bb77 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb77 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb77
  stack_neutral

theorem within_bb86 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb86 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb86
  stack_neutral

theorem within_bb88 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb88 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb88
  stack_neutral

theorem within_bb92 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb92 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb92
  stack_neutral_calls hc

theorem within_bb93 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb93 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb93
  stack_neutral

theorem within_bb98 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb98 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb98
  stack_neutral

theorem within_bb103 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb103 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb103
  stack_neutral

theorem within_bb108 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb108 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb108
  stack_neutral

theorem within_bb117 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb117 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb117
  stack_neutral

theorem within_bb120 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb120 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb120
  stack_neutral

theorem within_bb122 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb122 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb122
  stack_neutral

theorem within_bb125 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb125 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb125
  stack_neutral

theorem within_bb132 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb132 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb132
  stack_neutral

theorem within_bb139 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb139 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb139
  stack_neutral

theorem within_bb145 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb145 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb145
  stack_neutral

theorem within_bb149 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb149 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb149
  stack_neutral

theorem within_bb156 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb156 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb156
  stack_neutral

theorem within_bb160 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb160 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb160
  stack_neutral_calls hc

theorem within_bb171 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb171 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb171
  stack_neutral

theorem within_bb172 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb172 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb172
  stack_neutral

theorem within_bb174 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb174 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb174
  stack_neutral

theorem within_bb178 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb178 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb178
  stack_neutral

theorem within_bb185 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb185 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb185
  stack_neutral

theorem within_bb193 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb193 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb193
  stack_neutral

theorem within_bb195 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      StackWithin E 5216 StackNext
        (step E (.bb195 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  refine StackNeutral.within 5216 ?_
  unfold step bb195
  stack_neutral

theorem within_bb200 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb200 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb200
  stack_neutral

theorem within_bb203 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb203 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb203
  stack_neutral

theorem within_bb205 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb205 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb205
  stack_neutral

theorem within_bb211 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb211 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb211
  stack_neutral

theorem within_bb214 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb214 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb214
  stack_neutral

theorem within_bb216 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb216 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb216
  stack_neutral

theorem within_bb225 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb225 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb225
  stack_neutral

theorem within_bb227 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb227 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb227
  stack_neutral

theorem within_bb230 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb230 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb230
  stack_neutral

theorem within_bb232 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb232 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb232
  stack_neutral

theorem within_bb290 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb290 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb290
  stack_neutral

theorem within_bb291 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      StackWithin E 5216 StackNext
        (step E (.bb291 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  refine StackNeutral.within 5216 ?_
  unfold step bb291
  stack_neutral

theorem within_bb296 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      StackWithin E 5216 StackNext
        (step E (.bb296 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  refine StackNeutral.within 5216 ?_
  unfold step bb296
  stack_neutral

theorem within_bb302 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      StackWithin E 5216 StackNext
        (step E (.bb302 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  refine StackNeutral.within 5216 ?_
  unfold step bb302
  stack_neutral

theorem within_bb306 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb306 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb306
  stack_neutral

theorem within_bb307 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb307 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb307
  stack_neutral

theorem within_bb309 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb309 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb309
  stack_neutral

theorem within_bb314 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb314 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb314
  stack_neutral

theorem within_bb316 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb316 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb316
  stack_neutral

set_option maxHeartbeats 4000000 in
theorem within_bb320 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb320 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb320
  stack_neutral

theorem within_bb1439 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb1439 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb1439
  stack_neutral

theorem within_bb1440 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb1440 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb1440
  stack_neutral

theorem within_bb1442 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb1442 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb1442
  stack_neutral

theorem within_bb1446 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      StackWithin E 5216 StackNext
        (step E (.bb1446 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  refine StackNeutral.within 5216 ?_
  unfold step bb1446
  stack_neutral

theorem within_bb1448 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      StackWithin E 5216 StackNext
        (step E (.bb1448 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  refine StackNeutral.within 5216 ?_
  unfold step bb1448
  stack_neutral

theorem within_bb1465 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb1465 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb1465
  stack_neutral

theorem within_bb1468 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12,
      StackWithin E 5216 StackNext
        (step E (.bb1468 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine StackNeutral.within 5216 ?_
  unfold step bb1468
  stack_neutral

theorem within_bb1469 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      StackWithin E 5216 StackNext
        (step E (.bb1469 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  refine StackNeutral.within 5216 ?_
  unfold step bb1469
  stack_neutral

theorem within_bb1471 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      StackWithin E 5216 StackNext
        (step E (.bb1471 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  refine StackNeutral.within 5216 ?_
  unfold step bb1471
  stack_neutral

theorem within_bb1477 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb1477 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb1477
  stack_neutral

theorem within_bb1483 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      StackWithin E 5216 StackNext
        (step E (.bb1483 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  refine StackNeutral.within 5216 ?_
  unfold step bb1483
  stack_neutral

theorem within_bb1485 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14,
      StackWithin E 5216 StackNext
        (step E (.bb1485 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  refine StackNeutral.within 5216 ?_
  unfold step bb1485
  stack_neutral

theorem within_bb1497 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb1497 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb1497
  stack_neutral

set_option maxHeartbeats 4000000 in
theorem within_bb1501 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb1501 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb1501
  stack_neutral

theorem within_bb2052 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb2052 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb2052
  stack_neutral

theorem within_bb2053 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb2053 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb2053
  stack_neutral

theorem within_bb2055 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      StackWithin E 5216 StackNext
        (step E (.bb2055 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  refine StackNeutral.within 5216 ?_
  unfold step bb2055
  stack_neutral

theorem within_bb2069 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      StackWithin E 5216 StackNext
        (step E (.bb2069 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  refine StackNeutral.within 5216 ?_
  unfold step bb2069
  stack_neutral

theorem within_bb2071 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2071 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2071
  stack_neutral

theorem within_bb2075 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2075 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2075
  stack_neutral_calls hc

theorem within_bb2080 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2080 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2080
  stack_neutral

theorem within_bb2082 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2082 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2082
  stack_neutral_calls hc

theorem within_bb2090 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2090 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2090
  stack_neutral_calls hc

theorem within_bb2093 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2093 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2093
  stack_neutral

theorem within_bb2094 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2094 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2094
  stack_neutral

theorem within_bb2096 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2096 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have h : E.CallFits "BZ2_hbMakeCodeLengths" 5216 := hc _ _ (.inl (by decide))
  unfold step bb2096
  repeat' first
    | refine StackNeutral.bind_within (StackNeutral.gep_neutral _ _) fun _ _ => ?_
    | refine StackNeutral.bind_within (StackNeutral.index_neutral _) fun _ _ => ?_
  refine StackWithin.bind_neutral (StackWithin.call h le_rfl _) fun _ _ => ?_
  stack_neutral_calls hc

theorem within_bb2108 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2108 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2108
  stack_neutral

theorem within_bb2110 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2110 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2110
  stack_neutral

theorem within_bb2112 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2112 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2112
  stack_neutral_calls hc

theorem within_bb2113 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2113 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2113
  stack_neutral

theorem within_bb2117 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2117 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2117
  stack_neutral_calls hc

theorem within_bb2118 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2118 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2118
  stack_neutral

theorem within_bb2119 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2119 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2119
  stack_neutral

theorem within_bb2121 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2121 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2121
  stack_neutral

theorem within_bb2128 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2128 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2128
  stack_neutral

theorem within_bb2130 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2130 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2130
  stack_neutral

theorem within_bb2138 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2138 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2138
  stack_neutral

theorem within_bb2142 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10,
      StackWithin E 5216 StackNext
        (step E (.bb2142 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine StackNeutral.within 5216 ?_
  unfold step bb2142
  stack_neutral

theorem within_bb2149 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2149 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2149
  stack_neutral

theorem within_bb2158 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2158 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2158
  stack_neutral

theorem within_bb2161 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2161 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2161
  stack_neutral

theorem within_bb2163 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2163 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2163
  stack_neutral

theorem within_bb2172 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2172 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2172
  stack_neutral

theorem within_bb2180 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2180 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2180
  stack_neutral

theorem within_bb2189 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2189 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2189
  stack_neutral

theorem within_bb2198 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9,
      StackWithin E 5216 StackNext
        (step E (.bb2198 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine StackNeutral.within 5216 ?_
  unfold step bb2198
  stack_neutral

theorem within_bb2200 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2200 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2200
  stack_neutral

theorem within_bb2202 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2202 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2202
  stack_neutral_calls hc

theorem within_bb2203 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2203 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2203
  stack_neutral

theorem within_bb2205 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2205 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2205
  stack_neutral_calls hc

theorem within_bb2206 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2206 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2206
  stack_neutral_calls hc

theorem within_bb2218 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2218 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2218
  stack_neutral

theorem within_bb2220 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2220 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2220
  stack_neutral

theorem within_bb2223 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2223 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2223
  stack_neutral

theorem within_bb2225 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2225 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2225
  stack_neutral

theorem within_bb2233 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2233 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2233
  stack_neutral

theorem within_bb2237 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2237 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2237
  stack_neutral

theorem within_bb2240 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2240 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2240
  stack_neutral

theorem within_bb2242 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb2242 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb2242
  stack_neutral

theorem within_bb2245 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2245 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2245
  stack_neutral

theorem within_bb2247 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2247 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2247
  stack_neutral

theorem within_bb2252 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2252 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2252
  stack_neutral_calls hc

theorem within_bb2253 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2253 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2253
  stack_neutral_calls hc

theorem within_bb2255 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2255 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2255
  stack_neutral

theorem within_bb2258 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2258 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2258
  stack_neutral

theorem within_bb2260 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2260 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2260
  stack_neutral

theorem within_bb2266 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2266 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2266
  stack_neutral

theorem within_bb2268 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2268 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2268
  stack_neutral

theorem within_bb2276 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2276 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2276
  stack_neutral_calls hc

theorem within_bb2277 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2277 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2277
  stack_neutral_calls hc

theorem within_bb2279 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2279 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2279
  stack_neutral

theorem within_bb2283 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2283 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2283
  stack_neutral

theorem within_bb2285 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb2285 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb2285
  stack_neutral

theorem within_bb2289 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb2289 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb2289
  stack_neutral_calls hc

theorem within_bb2295 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4,
      StackWithin E 5216 StackNext
        (step E (.bb2295 a0 a1 a2 a3 a4)) := by
  intro a0 a1 a2 a3 a4
  refine StackNeutral.within 5216 ?_
  unfold step bb2295
  stack_neutral_calls hc

theorem within_bb2298 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2298 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2298
  stack_neutral

theorem within_bb2301 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2301 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2301
  stack_neutral

theorem within_bb2308 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2308 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2308
  stack_neutral_calls hc

theorem within_bb2311 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2311 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2311
  stack_neutral_calls hc

theorem within_bb2314 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb2314 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb2314
  stack_neutral

theorem within_bb2318 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5,
      StackWithin E 5216 StackNext
        (step E (.bb2318 a0 a1 a2 a3 a4 a5)) := by
  intro a0 a1 a2 a3 a4 a5
  refine StackNeutral.within 5216 ?_
  unfold step bb2318
  stack_neutral_calls hc

theorem within_bb2324 (E : Env) :
    ∀ a0 a1 a2 a3 a4,
      StackWithin E 5216 StackNext
        (step E (.bb2324 a0 a1 a2 a3 a4)) := by
  intro a0 a1 a2 a3 a4
  refine StackNeutral.within 5216 ?_
  unfold step bb2324
  stack_neutral

theorem within_bb2327 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2327 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2327
  stack_neutral

theorem within_bb2329 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2329 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2329
  stack_neutral_calls hc

theorem within_bb2336 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2336 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2336
  stack_neutral

theorem within_bb2339 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2339 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2339
  stack_neutral

theorem within_bb2348 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2348 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2348
  stack_neutral_calls hc

theorem within_bb2351 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2351 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2351
  stack_neutral

theorem within_bb2360 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2360 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2360
  stack_neutral_calls hc

theorem within_bb2362 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8,
      StackWithin E 5216 StackNext
        (step E (.bb2362 a0 a1 a2 a3 a4 a5 a6 a7 a8)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  refine StackNeutral.within 5216 ?_
  unfold step bb2362
  stack_neutral_calls hc

theorem within_bb2366 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2366 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2366
  stack_neutral

theorem within_bb2368 (E : Env) :
    ∀ a0 a1 a2 a3 a4,
      StackWithin E 5216 StackNext
        (step E (.bb2368 a0 a1 a2 a3 a4)) := by
  intro a0 a1 a2 a3 a4
  refine StackNeutral.within 5216 ?_
  unfold step bb2368
  stack_neutral

theorem within_bb2372 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4,
      StackWithin E 5216 StackNext
        (step E (.bb2372 a0 a1 a2 a3 a4)) := by
  intro a0 a1 a2 a3 a4
  refine StackNeutral.within 5216 ?_
  unfold step bb2372
  stack_neutral_calls hc

theorem within_bb2378 (E : Env) :
    ∀ a0 a1 a2 a3,
      StackWithin E 5216 StackNext
        (step E (.bb2378 a0 a1 a2 a3)) := by
  intro a0 a1 a2 a3
  refine StackNeutral.within 5216 ?_
  unfold step bb2378
  stack_neutral

theorem within_bb2381 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2381 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2381
  stack_neutral

theorem within_bb2386 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2386 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2386
  stack_neutral

theorem within_bb2392 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb2392 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb2392
  stack_neutral

theorem within_bb2396 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2396 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2396
  stack_neutral

theorem within_bb2403 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2403 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2403
  stack_neutral_calls hc

theorem within_bb2404 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2404 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2404
  stack_neutral

theorem within_bb2406 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2406 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2406
  stack_neutral

set_option maxHeartbeats 4000000 in
theorem within_bb2410 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2410 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2410
  stack_neutral_calls hc

theorem within_bb2977 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2977 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2977
  stack_neutral

theorem within_bb2978 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2978 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2978
  stack_neutral

theorem within_bb2980 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      StackWithin E 5216 StackNext
        (step E (.bb2980 a0 a1 a2 a3 a4 a5 a6 a7)) := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  refine StackNeutral.within 5216 ?_
  unfold step bb2980
  stack_neutral_calls hc

theorem within_bb3011 (E : Env) :
    ∀ a0 a1 a2 a3 a4 a5 a6,
      StackWithin E 5216 StackNext
        (step E (.bb3011 a0 a1 a2 a3 a4 a5 a6)) := by
  intro a0 a1 a2 a3 a4 a5 a6
  refine StackNeutral.within 5216 ?_
  unfold step bb3011
  stack_neutral

theorem within_bb3014 (E : Env) :
    ∀ a0 a1 a2 a3,
      StackWithin E 5216 StackNext
        (step E (.bb3014 a0 a1 a2 a3)) := by
  intro a0 a1 a2 a3
  refine StackNeutral.within 5216 ?_
  unfold step bb3014
  stack_neutral

theorem within_bb3016 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1,
      StackWithin E 5216 StackNext
        (step E (.bb3016 a0 a1)) := by
  intro a0 a1
  refine StackNeutral.within 5216 ?_
  unfold step bb3016
  stack_neutral_calls hc

theorem within_bb3017 (E : Env) :
    ∀ a0 a1,
      StackWithin E 5216 StackNext
        (step E (.bb3017 a0 a1)) := by
  intro a0 a1
  refine StackNeutral.within 5216 ?_
  unfold step bb3017
  stack_neutral

theorem within_bb3021 (E : Env) (hc : E.CallsFit Calls) :
    ∀ a0 a1,
      StackWithin E 5216 StackNext
        (step E (.bb3021 a0 a1)) := by
  intro a0 a1
  refine StackNeutral.within 5216 ?_
  unfold step bb3021
  stack_neutral_calls hc

theorem within_bb3027 (E : Env) :
    StackWithin E 5216 StackNext
        (step E .bb3027) := by
  refine StackNeutral.within 5216 ?_
  unfold step bb3027
  stack_neutral

/-- Every block but the entry block stays within 5216 bytes, and none jumps back to the entry
block. -/
theorem step_within (E : Env) (hc : E.CallsFit Calls) :
    ∀ l, AfterEntry l → StackWithin E 5216 StackNext (step E l)
  | .bb .., h => h.elim
  | .bb59 a0 a1 a2 a3 a4 a5, _ =>
    within_bb59 E hc a0 a1 a2 a3 a4 a5
  | .bb68 a0 a1 a2 a3 a4 a5, _ =>
    within_bb68 E a0 a1 a2 a3 a4 a5
  | .bb72 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb72 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb75 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb75 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb77 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb77 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb86 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb86 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb88 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb88 E a0 a1 a2 a3 a4 a5 a6
  | .bb92 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb92 E hc a0 a1 a2 a3 a4 a5 a6
  | .bb93 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb93 E a0 a1 a2 a3 a4 a5 a6
  | .bb98 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb98 E a0 a1 a2 a3 a4 a5 a6
  | .bb103 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb103 E a0 a1 a2 a3 a4 a5 a6
  | .bb108 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb108 E a0 a1 a2 a3 a4 a5 a6
  | .bb117 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb117 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb120 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb120 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb122 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb122 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb125 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb125 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb132 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb132 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb139 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb139 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb145 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb145 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb149 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb149 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb156 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb156 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb160 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb160 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb171 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb171 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb172 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb172 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb174 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb174 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb178 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb178 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb185 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb185 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb193 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb193 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb195 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, _ =>
    within_bb195 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  | .bb200 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb200 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb203 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb203 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb205 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb205 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb211 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb211 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb214 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb214 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb216 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb216 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb225 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb225 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb227 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb227 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb230 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb230 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb232 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb232 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb290 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb290 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb291 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, _ =>
    within_bb291 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  | .bb296 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, _ =>
    within_bb296 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  | .bb302 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, _ =>
    within_bb302 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  | .bb306 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb306 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb307 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb307 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb309 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb309 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb314 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb314 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb316 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb316 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb320 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb320 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb1439 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb1439 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb1440 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb1440 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb1442 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb1442 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb1446 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15, _ =>
    within_bb1446 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  | .bb1448 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15, _ =>
    within_bb1448 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  | .bb1465 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb1465 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb1468 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, _ =>
    within_bb1468 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  | .bb1469 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15, _ =>
    within_bb1469 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  | .bb1471 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15, _ =>
    within_bb1471 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  | .bb1477 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb1477 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb1483 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15, _ =>
    within_bb1483 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  | .bb1485 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14, _ =>
    within_bb1485 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  | .bb1497 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb1497 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb1501 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb1501 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb2052 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb2052 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb2053 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb2053 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb2055 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13, _ =>
    within_bb2055 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  | .bb2069 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, _ =>
    within_bb2069 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  | .bb2071 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2071 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2075 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2075 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2080 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2080 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2082 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2082 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2090 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2090 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2093 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2093 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2094 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2094 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2096 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2096 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2108 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2108 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2110 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2110 E a0 a1 a2 a3 a4 a5 a6
  | .bb2112 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2112 E hc a0 a1 a2 a3 a4 a5 a6
  | .bb2113 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2113 E a0 a1 a2 a3 a4 a5 a6
  | .bb2117 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2117 E hc a0 a1 a2 a3 a4 a5 a6
  | .bb2118 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2118 E a0 a1 a2 a3 a4 a5 a6
  | .bb2119 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2119 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2121 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2121 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2128 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2128 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2130 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2130 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2138 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2138 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2142 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, _ =>
    within_bb2142 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | .bb2149 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2149 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2158 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2158 E a0 a1 a2 a3 a4 a5 a6
  | .bb2161 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2161 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2163 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2163 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2172 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2172 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2180 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2180 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2189 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2189 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2198 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, _ =>
    within_bb2198 E a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  | .bb2200 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2200 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2202 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2202 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2203 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2203 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2205 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2205 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2206 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2206 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2218 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2218 E a0 a1 a2 a3 a4 a5 a6
  | .bb2220 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2220 E a0 a1 a2 a3 a4 a5 a6
  | .bb2223 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2223 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2225 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2225 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2233 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2233 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2237 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2237 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2240 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2240 E a0 a1 a2 a3 a4 a5 a6
  | .bb2242 a0 a1 a2 a3 a4 a5, _ =>
    within_bb2242 E a0 a1 a2 a3 a4 a5
  | .bb2245 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2245 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2247 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2247 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2252 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2252 E hc a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2253 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2253 E hc a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2255 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2255 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2258 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2258 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2260 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2260 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2266 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2266 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2268 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2268 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2276 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2276 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2277 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2277 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2279 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2279 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2283 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2283 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2285 a0 a1 a2 a3 a4 a5, _ =>
    within_bb2285 E a0 a1 a2 a3 a4 a5
  | .bb2289 a0 a1 a2 a3 a4 a5, _ =>
    within_bb2289 E hc a0 a1 a2 a3 a4 a5
  | .bb2295 a0 a1 a2 a3 a4, _ =>
    within_bb2295 E hc a0 a1 a2 a3 a4
  | .bb2298 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2298 E a0 a1 a2 a3 a4 a5 a6
  | .bb2301 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2301 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2308 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2308 E hc a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2311 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2311 E hc a0 a1 a2 a3 a4 a5 a6
  | .bb2314 a0 a1 a2 a3 a4 a5, _ =>
    within_bb2314 E a0 a1 a2 a3 a4 a5
  | .bb2318 a0 a1 a2 a3 a4 a5, _ =>
    within_bb2318 E hc a0 a1 a2 a3 a4 a5
  | .bb2324 a0 a1 a2 a3 a4, _ =>
    within_bb2324 E a0 a1 a2 a3 a4
  | .bb2327 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2327 E a0 a1 a2 a3 a4 a5 a6
  | .bb2329 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2329 E hc a0 a1 a2 a3 a4 a5 a6
  | .bb2336 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2336 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2339 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2339 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2348 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2348 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2351 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2351 E a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2360 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2360 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2362 a0 a1 a2 a3 a4 a5 a6 a7 a8, _ =>
    within_bb2362 E hc a0 a1 a2 a3 a4 a5 a6 a7 a8
  | .bb2366 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2366 E a0 a1 a2 a3 a4 a5 a6
  | .bb2368 a0 a1 a2 a3 a4, _ =>
    within_bb2368 E a0 a1 a2 a3 a4
  | .bb2372 a0 a1 a2 a3 a4, _ =>
    within_bb2372 E hc a0 a1 a2 a3 a4
  | .bb2378 a0 a1 a2 a3, _ =>
    within_bb2378 E a0 a1 a2 a3
  | .bb2381 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2381 E a0 a1 a2 a3 a4 a5 a6
  | .bb2386 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2386 E a0 a1 a2 a3 a4 a5 a6
  | .bb2392 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb2392 E a0 a1 a2 a3 a4 a5 a6
  | .bb2396 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2396 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2403 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2403 E hc a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2404 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2404 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2406 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2406 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2410 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2410 E hc a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2977 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2977 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2978 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2978 E a0 a1 a2 a3 a4 a5 a6 a7
  | .bb2980 a0 a1 a2 a3 a4 a5 a6 a7, _ =>
    within_bb2980 E hc a0 a1 a2 a3 a4 a5 a6 a7
  | .bb3011 a0 a1 a2 a3 a4 a5 a6, _ =>
    within_bb3011 E a0 a1 a2 a3 a4 a5 a6
  | .bb3014 a0 a1 a2 a3, _ =>
    within_bb3014 E a0 a1 a2 a3
  | .bb3016 a0 a1, _ =>
    within_bb3016 E hc a0 a1
  | .bb3017 a0 a1, _ =>
    within_bb3017 E a0 a1
  | .bb3021 a0 a1, _ =>
    within_bb3021 E hc a0 a1
  | .bb3027, _ =>
    within_bb3027 E

/-- **The entry block** allocates the four stack objects: it grows the stack by what the layout
reserves for them, `Mem.reserve 12 + Mem.reserve 24 + Mem.reserve 6 + Mem.reserve 16 = 96`, and
jumps to a block that is not the entry block. -/
theorem bb_grows (E : Env) (arg : Ptr) : StackGrows E 96 0 StackNext (bb E arg) := by
  have h : StackGrows E
      (Mem.reserve 12 + (Mem.reserve 24 + (Mem.reserve 6 + (Mem.reserve 16 + 0)))) 0
      StackNext (bb E arg) := by
    unfold bb
    refine StackGrows.alloca_bind fun _ => StackGrows.alloca_bind fun _ =>
      StackGrows.alloca_bind fun _ => StackGrows.alloca_bind fun _ => ?_
    apply StackNeutral.grows
    stack_neutral
  exact h

/-- **The run** from the entry block: it grows the stack by 96 and borrows 5216 more for the
callees, for any fuel. -/
theorem run_grows (E : Env) (hc : E.CallsFit Calls) (fuel : Nat) (arg : Ptr) :
    StackGrows E 96 5216 (fun _ => True) (Step.run (step E) fuel (.bb arg)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg) fun s hs => ?_
    cases s with
    | jump l' =>
      exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l' (hs l' rfl)
    | ret r => exact (StackNeutral.pure trivial).within 5216

/-- `lifted`: the run in its frame, which gives the stack objects back. -/
theorem lifted_within (E : Env) (hc : E.CallsFit Calls) (fuel : Nat) (arg : Ptr) :
    StackWithin E 5312 (fun _ => True) (lifted E fuel arg) :=
  StackGrows.of_frame (run_grows E hc fuel arg)

/-- `entry`, as `Env.call` runs it. -/
theorem entry_within (E : Env) (hc : E.CallsFit Calls) (fuel : Nat) (args : List Val) :
    StackWithin E 5312 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x0) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- **`sendMTFValues` needs 5312 bytes of stack**: in any `Env` whose calls fit, from any memory
`m` with `StackRoom E m 5312`, on any arguments and with any fuel, the run never stops with
`Stop.stack`, and when it returns the live stack objects take what they took in `m`: the
function's four are dead. -/
theorem sendMTFValues_stack (E : Env)
    (hc : E.CallsFit
      [("BZ2_hbMakeCodeLengths", 5216), ("BZ2_hbAssignCodes", 0), ("bsW", 0),
        ("BZ2_bz__AssertH__fail", 0), ("fprintf", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5312) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.sendMTFValues

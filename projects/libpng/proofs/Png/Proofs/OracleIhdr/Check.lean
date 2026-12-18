import Png.Oracle.Ihdr
import Png.Proofs.OracleIhdr.Run

/-!
# Proofs: when the oracle's `checkIHDR` returns without an error

`png_check_IHDR` (`png.c:1960-2122`) as the oracle mirrors it (`Png.Oracle.Ihdr.checkIHDR`), in the
default `pnglibconf.h` configuration (`scripts/pnglibconf.h.prebuilt`), which has
`PNG_MNG_FEATURES_SUPPORTED` and `PNG_SET_USER_LIMITS_SUPPORTED`, for the progressive reader. This
module proves that it ends without a `png_error` exactly when none of its tests fires:
`checkIHDR_ok_iff`.

`TestsPass W H w h bd ct il cm fm` is the proposition that none of them does, each test as the
oracle has it, in the C's order, for the user limits `W` and `H`:

| # | test | C |
|---|------|---|
| 1 | `width == 0` | `png.c:1969-1973` |
| 2 | `width > PNG_UINT_31_MAX` | `png.c:1975-1979` |
| 3 | the row size of `width` is more than the architecture holds | `png.c:1989-2009` |
| 4 | `width > user_width_max` | `png.c:2012-2019` |
| 5 | `height == 0` | `png.c:2021-2025` |
| 6 | `height > PNG_UINT_31_MAX` | `png.c:2027-2031` |
| 7 | `height > user_height_max` | `png.c:2034-2041` |
| 8 | `bit_depth` is not 1, 2, 4, 8 or 16 | `png.c:2044-2049` |
| 9 | `color_type` is 1, 5 or above 6 | `png.c:2051-2056` |
| 10 | a palette with a depth above 8; colour or alpha with a depth below 8 | `png.c:2058-2065` |
| 11 | `interlace_type >= PNG_INTERLACE_LAST` | `png.c:2067-2071` |
| 12 | `compression_type != PNG_COMPRESSION_TYPE_BASE` | `png.c:2073-2077` |
| 13 | `filter_type != PNG_FILTER_TYPE_BASE` | `png.c:2093-2110` |

## What the proof does

`checkIHDR` is a chain of tests, and each one is a `png_warning` and `error = 1`. Lean compiles it
to join points that take the flag `error`. `extract_lets` lifts them into the context, each a
test with everything after it: `j1` is the end of the chain (`png.c:2120-2121`), `j3` the test of
`png.c:2105`, `j4` the test 13, `j5` to `j13`, `jA` and `jB` the tests 12 down to 2, and `j2` is
the value `true` that a failed test gives the flag. `Png.Proofs.OracleIhdr.Run`'s `Cont W H K G`
says of such a continuation `K` that it ends without an error exactly when the flag is clear and
`G` holds. Each of the tests 1 to 12 is one application of `Cont.stage` (`Cont.stage_width` and
`Cont.stage_height` for the tests 4 and 7, which read the user limits): `G` grows by `¬ test`. The
chain ends in `Cont.base` for `j1`, and the test 13 (`j4`) is proved by hand. The tests read the
state in three places: the user limits (`png.c:2012`, `png.c:2034`) and `mode`
(`png.c:2089-2105`); the proof needs the state to `Reads W H`.

## Edge cases and choices

* The test of the filter method (`png.c:2093-2110`) is the one with the MNG branch. In the default
  configuration, with `png_permit_mng_features` never called, `mng_features_permitted` is 0, so the
  test 13 fires for every `filter_type != 0`: the exemption for method 64 (`png.c:2095-2099`) needs
  `PNG_FLAG_MNG_FILTER_64` in `mng_features_permitted`. The warning of `png.c:2089-2091` needs
  `mng_features_permitted != 0`, so it never fires either. The warning of `png.c:2105-2109` fires
  only when `mode` has `PNG_HAVE_PNG_SIGNATURE`, which `png_push_read_sig` (`pngpread.c:147-178`)
  never sets, and it comes after `png.c:2101-2102` has set `error` all the same.
* The warnings do not change the result, only `events`: the proof follows the flag.
* Test 3 (`png.c:1989-2009`) is kept as the oracle has it: on `size_t`, with `width + 7` wrapping in
  32 bits first. `Png.Proofs.OracleIhdr.Numbers.size_test` shows that it never fires.
-/

namespace Png.Proofs.OracleIhdr.Check

open Png.Oracle.State Png.Oracle.Ihdr Png.Oracle.Chunk Png.Proofs.OracleIhdr.Run

variable {I : Png.Oracle.Zlib.Impl}

/-- None of the tests of `png_check_IHDR` (`png.c:1969-2110`) fires, for a width `w`, a height
`h`, a bit depth `bd`, a colour type `ct`, an interlace method `il`, a compression method `cm`
and a filter method `fm`, with the user limits `W` and `H`. The tests are in the C's order, each
as `Png.Oracle.Ihdr.checkIHDR` has it. -/
def TestsPass (W H w h : UInt32) (bd ct il cm fm : UInt8) : Prop :=
  ¬ (w == 0) = true ∧
  ¬ w > uint31Max ∧
  ¬ ((w + 7).toUInt64 &&& ~~~(7 : UInt64)) > (((0xffffffffffffffff - 48 - 1) / 8) - 1) ∧
  ¬ w > W ∧
  ¬ (h == 0) = true ∧
  ¬ h > uint31Max ∧
  ¬ h > H ∧
  ¬ (bd != 1 && bd != 2 && bd != 4 && bd != 8 && bd != 16) = true ∧
  ¬ (ct == 1 || ct == 5 || decide (ct > 6)) = true ∧
  ¬ ((ct == colorTypePalette && decide (bd > 8)) ||
      ((ct == colorTypeRgb || ct == colorTypeGrayAlpha || ct == colorTypeRgbAlpha) &&
        decide (bd < 8))) = true ∧
  ¬ il ≥ 2 ∧
  ¬ (cm != 0) = true ∧
  ¬ (fm != 0) = true

/-- `png_check_IHDR` ends without an error exactly when none of its tests fires: from a read
struct with the user limits `W` and `H` and without `PNG_HAVE_PNG_SIGNATURE` in `mode`. -/
theorem checkIHDR_ok_iff (W H w h : UInt32) (bd ct il cm fm : UInt8) (s : PngStruct I)
    (hs : Reads W H s) :
    (run (checkIHDR w h bd ct il cm fm : M I Unit) s).1 = .ok () ↔
      TestsPass W H w h bd ct il cm fm := by
  unfold checkIHDR
  extract_lets e j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 jA jB
  -- The end of the chain, `png.c:2120-2121`.
  have h1 : Cont W H j1 True := Cont.base W H "Invalid IHDR data"
  -- The warning of `png.c:2105-2109`: `mode` has no signature, so the flag is not touched.
  have h3 : Cont W H j3 True := by
    intro err s hs
    simp only [j3, run_get_bind, hs.2.2, j2, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact h1 err s hs
  -- `png.c:2079-2110`: `mng_features_permitted` is 0, so the test 13 fires if `fm != 0`.
  have h4 : Cont W H j4 (¬ (fm != 0) = true) := by
    intro err s hs
    have hm : (mngFeaturesPermitted != 0) = false := by decide
    have hm2 : (mngFeaturesPermitted &&& flagMngFilter64 != 0) = false := by decide
    simp only [j4, run_get_bind, hm, hm2, Bool.and_false, Bool.false_and, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, j2]
    by_cases hf : (fm != 0) = true
    · simp only [hf, ite_true, run_get_bind, run_warning_bind, not_true_eq_false, and_false,
        iff_false]
      have hs' : Reads W H
          { s with events := s.events.push (.warning "Unknown filter method in IHDR") } := hs
      intro hc
      have := (h3 true _ hs').1 hc
      simp only [Bool.true_eq_false, false_and] at this
    · simp only [hf, Bool.false_eq_true, ite_false, not_false_eq_true, and_true]
      simpa only [and_true] using h1 err s hs
  -- The tests 1 to 12, from the first of the C to the last, each with its continuation.
  refine Iff.trans (b := e = false ∧ TestsPass W H w h bd ct il cm fm) ?_
    ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  unfold TestsPass
  refine Cont.stage (K := jB) ?_ e s hs
  simp only [jB, j2]
  refine Cont.stage (K := jA) ?_
  simp only [jA, j2]
  refine Cont.stage (K := j13) ?_
  simp only [j13, j2]
  refine Cont.stage_width (K := j12) ?_
  simp only [j12, j2]
  refine Cont.stage (K := j11) ?_
  simp only [j11, j2]
  refine Cont.stage (K := j10) ?_
  simp only [j10, j2]
  refine Cont.stage_height (K := j9) ?_
  simp only [j9, j2]
  refine Cont.stage (K := j8) ?_
  simp only [j8, j2]
  refine Cont.stage (K := j7) ?_
  simp only [j7, j2]
  refine Cont.stage (K := j6) ?_
  simp only [j6, j2]
  refine Cont.stage (K := j5) ?_
  simp only [j5, j2]
  refine Cont.stage (K := j4) ?_
  exact h4

end Png.Proofs.OracleIhdr.Check

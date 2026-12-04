import Png.Spec.Quirks

/-!
# Unit tests of `Png.Spec.Quirks`

`spec/Png/Spec/Quirks.lean` is the structure of libpng's departures from the standard (progressive
reader), with `Quirks.strict` (every field `false`) and `Quirks.libpng` (every field `true`).
`checks/spec/quirks.lean` has what the task must provide; these tests pin what the other layers rely
on and that file does not say in one place:

* the fields are 21, in the order of `docs/DEVIATIONS.md` (a field added, removed or moved
  breaks `toList` or the one-hot lists below);
* `Quirks.strict` and `Quirks.libpng` are all `false` and all `true`, field by field;
* the fields are independent: `Quirks.strict` with one field on, and `Quirks.libpng` with one
  field off (what each witness is decoded with), differ from the two modes in that field alone, and
  from each other;
* the derived `Repr` starts with the first field.

Each test is a `#guard`, so building this module runs it.
-/

namespace Png.Test.SpecQuirks

open Png.Spec

/-- The 21 fields of a `Quirks`, in the order of the structure. -/
def toList (q : Quirks) : List Bool :=
  match q with
  | ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
      f20⟩ =>
    [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20]

/-- The list of 21 booleans whose only `true` is at index `i`. -/
def oneHot (i : Nat) : List Bool := (List.range 21).map (· == i)

/-- `Quirks.strict` with one field turned on, one value per field, in the order of the structure. -/
def strictWithOne : List Quirks :=
  [ { Quirks.strict with rejectReservedBit := true },
    { Quirks.strict with skipTypeCheckAfterIdat := true },
    { Quirks.strict with allowUnknownBeforeIhdr := true },
    { Quirks.strict with ignoreTrailingData := true },
    { Quirks.strict with ignoreIendData := true },
    { Quirks.strict with ignoreIendCrc := true },
    { Quirks.strict with ignoreAncillaryCrc := true },
    { Quirks.strict with allowMisplacedAncillary := true },
    { Quirks.strict with allowDuplicateAncillary := true },
    { Quirks.strict with ignoreLateIdat := true },
    { Quirks.strict with truncatePalette := true },
    { Quirks.strict with ignorePlteInGrey := true },
    { Quirks.strict with ignoreInvalidPlteInRgb := true },
    { Quirks.strict with useBadCrcPlteInRgb := true },
    { Quirks.strict with ignoreInvalidTrns := true },
    { Quirks.strict with keepUnmaskedTrns := true },
    { Quirks.strict with ignoreUnmaskedBkgd := true },
    { Quirks.strict with allowExtraImageData := true },
    { Quirks.strict with allowTrailingIdatData := true },
    { Quirks.strict with ignoreZlibErrorAfterImage := true },
    { Quirks.strict with allowIndexBeyondPalette := true } ]

/-- `Quirks.libpng` with one field turned off, one value per field, in the order of the
structure: what each witness of `checks/spec/quirks.lean` is decoded with. -/
def libpngWithoutOne : List Quirks :=
  [ { Quirks.libpng with rejectReservedBit := false },
    { Quirks.libpng with skipTypeCheckAfterIdat := false },
    { Quirks.libpng with allowUnknownBeforeIhdr := false },
    { Quirks.libpng with ignoreTrailingData := false },
    { Quirks.libpng with ignoreIendData := false },
    { Quirks.libpng with ignoreIendCrc := false },
    { Quirks.libpng with ignoreAncillaryCrc := false },
    { Quirks.libpng with allowMisplacedAncillary := false },
    { Quirks.libpng with allowDuplicateAncillary := false },
    { Quirks.libpng with ignoreLateIdat := false },
    { Quirks.libpng with truncatePalette := false },
    { Quirks.libpng with ignorePlteInGrey := false },
    { Quirks.libpng with ignoreInvalidPlteInRgb := false },
    { Quirks.libpng with useBadCrcPlteInRgb := false },
    { Quirks.libpng with ignoreInvalidTrns := false },
    { Quirks.libpng with keepUnmaskedTrns := false },
    { Quirks.libpng with ignoreUnmaskedBkgd := false },
    { Quirks.libpng with allowExtraImageData := false },
    { Quirks.libpng with allowTrailingIdatData := false },
    { Quirks.libpng with ignoreZlibErrorAfterImage := false },
    { Quirks.libpng with allowIndexBeyondPalette := false } ]

-- The modes, field by field.
#guard toList Quirks.strict == List.replicate 21 false
#guard toList Quirks.libpng == List.replicate 21 true
#guard Quirks.strict != Quirks.libpng

-- Twenty-one fields, in the order of the ledger: the n-th turned-on field is the n-th position.
#guard strictWithOne.length == 21
#guard strictWithOne.map toList == (List.range 21).map oneHot

-- What the witnesses are decoded with: libpng with only the n-th field off.
#guard libpngWithoutOne.length == 21
#guard libpngWithoutOne.map toList == (List.range 21).map fun i => (oneHot i).map not

-- Independence: the 21 variants of each kind differ from each other and from both modes.
#guard strictWithOne.eraseDups.length == 21
#guard libpngWithoutOne.eraseDups.length == 21
#guard strictWithOne.all fun q => q != Quirks.strict && q != Quirks.libpng
#guard libpngWithoutOne.all fun q => q != Quirks.strict && q != Quirks.libpng

-- The derived `Repr` lists the fields in the order of the structure.
#guard (reprStr Quirks.strict).startsWith "{ rejectReservedBit := false,"
#guard (reprStr Quirks.libpng).startsWith "{ rejectReservedBit := true,"

end Png.Test.SpecQuirks

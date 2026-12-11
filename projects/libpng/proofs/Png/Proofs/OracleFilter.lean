import Png.Oracle.Filter
import Png.Oracle.State
import Png.Spec.Filter

/-!
# Proofs: libpng's read filters are the spec's

The oracle's mirror of libpng's row unfilters (`Png.Oracle.Filter`: `png_read_filter_row` and the
routines it picks, `pngrutil.c:3962-4177`) reconstructs a scanline as the spec does
(`Png.Spec.Filter.unfilterRow`, from `png-3.md §9.2`, `png-3.md §9.3` and `png-3.md §9.4`):

* `read_filter_row_eq_spec_of_pixel_depth_pos`: for a row and its previous row, a filter type
  from 0 to 4 and `bpp = (pixel_depth + 7) / 8` from 1 to the row size,
  `unfilterRow bpp ft prev row = some (readFilterRow ri row prev ft).toList`. It covers each
  routine `png_read_filter_row` picks: Sub, Up, Avg and both Paeth routines, the one for
  one-byte pixels (`png_read_filter_row_paeth_1byte_pixel`, `pngrutil.c:4023-4072`) and the one
  for the rest (`png_read_filter_row_paeth_multibyte_pixel`, `pngrutil.c:4074-4123`), which
  `png_init_filter_functions` picks by `bpp == 1` (`pngrutil.c:4142-4147`). Both compute the
  spec's `paeth` (`png-3.md §9.4`), here by `paethPredictor_ofNat`.
* `not_read_filter_row_eq_spec`: the same statement without `1 ≤ bpp` is false.

## Why `1 ≤ bpp`

The statement of the task (`checks/proofs/oracle-filter.lean`) has the hypothesis `bpp ≤ rowbytes`
and no lower bound, and it is false at `pixel_depth = 0`, so `bpp = 0`, which satisfies it. In
the filter types 1, 3 and 4 the C code reads the byte `bpp` places before as `*(rp-bpp)`, which
for `bpp = 0` is `*rp` itself, where the spec has an empty window and takes that byte as 0
(`png-3.md §9.2`: the bytes to the left of the first pixel "shall be treated as being zero").
Sub doubles each byte (`pngrutil.c:3973-3977`); Avg adds `*rp` to the byte above before halving
(`pngrutil.c:4016-4017`); the multi-byte Paeth routine, which `png_init_filter_functions` picks
for `bpp = 0` (`pngrutil.c:4142-4147`), has `a = *row` and `c = b`, so its predictor is `*row`
itself (`pngrutil.c:4097-4118`). `not_read_filter_row_eq_spec` is the counterexample, checked by
the kernel, and `read_filter_row_eq_spec_of_pixel_depth_pos` adds the hypothesis
`0 < pixel_depth`, which every image libpng accepts satisfies: `pixel_depth` is
`bit_depth * channels` (`pngrutil.c:966`), `channels` is 1 to 4 (`pngrutil.c:943-963`) and the
bit depth is 1, 2, 4, 8 or 16, which `png_handle_IHDR` leaves to `png_set_IHDR` to check
(`pngrutil.c:972-976`; `png_check_IHDR`, `png.c:2044-2049`).

The check calls `read_filter_row_eq_spec` without that hypothesis, so this module does not define
that name: a theorem of it would be the false statement, or a weaker one that the reviewer has
not agreed to. Once the check takes `(hpix : 0 < ri.pixelDepth.toNat)` after `hbpp`,
`read_filter_row_eq_spec` is `read_filter_row_eq_spec_of_pixel_depth_pos` under that name.

The other hypotheses are as the task has them. `prev.size = row.size` is not needed by the proof:
both sides read a byte of the previous row past its end as 0 (`byteAt` here, `List.getD` in the
spec: `Png.Spec.Filter` says so); it is there because the C routines read `rowbytes` bytes of
`prev_row`. `bpp ≤ rowbytes` is there because the Avg and the multi-byte Paeth routines compute
`rowbytes - bpp` unsigned (`pngrutil.c:4004`, `pngrutil.c:4091`).

## The proof

Both sides are shown to solve the same equations (`Recon`): byte `i` of the result is
`reconByte ft x a b c`, with `x` the filtered byte, `b` the byte above, `a` the result `bpp`
places before and `c` the byte above that one (both 0 within the first pixel). These equations
have one solution (`Recon.unique`, by strong induction on `i`, which needs `1 ≤ bpp`).

* The spec's `unfilterBytes` carries windows of `bpp` bytes: `getD_unfilterBytes` shows by
  induction on the row, for any windows of length `bpp`, that its byte `i` is as above.
* The oracle's loops all have one shape, `rewriteFrom`: from byte `i`, `f` more bytes, each
  rewritten by a function of the row so far. The loop of Sub and of Up, and the first and the
  second loop of Avg and of the multi-byte Paeth routine, differ in the step only. Bytes before
  `i` and from `i + f` on are not touched (`getByte_rewriteFrom_of_lt`,
  `getByte_rewriteFrom_of_ge`), and byte `j` in between is the low byte of the step's value on the
  row as it is before step `j` (`getByte_rewriteFrom_step`). From that follow the equations
  (`getByte_rewriteFrom_first`, `getByte_rewriteFrom_rest`) for a step that `Computes` a byte
  function of the byte, the byte above and, past the first pixel, those `bpp` places before.
* What is left is the arithmetic of one step: C's `int` and its truncation to a byte against
  bytes (`toByte_add_bytes`, `toByte_half`, `toByte_avg`), and the oracle's `paethPredictor`, on
  `Int32`, against the spec's `paeth`, on `Nat` (`paethPredictor_ofNat`).
* The one-byte Paeth routine carries the left and upper-left bytes in `a` and `c` instead of
  reading them back. `paeth1byte_loop` shows that this is the second loop of the multi-byte
  routine with `bpp = 1`: the carried `a`, once masked to the byte that was stored
  (`ofInt_emod`), is the byte before, and `c` is the byte above that.

Edge cases: `ft = 0` (the oracle's `readFilterRow` leaves the row, as the spec's reconstruction
does); `ft` from 1 to 4 pick the routines through `initFilterFunctions`
(`png_init_filter_functions`, `pngrutil.c:4125-4160`); a row of exactly `bpp` bytes (only the
first pixel: the second loops run zero times); sums in `int` (up to 510 in Avg and Paeth) never
overflow it. A filter type above 4 is outside the statement: the spec fails
(`png-3.md §13.1`) and the oracle leaves the row (`pngrutil.c:4170`), the caller having
rejected the type before (`pngpread.c:621-627`).
-/

namespace Png.Proofs.OracleFilter

open Png.Oracle.Filter
open Png.Oracle.State (RowInfo)
open Png.Spec.Filter (reconByte unfilterBytes unfilterRow)

/-! ### The bytes of a row -/

/-- The byte at `i` of `a`, 0 past the end: what `byteAt` reads, as a byte instead of an
`int`. -/
def getByte (a : ByteArray) (i : Nat) : UInt8 :=
  if h : i < a.size then a[i] else 0

/-- `byteAt` is `getByte` as an `int`. -/
theorem byteAt_eq (a : ByteArray) (i : Nat) : byteAt a i = Int32.ofNat (getByte a i).toNat := by
  unfold byteAt getByte
  split <;> simp

/-- A store changes the byte at its index, when it is in the row, and no other. -/
theorem getByte_set! (a : ByteArray) (i : Nat) (v : UInt8) (j : Nat) :
    getByte (a.set! i v) j = if i = j ∧ i < a.size then v else getByte a j := by
  by_cases hi : i < a.size
  · by_cases hj : j < a.size
    · simp only [getByte, ByteArray.size_set!, hj, dite_true, hi, and_true]
      rw [ByteArray.getElem_set! a i j v hi hj]
    · have : ¬ j < (a.set! i v).size := by rwa [ByteArray.size_set!]
      simp only [getByte, this, hj, dite_false]
      simp [show ¬ (i = j ∧ i < a.size) by omega]
  · have h : a.set! i v = a := by
      cases a with
      | mk d =>
        simp only [ByteArray.set!]
        congr 1
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.setIfInBounds_eq_of_size_le (by simpa [ByteArray.size] using hi)
    simp [h, hi]

/-- `store` keeps the size of the row. -/
theorem size_store (a : ByteArray) (i : Nat) (x : Int32) : (store a i x).size = a.size := by
  simp [store]

/-- `store` changes the byte at its index, when it is in the row, to the low byte of `x`. -/
theorem getByte_store (a : ByteArray) (i : Nat) (x : Int32) (j : Nat) :
    getByte (store a i x) j = if i = j ∧ i < a.size then toByte x else getByte a j := by
  simp [store, getByte_set!]

/-- `ByteArray.toList`, a loop on an index, is the list of the array's elements. -/
theorem toList_loop (a : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  by_cases h : i < a.size
  · rw [ByteArray.toList.loop]
    simp only [h]
    rw [toList_loop a (i + 1) _]
    have : a.data.toList.drop i = a.data[i] :: a.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]
      simp
    rw [this]
    simp [ByteArray.get!, getElem!_pos a.data i (by simpa using h)]
  · rw [ByteArray.toList.loop]
    simp only [h]
    have : a.data.toList.length ≤ i := by simpa using h
    simp [List.drop_of_length_le this]
termination_by a.size - i

/-- `ByteArray.toList` is the list of the array's elements. -/
theorem toList_eq (a : ByteArray) : a.toList = a.data.toList := by
  simp [ByteArray.toList, toList_loop]

/-- The list of an array has its size. -/
theorem length_toList (a : ByteArray) : a.toList.length = a.size := by
  simp [toList_eq]

/-- The byte at `j` of the list of an array, 0 past its end, is `getByte`. -/
theorem getD_toList (a : ByteArray) (j : Nat) : a.toList.getD j 0 = getByte a j := by
  rw [toList_eq]
  unfold getByte
  by_cases h : j < a.size
  · simp [h, ByteArray.getElem_eq_getElem_data]
  · have : a.data.toList.length ≤ j := by simpa using h
    simp [h, List.getD_eq_getElem?_getD]

/-! ### The loops of the routines -/

/-- The shape of the loops of the routines: from byte `i`, `f` more bytes, each rewritten by
`v` of the row so far. -/
def rewriteFrom (v : ByteArray → Nat → Int32) : ByteArray → Nat → Nat → ByteArray
  | row, _, 0 => row
  | row, i, f + 1 => rewriteFrom v (store row i (v row i)) (i + 1) f

/-- The loops keep the size of the row. -/
theorem size_rewriteFrom (v : ByteArray → Nat → Int32) (f : Nat) :
    ∀ (row : ByteArray) (i : Nat), (rewriteFrom v row i f).size = row.size := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih => intro row i; simp [rewriteFrom, ih, size_store]

/-- `f + g` bytes are `f` bytes, then `g` more. -/
theorem rewriteFrom_add (v : ByteArray → Nat → Int32) (f g : Nat) :
    ∀ (row : ByteArray) (i : Nat),
      rewriteFrom v row i (f + g) = rewriteFrom v (rewriteFrom v row i f) (i + f) g := by
  induction f with
  | zero => intro row i; simp [rewriteFrom]
  | succ f ih =>
    intro row i
    rw [show f + 1 + g = (f + g) + 1 by omega]
    simp only [rewriteFrom]
    rw [ih]
    congr 1
    omega

/-- The bytes before `i` are not touched. -/
theorem getByte_rewriteFrom_of_lt (v : ByteArray → Nat → Int32) (f : Nat) :
    ∀ (row : ByteArray) (i j : Nat), j < i →
      getByte (rewriteFrom v row i f) j = getByte row j := by
  induction f with
  | zero => intro row i j _; rfl
  | succ f ih =>
    intro row i j hj
    simp only [rewriteFrom]
    rw [ih _ _ _ (by omega), getByte_store]
    simp [show i ≠ j by omega]

/-- The bytes from `i + f` on are not touched. -/
theorem getByte_rewriteFrom_of_ge (v : ByteArray → Nat → Int32) (f : Nat) :
    ∀ (row : ByteArray) (i j : Nat), i + f ≤ j →
      getByte (rewriteFrom v row i f) j = getByte row j := by
  induction f with
  | zero => intro row i j _; rfl
  | succ f ih =>
    intro row i j hj
    simp only [rewriteFrom]
    rw [ih _ _ _ (by omega), getByte_store]
    simp [show i ≠ j by omega]

/-- The byte at `j`, from `i` to `i + f`, is the low byte of what `v` gives for the row as it
is before step `j`. -/
theorem getByte_rewriteFrom_step (v : ByteArray → Nat → Int32) (f : Nat) (row : ByteArray)
    (i j : Nat) (hij : i ≤ j) (hjf : j < i + f) (hj : j < row.size) :
    getByte (rewriteFrom v row i f) j = toByte (v (rewriteFrom v row i (j - i)) j) := by
  have h1 : rewriteFrom v row i f =
      rewriteFrom v (rewriteFrom v row i (j - i)) (i + (j - i)) (f - (j - i)) := by
    rw [← rewriteFrom_add]; congr 1; omega
  rw [h1]
  obtain ⟨g, hg⟩ : ∃ g, f - (j - i) = g + 1 := ⟨f - (j - i) - 1, by omega⟩
  rw [hg]
  simp only [rewriteFrom]
  rw [show i + (j - i) = j by omega]
  rw [getByte_rewriteFrom_of_lt v g _ _ _ (by omega), getByte_store]
  simp [size_rewriteFrom, hj]

/-- The step `v` of a loop, at the first pixel of the row, computes the byte `g` of the byte
being rewritten and the byte above it in `prev`. -/
def ComputesFirst (prev : ByteArray) (g : UInt8 → UInt8 → UInt8)
    (v : ByteArray → Nat → Int32) : Prop :=
  ∀ r j, toByte (v r j) = g (getByte r j) (getByte prev j)

/-- The step `v` of a loop, past the first pixel of the row, computes the byte `g` of the byte
being rewritten, the byte `bpp` places before it, the byte above it in `prev` and the byte
`bpp` places before that. -/
def Computes (bpp : Nat) (prev : ByteArray) (g : UInt8 → UInt8 → UInt8 → UInt8 → UInt8)
    (v : ByteArray → Nat → Int32) : Prop :=
  ∀ r j, toByte (v r j) =
    g (getByte r j) (getByte r (j - bpp)) (getByte prev j) (getByte prev (j - bpp))

/-- A loop of a step that `ComputesFirst` a byte function makes that function of the original
byte and the byte above, wherever it runs. -/
theorem getByte_rewriteFrom_first {prev : ByteArray} {g : UInt8 → UInt8 → UInt8}
    {v : ByteArray → Nat → Int32} (hv : ComputesFirst prev g v) (row : ByteArray) (i f j : Nat)
    (hij : i ≤ j) (hjf : j < i + f) (hj : j < row.size) :
    getByte (rewriteFrom v row i f) j = g (getByte row j) (getByte prev j) := by
  rw [getByte_rewriteFrom_step v f row i j hij hjf hj, hv,
    getByte_rewriteFrom_of_ge v (j - i) row i j (by omega)]

/-- A loop from byte `i`, at least `bpp`, of a step that `Computes` a byte function makes that
function of the original byte, the result `bpp` places before and the bytes above. -/
theorem getByte_rewriteFrom_rest {bpp : Nat} (hbpp : 0 < bpp) {prev : ByteArray}
    {g : UInt8 → UInt8 → UInt8 → UInt8 → UInt8} {v : ByteArray → Nat → Int32}
    (hv : Computes bpp prev g v) (row : ByteArray) (i f j : Nat) (hi : bpp ≤ i)
    (hij : i ≤ j) (hjf : j < i + f) (hj : j < row.size) :
    getByte (rewriteFrom v row i f) j =
      g (getByte row j) (getByte (rewriteFrom v row i f) (j - bpp)) (getByte prev j)
        (getByte prev (j - bpp)) := by
  rw [getByte_rewriteFrom_step v f row i j hij hjf hj, hv,
    getByte_rewriteFrom_of_ge v (j - i) row i j (by omega)]
  have hsplit : rewriteFrom v row i f =
      rewriteFrom v (rewriteFrom v row i (j - i)) (i + (j - i)) (f - (j - i)) := by
    rw [← rewriteFrom_add]
    congr 1
    omega
  rw [hsplit, getByte_rewriteFrom_of_lt v (f - (j - i)) (rewriteFrom v row i (j - i))
    (i + (j - i)) (j - bpp) (by omega)]

/-! ### The arithmetic of a step: `int` on bytes -/

/-- The sum of two `int`s whose exact sum is one stays exact. -/
theorem toInt_add_of (a b : Int32) (h₁ : -2 ^ 31 ≤ a.toInt + b.toInt)
    (h₂ : a.toInt + b.toInt < 2 ^ 31) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The difference of two `int`s whose exact difference is one stays exact. -/
theorem toInt_sub_of (a b : Int32) (h₁ : -2 ^ 31 ≤ a.toInt - b.toInt)
    (h₂ : a.toInt - b.toInt < 2 ^ 31) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The negation of an `int` other than the least one is exact. -/
theorem toInt_neg_of (a : Int32) (h : -2 ^ 31 < a.toInt) : (-a).toInt = -a.toInt := by
  rw [Int32.toInt_neg]
  have := a.toInt_lt
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `cAbs` is the absolute value, but for the least `int`. -/
theorem toInt_cAbs (p : Int32) (h : -2 ^ 31 < p.toInt) :
    (cAbs p).toInt = (p.toInt.natAbs : Int) := by
  unfold cAbs
  by_cases hp : p < 0
  · have hp' := Int32.lt_iff_toInt_lt.mp hp
    rw [Int32.toInt_zero] at hp'
    simp only [hp, ite_true]
    rw [toInt_neg_of p h]
    omega
  · have hp' : ¬ p.toInt < 0 := by
      intro h'
      apply hp
      rw [Int32.lt_iff_toInt_lt, Int32.toInt_zero]
      exact h'
    simp only [hp, ite_false]
    omega

/-- A byte as an `int`. -/
theorem toInt_ofNat_byte (n : Nat) (h : n < 256) : (Int32.ofNat n).toInt = n :=
  Int32.toInt_ofNat_of_lt (by omega)

/-- The oracle's choice of predictor, as the comparisons of the three distances it makes. -/
theorem paethPredictor_eq (a b c : Int32) :
    paethPredictor a b c =
      if cAbs (a - c) < cAbs (b - c) then
        (if cAbs ((b - c) + (a - c)) < cAbs (a - c) then c else b)
      else (if cAbs ((b - c) + (a - c)) < cAbs (b - c) then c else a) := by
  unfold paethPredictor
  by_cases h : cAbs (a - c) < cAbs (b - c) <;> simp [h]

/-- The oracle's Paeth predictor, on `int`s, is the spec's, on naturals, for bytes
(`png-3.md §9.4`). The oracle chooses by two strict comparisons (`pngrutil.c:4114-4118`) where
the spec tests `pa ≤ pb ∧ pa ≤ pc`, then `pb ≤ pc`; the winner is the same in every tie. -/
theorem paethPredictor_ofNat (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    paethPredictor (Int32.ofNat a) (Int32.ofNat b) (Int32.ofNat c) =
      Int32.ofNat (Png.Spec.Filter.paeth a b c) := by
  have hA := toInt_ofNat_byte a ha
  have hB := toInt_ofNat_byte b hb
  have hC := toInt_ofNat_byte c hc
  have hp : (Int32.ofNat b - Int32.ofNat c).toInt = (b : Int) - c := by
    rw [toInt_sub_of _ _ (by omega) (by omega), hB, hC]
  have hq : (Int32.ofNat a - Int32.ofNat c).toInt = (a : Int) - c := by
    rw [toInt_sub_of _ _ (by omega) (by omega), hA, hC]
  have hs : ((Int32.ofNat b - Int32.ofNat c) + (Int32.ofNat a - Int32.ofNat c)).toInt =
      ((b : Int) - c) + ((a : Int) - c) := by
    rw [toInt_add_of _ _ (by omega) (by omega), hp, hq]
  have hpa : (cAbs (Int32.ofNat b - Int32.ofNat c)).toInt = (((b : Int) - c).natAbs : Int) := by
    rw [toInt_cAbs _ (by omega), hp]
  have hpb : (cAbs (Int32.ofNat a - Int32.ofNat c)).toInt = (((a : Int) - c).natAbs : Int) := by
    rw [toInt_cAbs _ (by omega), hq]
  have hpc : (cAbs ((Int32.ofNat b - Int32.ofNat c) + (Int32.ofNat a - Int32.ofNat c))).toInt =
      (((b : Int) - c + ((a : Int) - c)).natAbs : Int) := by
    rw [toInt_cAbs _ (by omega), hs]
  rw [paethPredictor_eq]
  simp only [Int32.lt_iff_toInt_lt, hpa, hpb, hpc, Png.Spec.Filter.paeth]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The spec's `paeth` of bytes is a byte. -/
theorem paeth_lt (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    Png.Spec.Filter.paeth a b c < 256 := by
  simp only [Png.Spec.Filter.paeth]
  split_ifs <;> omega

/-- With nothing to the left and above left, the predictor is the byte above. -/
theorem paeth_zero_left (b : Nat) : Png.Spec.Filter.paeth 0 b 0 = b := by
  simp only [Png.Spec.Filter.paeth]
  split_ifs <;> omega

/-- The conversion `(png_byte)x` of an `int` that is a byte is that byte. -/
theorem toByte_ofNat (n : Nat) (h : n < 2 ^ 31) : toByte (Int32.ofNat n) = UInt8.ofNat n := by
  unfold toByte
  rw [Int32.toInt_ofNat_of_lt h]
  apply UInt8.toNat_inj.mp
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

/-- Halving an `int` that is a byte, in C (`/ 2`), is halving the byte. -/
theorem ofNat_div_two (n : Nat) (h : n < 2 ^ 31) : Int32.ofNat n / 2 = Int32.ofNat (n / 2) := by
  apply Int32.toInt.inj
  rw [Int32.toInt_div, Int32.toInt_ofNat_of_lt h, Int32.toInt_ofNat_of_lt (by omega)]
  have h2 : (2 : Int32).toInt = 2 := by decide
  rw [h2, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The sum of two small naturals in `int`, truncated to a byte, is the sum in `UInt8`. -/
theorem toByte_add_ofNat (m n : Nat) (hm : m < 2 ^ 30) (hn : n < 2 ^ 30) :
    toByte (Int32.ofNat m + Int32.ofNat n) = UInt8.ofNat m + UInt8.ofNat n := by
  rw [← Int32.ofNat_add, toByte_ofNat _ (by omega), UInt8.ofNat_add]

/-- A byte plus a byte, in `int` and truncated, is the sum modulo 256. -/
theorem toByte_add_bytes (x y : UInt8) :
    toByte (Int32.ofNat x.toNat + Int32.ofNat y.toNat) = x + y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  rw [toByte_add_ofNat _ _ (by omega) (by omega)]
  simp

/-- A byte plus half a byte, in `int` and truncated. -/
theorem toByte_half (x b : UInt8) :
    toByte (Int32.ofNat x.toNat + Int32.ofNat b.toNat / 2) = x + UInt8.ofNat (b.toNat / 2) := by
  have hx := x.toNat_lt
  have hb := b.toNat_lt
  rw [ofNat_div_two _ (by omega), toByte_add_ofNat _ _ (by omega) (by omega)]
  simp

/-- A byte plus half the sum of two, in `int` and truncated (`png-3.md §9.3`: the sum is not
reduced modulo 256 before it is halved). -/
theorem toByte_avg (x a b : UInt8) :
    toByte (Int32.ofNat x.toNat + (Int32.ofNat b.toNat + Int32.ofNat a.toNat) / 2) =
      x + UInt8.ofNat ((a.toNat + b.toNat) / 2) := by
  have hx := x.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [← Int32.ofNat_add, ofNat_div_two _ (by omega), toByte_add_ofNat _ _ (by omega) (by omega),
    Nat.add_comm b.toNat a.toNat]
  simp

/-- The oracle's predictor plus a byte, in `int` and truncated, is the byte plus the spec's
`paeth` of the three bytes. -/
theorem toByte_paeth (x a b c : UInt8) :
    toByte (paethPredictor (Int32.ofNat a.toNat) (Int32.ofNat b.toNat) (Int32.ofNat c.toNat) +
        Int32.ofNat x.toNat) =
      x + UInt8.ofNat (Png.Spec.Filter.paeth a.toNat b.toNat c.toNat) := by
  have hx := x.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hp := paeth_lt a.toNat b.toNat c.toNat (by omega) (by omega) (by omega)
  rw [paethPredictor_ofNat _ _ _ (by omega) (by omega) (by omega),
    toByte_add_ofNat _ _ (by omega) (by omega), UInt8.add_comm]
  simp

/-- The `int` `a &= 0xff` of the one-byte Paeth routine (`pngrutil.c:4040`) is the byte that
`(png_byte)a` stored (`pngrutil.c:4033`, `pngrutil.c:4070`). -/
theorem ofInt_emod (x : Int32) : Int32.ofInt (x.toInt % 256) = Int32.ofNat (toByte x).toNat := by
  have h0 : 0 ≤ x.toInt % 256 := by omega
  have h1 : x.toInt % 256 < 256 := by omega
  have e : (toByte x).toNat = (x.toInt % 256).toNat := by
    unfold toByte
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  rw [e, ← Int32.ofInt_eq_ofNat]
  congr 1
  omega

/-- A byte read from the row after a store at that index is the stored byte. -/
theorem byteAt_store_self (row : ByteArray) (i : Nat) (x : Int32) (hi : i < row.size) :
    byteAt (store row i x) i = Int32.ofNat (toByte x).toNat := by
  rw [byteAt_eq, getByte_store]
  simp [hi]

/-! ### The spec's reconstruction, byte by byte -/

/-- `R` solves the reconstruction of the filtered bytes `x`, given the prior row `b`, under the
filter type `ft` with `bpp` bytes per pixel, on the first `n` bytes: each byte is
`reconByte ft x a b c` with `a` and `c` the result and the prior row `bpp` places before, and 0
before the first pixel (`png-3.md §9.2`, Table 11). -/
def Recon (bpp : Nat) (ft : UInt8) (x b R : Nat → UInt8) (n : Nat) : Prop :=
  ∀ i, i < n → R i = reconByte ft (x i) (if i < bpp then 0 else R (i - bpp)) (b i)
    (if i < bpp then 0 else b (i - bpp))

/-- The reconstruction equations have one solution, when a pixel has a byte. -/
theorem Recon.unique {bpp : Nat} (hbpp : 0 < bpp) {ft : UInt8} {x b R R' : Nat → UInt8}
    {n : Nat} (h : Recon bpp ft x b R n) (h' : Recon bpp ft x b R' n) :
    ∀ i, i < n → R i = R' i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rw [h i hi, h' i hi]
    by_cases hib : i < bpp
    · simp [hib]
    · have := ih (i - bpp) (by omega) (by omega)
      simp [hib, this]

/-- The spec's reconstruction keeps the length of the row. -/
theorem length_unfilterBytes (bpp : Nat) (ft : UInt8) :
    ∀ (row aw cw prior : List UInt8),
      (unfilterBytes bpp ft aw cw prior row).length = row.length := by
  intro row
  induction row with
  | nil => intro aw cw prior; simp [unfilterBytes]
  | cons x row ih => intro aw cw prior; simp [unfilterBytes, ih]

/-- The byte at `k` of a window of `w` and the byte `r` after it, less its first byte. -/
theorem getD_shift (w : List UInt8) (r : UInt8) (k : Nat) (hk : k + 1 ≤ w.length) :
    ((w ++ [r]).drop 1).getD k 0 = if k + 1 < w.length then w.getD (k + 1) 0 else r := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append]
  split_ifs with h1 h2 h2
  · rw [Nat.add_comm 1 k]
  · omega
  · omega
  · have : 1 + k - w.length = 0 := by omega
    simp [this]

/-- The byte at `k` of the tail of a list. -/
theorem getD_tail (l : List UInt8) (k : Nat) : l.tail.getD k 0 = l.getD (k + 1) 0 := by
  cases l <;> simp

/-- The first byte of a list, 0 for none, as `getD` and as `headD`. -/
theorem getD_zero_eq_headD (l : List UInt8) : l.getD 0 0 = l.headD 0 := by
  cases l <;> simp

/-- The spec's reconstruction, byte by byte: from windows `aw` of the last `bpp` bytes
reconstructed and `cw` of the `bpp` bytes of `prior` before the current one, as `unfilterBytes`
carries them, byte `i` is `reconByte` of the filtered byte, the byte `bpp` places before it
(from the window within the first pixel), the byte above and the byte `bpp` places before that. -/
theorem getD_unfilterBytes (bpp : Nat) (hbpp : 0 < bpp) (ft : UInt8) :
    ∀ (row aw cw prior : List UInt8), aw.length = bpp → cw.length = bpp →
    ∀ i, i < row.length →
      (unfilterBytes bpp ft aw cw prior row).getD i 0 =
        reconByte ft (row.getD i 0)
          (if i < bpp then aw.getD i 0
            else (unfilterBytes bpp ft aw cw prior row).getD (i - bpp) 0)
          (prior.getD i 0)
          (if i < bpp then cw.getD i 0 else prior.getD (i - bpp) 0) := by
  intro row
  induction row with
  | nil => intro aw cw prior _ _ i hi; simp at hi
  | cons x row ih =>
    intro aw cw prior haw hcw i hi
    have hstep : unfilterBytes bpp ft aw cw prior (x :: row) =
        reconByte ft x (aw.headD 0) (prior.headD 0) (cw.headD 0) ::
          unfilterBytes bpp ft
            ((aw ++ [reconByte ft x (aw.headD 0) (prior.headD 0) (cw.headD 0)]).drop 1)
            ((cw ++ [prior.headD 0]).drop 1) prior.tail row := by
      simp [unfilterBytes]
    rw [hstep]
    generalize hr : reconByte ft x (aw.headD 0) (prior.headD 0) (cw.headD 0) = r at *
    have haw' : ((aw ++ [r]).drop 1).length = bpp := by simp [haw]
    have hcw' : ((cw ++ [prior.headD 0]).drop 1).length = bpp := by simp [hcw]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, hbpp, ↓reduceIte, getD_zero_eq_headD]
      exact hr.symm
    | succ k =>
      have ih' := ih _ _ prior.tail haw' hcw' k (by simpa using hi)
      generalize unfilterBytes bpp ft ((aw ++ [r]).drop 1) ((cw ++ [prior.headD 0]).drop 1)
        prior.tail row = R' at *
      simp only [List.getD_cons_succ]
      rw [ih']
      have hA : (if k < bpp then ((aw ++ [r]).drop 1).getD k 0 else R'.getD (k - bpp) 0) =
          (if k + 1 < bpp then aw.getD (k + 1) 0 else (r :: R').getD (k + 1 - bpp) 0) := by
        by_cases h1 : k < bpp
        · rw [getD_shift aw r k (by omega)]
          by_cases h2 : k + 1 < bpp
          · simp only [h1, h2, haw, ↓reduceIte]
          · have h3 : k + 1 - bpp = 0 := by omega
            simp only [h1, h2, haw, h3, ↓reduceIte, List.getD_cons_zero]
        · have h3 : k + 1 - bpp = (k - bpp) + 1 := by omega
          simp only [h1, show ¬ k + 1 < bpp by omega, h3, ↓reduceIte, List.getD_cons_succ]
      have hC : (if k < bpp then ((cw ++ [prior.headD 0]).drop 1).getD k 0
            else prior.tail.getD (k - bpp) 0) =
          (if k + 1 < bpp then cw.getD (k + 1) 0 else prior.getD (k + 1 - bpp) 0) := by
        by_cases h1 : k < bpp
        · rw [getD_shift cw _ k (by omega)]
          by_cases h2 : k + 1 < bpp
          · simp only [h1, h2, hcw, ↓reduceIte]
          · have h3 : k + 1 - bpp = 0 := by omega
            simp only [h1, h2, hcw, h3, ↓reduceIte, getD_zero_eq_headD]
        · have h3 : k + 1 - bpp = (k - bpp) + 1 := by omega
          simp only [h1, show ¬ k + 1 < bpp by omega, h3, ↓reduceIte, getD_tail]
      rw [hA, hC, getD_tail]

/-- The elements of a run of zeros are zero. -/
theorem getD_replicate_zero (n i : Nat) : (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

/-- The spec's reconstruction of a row solves the reconstruction equations: its windows start as
`bpp` zeros. -/
theorem recon_spec (bpp : Nat) (hbpp : 0 < bpp) (ft : UInt8) (row prior : List UInt8) :
    Recon bpp ft (fun i => row.getD i 0) (fun i => prior.getD i 0)
      (fun i => (unfilterBytes bpp ft (List.replicate bpp 0) (List.replicate bpp 0) prior
        row).getD i 0) row.length := by
  intro i hi
  have h := getD_unfilterBytes bpp hbpp ft row (List.replicate bpp 0) (List.replicate bpp 0)
    prior (by simp) (by simp) i hi
  simp only [h, getD_replicate_zero]

/-! ### Each routine's loops are `rewriteFrom`s of a step -/

/-- The step of the loop of `png_read_filter_row_sub` (`pngrutil.c:3975`): the byte plus the byte
`bpp` places before it. -/
def subStep (bpp : Nat) (r : ByteArray) (j : Nat) : Int32 := byteAt r j + byteAt r (j - bpp)

/-- The step of the loop of `png_read_filter_row_up` (`pngrutil.c:3991`), and of the first loop
of `png_read_filter_row_paeth_multibyte_pixel` (`pngrutil.c:4086`): the byte plus the byte
above it. -/
def upStep (prev : ByteArray) (r : ByteArray) (j : Nat) : Int32 := byteAt r j + byteAt prev j

/-- The step of the first loop of `png_read_filter_row_avg` (`pngrutil.c:4008-4009`): the byte
plus half the byte above it. -/
def avgFirstStep (prev : ByteArray) (r : ByteArray) (j : Nat) : Int32 :=
  byteAt r j + byteAt prev j / 2

/-- The step of the second loop of `png_read_filter_row_avg` (`pngrutil.c:4016-4017`): the byte
plus half the sum of the byte above it and the byte `bpp` places before it. -/
def avgRestStep (bpp : Nat) (prev : ByteArray) (r : ByteArray) (j : Nat) : Int32 :=
  byteAt r j + (byteAt prev j + byteAt r (j - bpp)) / 2

/-- The step of the second loop of `png_read_filter_row_paeth_multibyte_pixel`
(`pngrutil.c:4097-4121`), and of the loop of the one-byte routine (`pngrutil.c:4040-4070`): the
byte plus the Paeth predictor of the byte `bpp` places before it, the byte above it and the one
`bpp` places before that. -/
def paethStep (bpp : Nat) (prev : ByteArray) (r : ByteArray) (j : Nat) : Int32 :=
  paethPredictor (byteAt r (j - bpp)) (byteAt prev j) (byteAt prev (j - bpp)) + byteAt r j

/-- The loop of Sub is a `rewriteFrom`. -/
theorem sub_loop (bpp f : Nat) : ∀ (row : ByteArray) (i : Nat),
    readFilterRowSub.loop bpp row i f = rewriteFrom (subStep bpp) row i f := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih => intro row i; simp only [readFilterRowSub.loop, rewriteFrom, subStep]; exact ih _ _

/-- The loop of Up is a `rewriteFrom`. -/
theorem up_loop (prev : ByteArray) (f : Nat) : ∀ (row : ByteArray) (i : Nat),
    readFilterRowUp.loop prev row i f = rewriteFrom (upStep prev) row i f := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih => intro row i; simp only [readFilterRowUp.loop, rewriteFrom, upStep]; exact ih _ _

/-- The first loop of Avg is a `rewriteFrom`. -/
theorem avg_first (prev : ByteArray) (f : Nat) : ∀ (row : ByteArray) (i : Nat),
    readFilterRowAvg.first prev row i f = rewriteFrom (avgFirstStep prev) row i f := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih =>
    intro row i; simp only [readFilterRowAvg.first, rewriteFrom, avgFirstStep]; exact ih _ _

/-- The second loop of Avg is a `rewriteFrom`. -/
theorem avg_rest (bpp : Nat) (prev : ByteArray) (f : Nat) : ∀ (row : ByteArray) (i : Nat),
    readFilterRowAvg.rest bpp prev row i f = rewriteFrom (avgRestStep bpp prev) row i f := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih =>
    intro row i; simp only [readFilterRowAvg.rest, rewriteFrom, avgRestStep]; exact ih _ _

/-- The first loop of the multi-byte Paeth routine is a `rewriteFrom` of the step of Up. -/
theorem paeth_first (prev : ByteArray) (f : Nat) : ∀ (row : ByteArray) (i : Nat),
    readFilterRowPaethMultibyte.first prev row i f = rewriteFrom (upStep prev) row i f := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih =>
    intro row i; simp only [readFilterRowPaethMultibyte.first, rewriteFrom, upStep]; exact ih _ _

/-- The second loop of the multi-byte Paeth routine is a `rewriteFrom`. -/
theorem paeth_rest (bpp : Nat) (prev : ByteArray) (f : Nat) : ∀ (row : ByteArray) (i : Nat),
    readFilterRowPaethMultibyte.rest bpp prev row i f =
      rewriteFrom (paethStep bpp prev) row i f := by
  induction f with
  | zero => intro row i; rfl
  | succ f ih =>
    intro row i; simp only [readFilterRowPaethMultibyte.rest, rewriteFrom, paethStep]; exact ih _ _

/-- The step of Sub computes the sum of the bytes. -/
theorem computes_sub (bpp : Nat) (prev : ByteArray) :
    Computes bpp prev (fun x a _ _ => x + a) (subStep bpp) := by
  intro r j
  simp only [subStep, byteAt_eq]
  exact toByte_add_bytes _ _

/-- The step of Up computes the sum of the bytes. -/
theorem computesFirst_up (prev : ByteArray) :
    ComputesFirst prev (fun x b => x + b) (upStep prev) := by
  intro r j
  simp only [upStep, byteAt_eq]
  exact toByte_add_bytes _ _

/-- The step of the first loop of Avg computes the byte plus half the byte above. -/
theorem computesFirst_avgFirst (prev : ByteArray) :
    ComputesFirst prev (fun x b => x + UInt8.ofNat (b.toNat / 2)) (avgFirstStep prev) := by
  intro r j
  simp only [avgFirstStep, byteAt_eq]
  exact toByte_half _ _

/-- The step of the second loop of Avg computes the byte plus half the sum
(`png-3.md §9.3`). -/
theorem computes_avgRest (bpp : Nat) (prev : ByteArray) :
    Computes bpp prev (fun x a b _ => x + UInt8.ofNat ((a.toNat + b.toNat) / 2))
      (avgRestStep bpp prev) := by
  intro r j
  simp only [avgRestStep, byteAt_eq]
  exact toByte_avg _ _ _

/-- The step of Paeth computes the byte plus the spec's `paeth` (`png-3.md §9.4`). -/
theorem computes_paeth (bpp : Nat) (prev : ByteArray) :
    Computes bpp prev
      (fun x a b c => x + UInt8.ofNat (Png.Spec.Filter.paeth a.toNat b.toNat c.toNat))
      (paethStep bpp prev) := by
  intro r j
  simp only [paethStep, byteAt_eq]
  exact toByte_paeth _ _ _ _

/-! ### Each routine solves the reconstruction equations -/

/-- Up (`png_read_filter_row_up`, `pngrutil.c:3980-3994`) solves them for filter type 2. -/
theorem recon_up (ri : RowInfo) (row prev : ByteArray) (hrow : row.size = ri.rowbytes.toNat) :
    Recon (bytesPerPixel ri) 2 (getByte row) (getByte prev)
      (getByte (readFilterRowUp ri row prev)) row.size := by
  intro j hj
  have hO : readFilterRowUp ri row prev = rewriteFrom (upStep prev) row 0 row.size := by
    simp only [readFilterRowUp, up_loop, hrow]
  rw [hO, getByte_rewriteFrom_first (computesFirst_up prev) row 0 row.size j (by omega)
    (by omega) hj]
  simp [reconByte]

/-- Sub (`png_read_filter_row_sub`, `pngrutil.c:3962-3978`) solves them for filter type 1. -/
theorem recon_sub (ri : RowInfo) (row prev : ByteArray) (hrow : row.size = ri.rowbytes.toNat)
    (hpos : 0 < bytesPerPixel ri) (hbpp : bytesPerPixel ri ≤ row.size) :
    Recon (bytesPerPixel ri) 1 (getByte row) (getByte prev)
      (getByte (readFilterRowSub ri row prev)) row.size := by
  intro j hj
  have hO : readFilterRowSub ri row prev = rewriteFrom (subStep (bytesPerPixel ri)) row
      (bytesPerPixel ri) (row.size - bytesPerPixel ri) := by
    simp only [readFilterRowSub, sub_loop, hrow]
  rw [hO]
  by_cases hjb : j < bytesPerPixel ri
  · rw [getByte_rewriteFrom_of_lt _ _ _ _ _ hjb]
    simp [reconByte, hjb]
  · rw [getByte_rewriteFrom_rest hpos (computes_sub _ prev) row (bytesPerPixel ri)
      (row.size - bytesPerPixel ri) j (Nat.le_refl _) (by omega) (by omega) hj]
    simp [reconByte, hjb]

/-- Avg (`png_read_filter_row_avg`, `pngrutil.c:3996-4021`) solves them for filter type 3. -/
theorem recon_avg (ri : RowInfo) (row prev : ByteArray) (hrow : row.size = ri.rowbytes.toNat)
    (hpos : 0 < bytesPerPixel ri) (hbpp : bytesPerPixel ri ≤ row.size) :
    Recon (bytesPerPixel ri) 3 (getByte row) (getByte prev)
      (getByte (readFilterRowAvg ri row prev)) row.size := by
  intro j hj
  have hO : readFilterRowAvg ri row prev =
      rewriteFrom (avgRestStep (bytesPerPixel ri) prev)
        (rewriteFrom (avgFirstStep prev) row 0 (bytesPerPixel ri))
        (bytesPerPixel ri) (row.size - bytesPerPixel ri) := by
    simp only [readFilterRowAvg, avg_first, avg_rest, hrow]
  rw [hO]
  have hsz : (rewriteFrom (avgFirstStep prev) row 0 (bytesPerPixel ri)).size = row.size :=
    size_rewriteFrom _ _ _ _
  by_cases hjb : j < bytesPerPixel ri
  · rw [getByte_rewriteFrom_of_lt _ _ _ _ _ hjb,
      getByte_rewriteFrom_first (computesFirst_avgFirst prev) row 0 _ j (by omega) (by omega) hj]
    simp [reconByte, hjb]
  · rw [getByte_rewriteFrom_rest hpos (computes_avgRest _ prev)
      (rewriteFrom (avgFirstStep prev) row 0 (bytesPerPixel ri)) (bytesPerPixel ri)
      (row.size - bytesPerPixel ri) j (Nat.le_refl _) (by omega) (by omega) (by omega),
      getByte_rewriteFrom_of_ge _ _ _ _ _ (by omega)]
    simp [reconByte, hjb]

/-- The multi-byte Paeth routine (`png_read_filter_row_paeth_multibyte_pixel`,
`pngrutil.c:4074-4123`) solves them for filter type 4. -/
theorem recon_paeth_multibyte (ri : RowInfo) (row prev : ByteArray)
    (hrow : row.size = ri.rowbytes.toNat) (hpos : 0 < bytesPerPixel ri)
    (hbpp : bytesPerPixel ri ≤ row.size) :
    Recon (bytesPerPixel ri) 4 (getByte row) (getByte prev)
      (getByte (readFilterRowPaethMultibyte ri row prev)) row.size := by
  intro j hj
  have hO : readFilterRowPaethMultibyte ri row prev =
      rewriteFrom (paethStep (bytesPerPixel ri) prev)
        (rewriteFrom (upStep prev) row 0 (bytesPerPixel ri))
        (bytesPerPixel ri) (row.size - bytesPerPixel ri) := by
    simp only [readFilterRowPaethMultibyte, paeth_first, paeth_rest, hrow]
  rw [hO]
  have hsz : (rewriteFrom (upStep prev) row 0 (bytesPerPixel ri)).size = row.size :=
    size_rewriteFrom _ _ _ _
  by_cases hjb : j < bytesPerPixel ri
  · rw [getByte_rewriteFrom_of_lt _ _ _ _ _ hjb,
      getByte_rewriteFrom_first (computesFirst_up prev) row 0 _ j (by omega) (by omega) hj]
    simp [reconByte, hjb, paeth_zero_left]
  · rw [getByte_rewriteFrom_rest hpos (computes_paeth _ prev)
      (rewriteFrom (upStep prev) row 0 (bytesPerPixel ri)) (bytesPerPixel ri)
      (row.size - bytesPerPixel ri) j (Nat.le_refl _) (by omega) (by omega) (by omega),
      getByte_rewriteFrom_of_ge _ _ _ _ _ (by omega)]
    simp [reconByte, hjb]

/-- The loop of the one-byte Paeth routine (`pngrutil.c:4036-4071`) is the second loop of the
multi-byte routine with `bpp = 1`, a `rewriteFrom` of `paethStep 1`, when it stays inside the row
and carries what the multi-byte routine reads: `a`, masked to a byte (`a &= 0xff`,
`pngrutil.c:4040`), is the byte before and `c` is the byte above that. The first byte
(`pngrutil.c:4031-4033`) and each step (`pngrutil.c:4068-4070`) leave them so. -/
theorem paeth1byte_loop (prev : ByteArray) :
    ∀ (f : Nat) (row : ByteArray) (i : Nat) (a c : Int32),
      1 ≤ i → i + f ≤ row.size → Int32.ofInt (a.toInt % 256) = byteAt row (i - 1) →
      c = byteAt prev (i - 1) →
      readFilterRowPaeth1byte.loop prev row i a c f = rewriteFrom (paethStep 1 prev) row i f := by
  intro f
  induction f with
  | zero => intro row i a c _ _ _ _; rfl
  | succ f ih =>
    intro row i a c hi hf ha hc
    subst hc
    simp only [readFilterRowPaeth1byte.loop, rewriteFrom, paethStep]
    rw [ha]
    apply ih
    · omega
    · rw [size_store]; omega
    · rw [ofInt_emod, show i + 1 - 1 = i by omega, byteAt_store_self _ _ _ (by omega)]
    · simp

/-- The one-byte Paeth routine (`pngrutil.c:4023-4072`) is the multi-byte one with `bpp = 1`,
on a row with a first byte. -/
theorem paeth1byte_eq_multibyte (ri : RowInfo) (row prev : ByteArray)
    (hrow : row.size = ri.rowbytes.toNat) (hbpp : bytesPerPixel ri = 1) (h1 : 1 ≤ row.size) :
    readFilterRowPaeth1byte ri row prev = readFilterRowPaethMultibyte ri row prev := by
  have hR : readFilterRowPaethMultibyte ri row prev =
      rewriteFrom (paethStep 1 prev) (store row 0 (byteAt row 0 + byteAt prev 0)) 1
        (row.size - 1) := by
    simp only [readFilterRowPaethMultibyte, paeth_first, paeth_rest, hrow, hbpp]
    rfl
  rw [hR]
  simp only [readFilterRowPaeth1byte, hrow]
  apply paeth1byte_loop
  · exact Nat.le_refl _
  · rw [size_store]; omega
  · rw [ofInt_emod, byteAt_store_self _ _ _ (by omega)]
  · rfl

/-! ### The dispatcher -/

/-- The filter types as `UInt8`s: from 0 to 4. -/
theorem ft_cases (ft : UInt8) (hft : ft.toNat ≤ 4) :
    ft = 0 ∨ ft = 1 ∨ ft = 2 ∨ ft = 3 ∨ ft = 4 := by
  have h : ft.toNat = 0 ∨ ft.toNat = 1 ∨ ft.toNat = 2 ∨ ft.toNat = 3 ∨ ft.toNat = 4 := by
    omega
  rcases h with h | h | h | h | h
  · exact Or.inl (UInt8.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp h))))

/-- Filter type 0 leaves the row (`pngrutil.c:4170`). -/
theorem readFilterRow_zero (ri : RowInfo) (row prev : ByteArray) :
    readFilterRow ri row prev 0 = row := by
  simp [readFilterRow]

/-- Filter type 1 is Sub (`pngrutil.c:4139`). -/
theorem readFilterRow_one (ri : RowInfo) (row prev : ByteArray) :
    readFilterRow ri row prev 1 = readFilterRowSub ri row prev := by
  simp [readFilterRow, initFilterFunctions]

/-- Filter type 2 is Up (`pngrutil.c:4140`). -/
theorem readFilterRow_two (ri : RowInfo) (row prev : ByteArray) :
    readFilterRow ri row prev 2 = readFilterRowUp ri row prev := by
  simp [readFilterRow, initFilterFunctions]

/-- Filter type 3 is Avg (`pngrutil.c:4141`). -/
theorem readFilterRow_three (ri : RowInfo) (row prev : ByteArray) :
    readFilterRow ri row prev 3 = readFilterRowAvg ri row prev := by
  simp [readFilterRow, initFilterFunctions]

/-- Filter type 4 is the one-byte Paeth routine if `bpp = 1` and the multi-byte one otherwise
(`pngrutil.c:4142-4147`). -/
theorem readFilterRow_four (ri : RowInfo) (row prev : ByteArray) :
    readFilterRow ri row prev 4 =
      if bytesPerPixel ri = 1 then readFilterRowPaeth1byte ri row prev
      else readFilterRowPaethMultibyte ri row prev := by
  simp only [readFilterRow, initFilterFunctions, bytesPerPixel]
  by_cases hb : (ri.pixelDepth.toNat + 7) >>> 3 = 1 <;> simp [hb]

/-- The routines keep the size of the row. -/
theorem size_readFilterRow (ri : RowInfo) (row prev : ByteArray) (ft : UInt8)
    (hft : ft.toNat ≤ 4) (hrow : row.size = ri.rowbytes.toNat)
    (hbpp : bytesPerPixel ri ≤ row.size) :
    (readFilterRow ri row prev ft).size = row.size := by
  rcases ft_cases ft hft with rfl | rfl | rfl | rfl | rfl
  · rw [readFilterRow_zero]
  · rw [readFilterRow_one]; simp only [readFilterRowSub, sub_loop, size_rewriteFrom]
  · rw [readFilterRow_two]; simp only [readFilterRowUp, up_loop, size_rewriteFrom]
  · rw [readFilterRow_three]
    simp only [readFilterRowAvg, avg_first, avg_rest, size_rewriteFrom]
  · have hm : (readFilterRowPaethMultibyte ri row prev).size = row.size := by
      simp only [readFilterRowPaethMultibyte, paeth_first, paeth_rest, size_rewriteFrom]
    rw [readFilterRow_four]
    split
    · next hb => rw [paeth1byte_eq_multibyte ri row prev hrow hb (by omega)]; exact hm
    · exact hm

/-- Whichever routine `readFilterRow` picks for a filter type from 0 to 4, it solves the
reconstruction equations of that type. -/
theorem recon_readFilterRow (ri : RowInfo) (row prev : ByteArray) (ft : UInt8)
    (hft : ft.toNat ≤ 4) (hrow : row.size = ri.rowbytes.toNat)
    (hbpp : bytesPerPixel ri ≤ row.size) (hpos : 0 < bytesPerPixel ri) :
    Recon (bytesPerPixel ri) ft (getByte row) (getByte prev)
      (getByte (readFilterRow ri row prev ft)) row.size := by
  rcases ft_cases ft hft with rfl | rfl | rfl | rfl | rfl
  · rw [readFilterRow_zero]; intro j hj; simp [reconByte]
  · rw [readFilterRow_one]; exact recon_sub ri row prev hrow hpos hbpp
  · rw [readFilterRow_two]; exact recon_up ri row prev hrow
  · rw [readFilterRow_three]; exact recon_avg ri row prev hrow hpos hbpp
  · rw [readFilterRow_four]
    split
    · next hb =>
      rw [paeth1byte_eq_multibyte ri row prev hrow hb (by omega)]
      exact recon_paeth_multibyte ri row prev hrow hpos hbpp
    · exact recon_paeth_multibyte ri row prev hrow hpos hbpp

/-! ### The theorem -/

/-- libpng's read filters, as mirrored, compute `png-3.md §9`'s reconstruction: for a filter
type from 0 to 4, a row of the size `rowbytes` and a previous row of that size, and
`bpp = (pixel_depth + 7) / 8` from 1 to the row size, `Png.Spec.Filter.unfilterRow` of the two
rows is the row `png_read_filter_row` makes (`pngrutil.c:4162-4177`), with either Paeth routine.
The size of the previous row is not used (`_hprev`): a missing byte reads as 0 on both sides. -/
theorem read_filter_row_eq_spec_of_pixel_depth_pos (ri : RowInfo) (row prev : ByteArray)
    (ft : UInt8) (hft : ft.toNat ≤ 4) (hrow : row.size = ri.rowbytes.toNat)
    (_hprev : prev.size = row.size) (hbpp : (ri.pixelDepth.toNat + 7) / 8 ≤ row.size)
    (hpix : 0 < ri.pixelDepth.toNat) :
    unfilterRow ((ri.pixelDepth.toNat + 7) / 8) ft prev.toList row.toList =
      some (readFilterRow ri row prev ft).toList := by
  have hb : bytesPerPixel ri = (ri.pixelDepth.toNat + 7) / 8 := by
    simp [bytesPerPixel, Nat.shiftRight_eq_div_pow]
  have hpos : 0 < bytesPerPixel ri := by omega
  have hbpp' : bytesPerPixel ri ≤ row.size := by omega
  have hft4 : ft ≤ 4 := by
    rw [UInt8.le_iff_toNat_le]; simpa using hft
  have hsz := size_readFilterRow ri row prev ft hft hrow hbpp'
  have hO := recon_readFilterRow ri row prev ft hft hrow hbpp' hpos
  have hS := recon_spec (bytesPerPixel ri) hpos ft row.toList prev.toList
  have e1 : (fun i => row.toList.getD i 0) = getByte row := funext (getD_toList row)
  have e2 : (fun i => prev.toList.getD i 0) = getByte prev := funext (getD_toList prev)
  rw [e1, e2, length_toList] at hS
  rw [← hb]
  simp only [unfilterRow, hft4, ↓reduceIte]
  congr 1
  apply List.ext_getElem
  · rw [length_unfilterBytes, length_toList, length_toList, hsz]
  · intro i h1 h2
    have hi : i < row.size := by
      rw [length_unfilterBytes, length_toList] at h1; exact h1
    have hu := Recon.unique hpos hS hO i hi
    have h3 := getD_toList (readFilterRow ri row prev ft) i
    beta_reduce at hu
    have h4 := hu.trans h3.symm
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at h4
    exact h4

/-! ### Why the statement needs `1 ≤ bpp` -/

/-- A one-byte row of `pixel_depth` 0, which no valid header has, so `bpp = 0`. -/
def zeroDepth : RowInfo :=
  { width := 1, rowbytes := 1, colorType := 0, bitDepth := 0, channels := 0, pixelDepth := 0 }

/-- The statement of `read_filter_row_eq_spec_of_pixel_depth_pos` without `0 < pixel_depth` is
false: at `pixel_depth = 0` the Sub routine (`png_read_filter_row_sub`, `pngrutil.c:3973-3977`)
doubles each byte, `*(rp-bpp)` being `*rp`, where the spec adds the 0 of an empty window: the row
`[1]` above `[0]`, filter type 1, is `some [1]` for the spec and `[2]` for the oracle. -/
theorem not_read_filter_row_eq_spec :
    ¬ ∀ (ri : RowInfo) (row prev : ByteArray) (ft : UInt8) (_ : ft.toNat ≤ 4)
        (_ : row.size = ri.rowbytes.toNat) (_ : prev.size = row.size)
        (_ : (ri.pixelDepth.toNat + 7) / 8 ≤ row.size),
      unfilterRow ((ri.pixelDepth.toNat + 7) / 8) ft prev.toList row.toList =
        some (readFilterRow ri row prev ft).toList := by
  intro h
  have h := h zeroDepth ⟨#[1]⟩ ⟨#[0]⟩ 1 (by decide) (by decide) (by decide) (by decide)
  revert h
  decide +kernel

/- The same at `bpp = 0` for Avg, where the byte above `rp` is added to `*(rp-bpp)` (`*rp`) in
`pngrutil.c:4016-4017`: the row `[2]` above `[0]` is `some [2]` for the spec and `[3]` for the
oracle; and for Paeth, whose predictor is then the byte `a` itself (`pngrutil.c:4097-4118`): the
row `[1]` above `[0]` is `some [1]` and `[2]`. -/
example : unfilterRow 0 3 [0] [2] = some [2] ∧
    (readFilterRow zeroDepth ⟨#[2]⟩ ⟨#[0]⟩ 3).toList = [3] := by decide +kernel
example : unfilterRow 0 4 [0] [1] = some [1] ∧
    (readFilterRow zeroDepth ⟨#[1]⟩ ⟨#[0]⟩ 4).toList = [2] := by decide +kernel

end Png.Proofs.OracleFilter

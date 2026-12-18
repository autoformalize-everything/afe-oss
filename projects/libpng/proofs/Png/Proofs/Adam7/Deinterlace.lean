import Png.Spec.Adam7

/-!
# Proofs: de-interlacing by writes into arrays

`Png.Decoder.Adam7.deinterlace` does not read each pixel of the image from the passes, as
`Png.Spec.Adam7.deinterlace` does: it starts from `height` arrays of `width` copies of `default`
and writes pixel `i` of row `j` of pass `p` at `position p i j` (`png-3.md §8.1`). This module
proves, with the spec's pass geometry, that those writes give the spec's image
(`foldl_passStep_eq_spec`); `Png.Proofs.Adam7` proves that the decoder's loops are those writes.

* `stridedModify f step l start a` is the shape of the decoder's two inner loops: it applies
  `f b` to element `start + n * step` of the array `a`, for the element `b` at index `n` of `l`.
  Element `x` of the result is `f b` of the old one when `x` is `start + n * step` for the
  element `b` at index `n`, and the old one otherwise (`getElem_stridedModify`); an index beyond
  the array is skipped, as `Array.modify` skips it.
* `writePass width height p pass` is the writes of pass `p`: the rows of `pass` up to
  `passHeight height p`, at the rows `yStart + j * yStep` of the image, each with its pixels up to
  `passWidth width p`, at the columns `xStart + i * xStep`. `passStep` is one turn of the loop over
  the passes: `writePass` for the passes 0 to 6, nothing for a later one.
* `Fills width height F out` is the invariant: `out` is `height` rows of `width` pixels, with
  `F x y` at column `x` of row `y`. After the passes `pre` it holds with `F = pixelAt pre`
  (`fills_foldl`), the spec's image made of those passes alone.

The step from the passes `pre` to `pre ++ [pass]` (`fills_writePass`, `fills_passStep`) rests on
which positions a pass has: the pattern of `png-3.md §8.1` gives pass `k` (below 7) exactly the
columns `xStart + i * xStep` of the rows `yStart + j * yStep` (`passOf_eq_iff`, from
`Png.Spec.Adam7.passOf_position` and `Png.Spec.Adam7.position_passOf`). So pass `k` writes only
positions of pass `k`, each of them once, and the positions it writes are inside the image
exactly up to `passWidth` and `passHeight` (`Png.Spec.Adam7.lt_passWidth_iff`,
`Png.Spec.Adam7.lt_passHeight_iff`).

The module follows no C source: both sides are Lean definitions written from the standard.

## Edge cases

* Passes after the seventh are skipped by the decoder and never read by `pixelAt`, whose pass
  numbers are below 7 (`Png.Spec.Adam7.passOf_lt`).
* Rows of a pass beyond `passHeight` and pixels beyond `passWidth` are cut off before the writes:
  they would lie outside the image. A missing row or pixel leaves `default` at its position,
  which is what `pixelAt` reads for it.
* An image with no row or no column comes out the same on both sides: no rows, or rows with no
  pixel.
-/

namespace Png.Proofs.Adam7.Deinterlace

open Png.Spec.Adam7 (passOf passParams passWidth passHeight pixelAt position)

variable {α β γ : Type}

/-! ## Writes at a stride -/

/-- The array `a` with `f b` applied to its element `start + n * step`, for each element `b` of
`l` at index `n`, in order: the shape of the decoder's loop over the rows of a pass and of its
loop over the pixels of a row. An index beyond `a` is left alone. -/
def stridedModify (f : β → γ → γ) (step : Nat) (l : List β) (start : Nat) (a : Array γ) :
    Array γ :=
  (l.foldl (fun acc b => (acc.1.modify acc.2 (f b), acc.2 + step)) (a, start)).1

/-- The first write, then the others from the next index on. -/
theorem stridedModify_cons (f : β → γ → γ) (step : Nat) (b : β) (l : List β) (start : Nat)
    (a : Array γ) :
    stridedModify f step (b :: l) start a =
      stridedModify f step l (start + step) (a.modify start (f b)) := rfl

/-- The writes keep the size of the array. -/
theorem size_stridedModify (f : β → γ → γ) (step : Nat) :
    ∀ (l : List β) (start : Nat) (a : Array γ), (stridedModify f step l start a).size = a.size
  | [], _, _ => rfl
  | b :: l, start, a => by
    rw [stridedModify_cons, size_stridedModify f step l, Array.size_modify]

/-- Element `x` after the writes: `f b` of the old element when `x` is `start + n * step` and `l`
has an element `b` at index `n`, the old element otherwise. -/
theorem getElem_stridedModify (f : β → γ → γ) {step : Nat} (hstep : 0 < step) :
    ∀ (l : List β) (start : Nat) (a : Array γ) (x : Nat)
      (hx : x < (stridedModify f step l start a).size),
      (stridedModify f step l start a)[x] =
        if start ≤ x ∧ (x - start) % step = 0 then
          ((l[(x - start) / step]?).map fun b =>
            f b (a[x]'(by rwa [size_stridedModify] at hx))).getD
              (a[x]'(by rwa [size_stridedModify] at hx))
        else a[x]'(by rwa [size_stridedModify] at hx)
  | [], start, a, x, hx => by simp [stridedModify]
  | b :: l, start, a, x, hx => by
    have hx' : x < a.size := by rwa [size_stridedModify] at hx
    have ih := getElem_stridedModify f hstep l (start + step) (a.modify start (f b)) x
      (by rwa [size_stridedModify, Array.size_modify])
    simp only [stridedModify_cons] at hx ⊢
    rw [ih]
    simp only [Array.getElem_modify]
    rcases Nat.lt_or_ge x (start + step) with hlt | hge
    · rcases Nat.lt_or_ge x start with hlt' | hge'
      · have h1 : ¬ (start ≤ x) := by omega
        have h2 : ¬ (start + step ≤ x) := by omega
        have h3 : start ≠ x := by omega
        simp [h1, h2, h3]
      · rcases Nat.eq_or_lt_of_le hge' with heq | hlt''
        · subst heq
          have h2 : ¬ (start + step ≤ start) := by omega
          simp [h2]
        · have h2 : ¬ (start + step ≤ x) := by omega
          have h3 : start ≠ x := by omega
          have h4 : (x - start) % step ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [h2, h3, h4]
    · have h3 : start ≠ x := by omega
      have e1 : x - start = (x - (start + step)) + step := by omega
      have h1 : start ≤ x := by omega
      rw [e1, Nat.add_mod_right, Nat.add_div_right _ hstep]
      simp [h1, hge, h3]

/-! ## The invariant -/

/-- `out` is `height` rows of `width` pixels, with `F x y` at column `x` of row `y`. -/
def Fills (width height : Nat) (F : Nat → Nat → α) (out : Array (Array α)) : Prop :=
  out.size = height ∧ ∀ y (hy : y < out.size), out[y].size = width ∧
    ∀ x (hx : x < out[y].size), out[y][x] = F x y

/-- Arrays that fill the image with `F` are, as lists, its rows of `F x y`. -/
theorem toList_eq_of_fills {width height : Nat} {F : Nat → Nat → α} {out : Array (Array α)}
    (h : Fills width height F out) :
    out.toList.map Array.toList =
      (List.range height).map fun y => (List.range width).map fun x => F x y := by
  obtain ⟨hs, hrow⟩ := h
  apply List.ext_getElem
  · simp [hs]
  · intro y h1 _
    have hy : y < out.size := by simpa using h1
    obtain ⟨hw, hget⟩ := hrow y hy
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
    apply List.ext_getElem
    · simp [hw]
    · intro x h3 _
      simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
      exact hget x (by simpa using h3)

/-- The decoder's starting arrays fill the image with `default`. -/
theorem fills_replicate [Inhabited α] (width height : Nat) :
    Fills width height (fun _ _ => default)
      (Array.replicate height (Array.replicate width (default : α))) :=
  ⟨by simp, fun _ _ => ⟨by simp, fun _ _ => by simp⟩⟩

/-! ## The positions of a pass -/

/-- The columns and the rows of passes 0 to 6 are a step apart. -/
theorem step_pos {p : Nat} (hp : p < 7) :
    0 < (passParams p).2.2.1 ∧ 0 < (passParams p).2.2.2 := by
  interval_cases p <;> decide

/-- A number `a + q * s` is at least `a`, and `s` steps of it past `a` are whole. -/
theorem le_and_mod_of_add_mul {a q s x : Nat} (h : a + q * s = x) :
    a ≤ x ∧ (x - a) % s = 0 := by
  subst h; simp

/-- A number at least `a`, a whole number of steps `s` past `a`, is `a` plus those steps. -/
theorem add_div_mul_of_mod {a s x : Nat} (h1 : a ≤ x) (h2 : (x - a) % s = 0) :
    a + (x - a) / s * s = x := by
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]; omega

/-- The pattern of `png-3.md §8.1` gives pass `k` exactly the columns `xStart + i * xStep` of the
rows `yStart + j * yStep`. -/
theorem passOf_eq_iff {k : Nat} (hk : k < 7) (x y : Nat) :
    passOf x y = k ↔
      ((passParams k).1 ≤ x ∧ (x - (passParams k).1) % (passParams k).2.2.1 = 0) ∧
        ((passParams k).2.1 ≤ y ∧ (y - (passParams k).2.1) % (passParams k).2.2.2 = 0) := by
  constructor
  · intro hpk
    have h := Png.Spec.Adam7.position_passOf x y
    rw [hpk] at h
    simp only [position, Prod.mk.injEq] at h
    exact ⟨le_and_mod_of_add_mul h.1, le_and_mod_of_add_mul h.2⟩
  · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
    have h := Png.Spec.Adam7.passOf_position hk ((x - (passParams k).1) / (passParams k).2.2.1)
      ((y - (passParams k).2.1) / (passParams k).2.2.2)
    simpa only [position, add_div_mul_of_mod hx1 hx2, add_div_mul_of_mod hy1 hy2] using h

/-! ## The writes of a pass -/

/-- The image `out` after the writes of pass `p`: row `j` of `pass`, up to `passHeight height p`,
at row `yStart + j * yStep`, each of its pixels `i`, up to `passWidth width p`, at column
`xStart + i * xStep` (`png-3.md §8.1`). -/
def writePass (width height p : Nat) (pass : List (List α)) (out : Array (Array α)) :
    Array (Array α) :=
  stridedModify (fun row => stridedModify (fun v _ => v) (passParams p).2.2.1
      (row.take (passWidth width p)) (passParams p).1)
    (passParams p).2.2.2 (pass.take (passHeight height p)) (passParams p).2.1 out

/-- The writes of pass `k` put pixel `(x - xStart) / xStep` of row `(y - yStart) / yStep` of
`pass` at each position `(x, y)` of pass `k`, when `pass` has that pixel, and leave every other
position as it was. -/
theorem fills_writePass {width height k : Nat} (hk : k < 7) (pass : List (List α))
    {F : Nat → Nat → α} {out : Array (Array α)} (h : Fills width height F out) :
    Fills width height (fun x y => if passOf x y = k then
        (pass.getD ((y - (passParams k).2.1) / (passParams k).2.2.2) []).getD
          ((x - (passParams k).1) / (passParams k).2.2.1) (F x y)
      else F x y) (writePass width height k pass out) := by
  obtain ⟨hs, hrow⟩ := h
  obtain ⟨hxst, hyst⟩ := step_pos hk
  unfold writePass
  refine ⟨by rw [size_stridedModify, hs], fun y hy => ?_⟩
  have hy' : y < out.size := by rwa [size_stridedModify] at hy
  obtain ⟨hw, hget⟩ := hrow y hy'
  -- Row `y` is written when it is row `j` of the pass, and pixel `x` of it when it is pixel `i`.
  have hjlt (cy : (passParams k).2.1 ≤ y ∧ (y - (passParams k).2.1) % (passParams k).2.2.2 = 0) :
      (y - (passParams k).2.1) / (passParams k).2.2.2 < passHeight height k := by
    rw [Png.Spec.Adam7.lt_passHeight_iff hk 0]
    simp only [position]
    rw [add_div_mul_of_mod cy.1 cy.2]
    omega
  rw [getElem_stridedModify _ hyst]
  split_ifs with cy
  · rcases hj : (List.take (passHeight height k) pass)[(y - (passParams k).2.1) /
        (passParams k).2.2.2]? with _ | row
    · -- The pass has no row `j`: the row keeps its pixels.
      simp only [Option.map_none, Option.getD_none]
      refine ⟨hw, fun x hx => ?_⟩
      rw [hget x hx]
      split_ifs with hpk
      · rw [List.getElem?_take, ite_eq_left (hjlt cy)] at hj
        simp [List.getD_eq_getElem?_getD, hj]
      · rfl
    · simp only [Option.map_some, Option.getD_some]
      refine ⟨by rw [size_stridedModify, hw], fun x hx => ?_⟩
      have hx' : x < out[y].size := by rwa [size_stridedModify] at hx
      rw [getElem_stridedModify _ hxst, hget x hx']
      by_cases hpk : passOf x y = k
      · have cx := ((passOf_eq_iff hk x y).mp hpk).1
        rw [ite_eq_left cx, ite_eq_left hpk]
        have hilt : (x - (passParams k).1) / (passParams k).2.2.1 < passWidth width k := by
          rw [Png.Spec.Adam7.lt_passWidth_iff hk _ 0]
          simp only [position]
          rw [add_div_mul_of_mod cx.1 cx.2]
          omega
        rw [List.getElem?_take, ite_eq_left (hjlt cy)] at hj
        simp [List.getD_eq_getElem?_getD, hj, hilt]
      · have cx : ¬ ((passParams k).1 ≤ x ∧ (x - (passParams k).1) % (passParams k).2.2.1 = 0) :=
          fun c => hpk ((passOf_eq_iff hk x y).mpr ⟨c, cy⟩)
        rw [ite_eq_right cx, ite_eq_right hpk]
  · refine ⟨hw, fun x hx => ?_⟩
    rw [hget x hx]
    have hpk : passOf x y ≠ k := fun e => cy ((passOf_eq_iff hk x y).mp e).2
    simp [hpk]

/-! ## The loop over the passes -/

/-- `Png.Spec.Adam7.pixelAt` with the pass parameters read by projections. -/
theorem pixelAt_eq [Inhabited α] (passes : List (List (List α))) (x y : Nat) :
    pixelAt passes x y = ((passes.getD (passOf x y) []).getD
        ((y - (passParams (passOf x y)).2.1) / (passParams (passOf x y)).2.2.2) []).getD
        ((x - (passParams (passOf x y)).1) / (passParams (passOf x y)).2.2.1) default := rfl

/-- One more pass changes the spec's image at the positions of that pass only. -/
theorem pixelAt_append [Inhabited α] (pre : List (List (List α))) (pass : List (List α))
    (x y : Nat) :
    pixelAt (pre ++ [pass]) x y = if passOf x y = pre.length then
      (pass.getD ((y - (passParams pre.length).2.1) / (passParams pre.length).2.2.2) []).getD
        ((x - (passParams pre.length).1) / (passParams pre.length).2.2.1) (pixelAt pre x y)
    else pixelAt pre x y := by
  rw [pixelAt_eq, pixelAt_eq]
  split_ifs with h
  · rw [h]
    simp [List.getD_eq_getElem?_getD]
  · rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have h1 : pre.length ≤ passOf x y := hgt.le
      have h2 : [pass].length ≤ passOf x y - pre.length := by
        simp only [List.length_singleton]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
        List.getElem?_eq_none (Nat.le_of_lt hgt), List.getElem?_eq_none h2]

/-- One turn of the decoder's loop over the passes, from the image and the number of the pass:
the writes of a pass numbered below 7, none for a later one. -/
def passStep (width height : Nat) (acc : Array (Array α) × Nat) (pass : List (List α)) :
    Array (Array α) × Nat :=
  if acc.2 < 7 then (writePass width height acc.2 pass acc.1, acc.2 + 1) else (acc.1, acc.2 + 1)

/-- A turn of the loop takes the spec's image of the passes `pre` to that of `pre ++ [pass]`. -/
theorem fills_passStep [Inhabited α] {width height : Nat} {pre : List (List (List α))}
    (pass : List (List α)) {out : Array (Array α)} (h : Fills width height (pixelAt pre) out) :
    Fills width height (pixelAt (pre ++ [pass]))
      (passStep width height (out, pre.length) pass).1 := by
  unfold passStep
  split_ifs with hk
  · have e : pixelAt (pre ++ [pass]) = fun x y => if passOf x y = pre.length then
        (pass.getD ((y - (passParams pre.length).2.1) / (passParams pre.length).2.2.2) []).getD
          ((x - (passParams pre.length).1) / (passParams pre.length).2.2.1) (pixelAt pre x y)
        else pixelAt pre x y :=
      funext fun x => funext fun y => pixelAt_append pre pass x y
    rw [e]
    exact fills_writePass hk pass h
  · have e : pixelAt (pre ++ [pass]) = pixelAt pre := by
      funext x y
      have := Png.Spec.Adam7.passOf_lt x y
      have hne : passOf x y ≠ pre.length := by omega
      simp [pixelAt_append, hne]
    rw [e]
    exact h

/-- After the passes `pre`, the loop over the passes `rest` leaves the spec's image of
`pre ++ rest`. -/
theorem fills_foldl [Inhabited α] (width height : Nat) :
    ∀ (rest pre : List (List (List α))) (out : Array (Array α)),
      Fills width height (pixelAt pre) out →
      Fills width height (pixelAt (pre ++ rest))
        (rest.foldl (passStep width height) (out, pre.length)).1
  | [], pre, out, h => by simpa using h
  | pass :: rest, pre, out, h => by
    have e : passStep width height (out, pre.length) pass =
        ((passStep width height (out, pre.length) pass).1, (pre ++ [pass]).length) := by
      simp only [passStep, List.length_append, List.length_singleton]
      split_ifs <;> rfl
    rw [List.foldl_cons, e]
    simpa using fills_foldl width height rest (pre ++ [pass]) _ (fills_passStep pass h)

/-- The writes of all the passes, from `height` rows of `width` copies of `default`, give the
spec's image. -/
theorem foldl_passStep_eq_spec [Inhabited α] (width height : Nat)
    (passes : List (List (List α))) :
    (passes.foldl (passStep width height)
        (Array.replicate height (Array.replicate width default), 0)).1.toList.map Array.toList =
      Png.Spec.Adam7.deinterlace width height passes := by
  have e : pixelAt ([] : List (List (List α))) = fun _ _ => default := by
    funext x y
    simp [pixelAt_eq]
  have h0 : Fills width height (pixelAt ([] : List (List (List α))))
      (Array.replicate height (Array.replicate width default)) := by
    rw [e]
    exact fills_replicate width height
  simpa [Png.Spec.Adam7.deinterlace] using
    toList_eq_of_fills (fills_foldl width height passes [] _ h0)

/-! ## The decoder's array operations -/

/-- `Array.set!` is `Array.modify` with a constant function. -/
theorem set!_eq_modify (a : Array γ) (i : Nat) (v : γ) :
    a.set! i v = a.modify i (fun _ => v) := by
  apply Array.ext
  · simp
  · intro j h1 _
    have hj : j < a.size := by simpa using h1
    simp [Array.getElem_setIfInBounds hj, Array.getElem_modify]

/-- A loop body in `Id` that yields in both branches of an `if` yields the `if`. -/
theorem ite_pure_yield {δ : Type} (c : Prop) [Decidable c] (a b : δ) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep δ)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

end Png.Proofs.Adam7.Deinterlace

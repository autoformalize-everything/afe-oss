import fn.BZ2_decompress.SymbolsArm

/-!
# `BZ2_decompress`: the symbols, runs and move-to-front

`ArmSpec` (`State.lean`) for the six labels `mtf1` to `mtf6` (`decompress.c:379-491`), about the
blocks of `Lifted.lean`: from the label's block the run is where `Parser.arm` says, at the next
label, at `AtFinish` when the symbol read is the end of the block, at the common exit after an
error, or returned for more input.

The parts:

* `SymbolsBlocks`, `SymbolsBase`, `SymbolsState`, `SymbolsMem`: the blocks of the loop by name,
  `Steps`, `int32` arithmetic, and `Mid`, the invariant at any block of the loop.
* `SymbolsLookup`, `SymbolsLookEnd`: the lookup (`decompress.c:90-101`) against
  `Parser.lookup`.
* `SymbolsMtfSpec`, `SymbolsMtf`, `SymbolsMtfGen`: the move-to-front in 16 segments
  (`decompress.c:427-481`) against `moveToFront`, with the rebuild when a segment reaches 0.
* `SymbolsRun`: the fill loop of a run (`decompress.c:408-421`), for `tt` and for `ll16`. A run
  that overruns the block is stored up to `nblockMAX` and then is the error.
* `SymbolsAppend`, `SymbolsByte`, `SymbolsTopEnd`, `SymbolsHead`: a byte, a run digit, the end
  of a run, the end of the block, and the head of the next symbol.
* `SymbolsArm`: the bits of a symbol, for the six labels.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser
open Sym

/-- The first bits of the first symbol of the block. -/
theorem armSpec_mtf1 (E : Env) : ArmSpec E .mtf1 armBound := by
  intro _ L g x s m _ hinv hrep _ _
  refine bits_arm (head := b2703 L x) (take := b2707 L x) (check := b2720 L x)
    (refill := b2727 L x) (hi := b2762 L x) (latch := b2768 L x) .mtf1 .mtf2
    ⟨by decide, by decide⟩ (by decide) rfl rfl
    (fun n hn => ⟨by rw [← hn]; rfl, rfl, rfl, rfl, rfl⟩)
    (fun v => b2770 L { x with zvec := v }) (fun n hn => by unfold b2707; rw [hn]; rfl)
    (fun v s' m' M ok _ _ ev => look1_end M ok ev.symm) hinv hrep

/-- One more bit of the first symbol. -/
theorem armSpec_mtf2 (E : Env) : ArmSpec E .mtf2 armBound := by
  intro _ L g x s m _ hinv hrep _ _
  exact bit_arm (head := b2783 L x) (take := b2787 L x) (check := b2798 L x)
    (refill := b2805 L x) (hi := b2840 L x) (latch := b2846 L x) .mtf2 (Or.inl rfl) rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun zj zvec => b2770 L { x with zj := zj, zvec := zvec }) rfl
    (fun _ _ _ M ok _ _ => look1_end M ok rfl) hinv hrep

/-- The first bits of a symbol after RUNA or RUNB. -/
theorem armSpec_mtf3 (E : Env) : ArmSpec E .mtf3 armBound := by
  intro _ L g x s m _ hinv hrep _ _
  have run := hrep.body.run (Or.inl (by decide))
  have bnd := hinv.run (Or.inl (by decide))
  refine bits_arm (head := b2926 L x) (take := b2930 L x) (check := b2943 L x)
    (refill := b2950 L x) (hi := b2985 L x) (latch := b2991 L x) .mtf3 .mtf4
    ⟨by decide, by decide⟩ (by decide) rfl rfl
    (fun n hn => ⟨by rw [← hn]; rfl, rfl, rfl, rfl, rfl⟩)
    (fun v => b2993 L { x with zvec := v }) (fun n hn => by unfold b2930; rw [hn]; rfl)
    (fun v s' m' M ok es N ev => look3_end M ok ev.symm
      (by rw [es]; exact run.1) (by rw [N]; exact run.2) (by rw [es, N]; exact bnd))
    hinv hrep

/-- One more bit of a symbol after RUNA or RUNB. -/
theorem armSpec_mtf4 (E : Env) : ArmSpec E .mtf4 armBound := by
  intro _ L g x s m _ hinv hrep _ _
  have run := hrep.body.run (Or.inr (by decide))
  have bnd := hinv.run (Or.inr (by decide))
  exact bit_arm (head := b3006 L x) (take := b3010 L x) (check := b3021 L x)
    (refill := b3028 L x) (hi := b3063 L x) (latch := b3069 L x) .mtf4 (Or.inr (Or.inl rfl))
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun zj zvec => b2993 L { x with zj := zj, zvec := zvec }) rfl
    (fun _ _ _ M ok es N => look3_end M ok rfl
      (by rw [es]; exact run.1) (by rw [N]; exact run.2) (by rw [es, N]; exact bnd))
    hinv hrep

/-- The first bits of a symbol after a byte. -/
theorem armSpec_mtf5 (E : Env) : ArmSpec E .mtf5 armBound := by
  intro _ L g x s m _ hinv hrep _ _
  refine bits_arm (head := b3399 L x) (take := b3403 L x) (check := b3416 L x)
    (refill := b3423 L x) (hi := b3458 L x) (latch := b3464 L x) .mtf5 .mtf6
    ⟨by decide, by decide⟩ (by decide) rfl rfl
    (fun n hn => ⟨by rw [← hn]; rfl, rfl, rfl, rfl, rfl⟩)
    (fun v => b3466 L { x with zvec := v }) (fun n hn => by unfold b3403; rw [hn]; rfl)
    (fun v s' m' M ok _ _ ev => look5_end M ok ev.symm) hinv hrep

/-- One more bit of a symbol after a byte. -/
theorem armSpec_mtf6 (E : Env) : ArmSpec E .mtf6 armBound := by
  intro _ L g x s m _ hinv hrep _ _
  exact bit_arm (head := b3479 L x) (take := b3483 L x) (check := b3494 L x)
    (refill := b3501 L x) (hi := b3536 L x) (latch := b3542 L x) .mtf6 (Or.inr (Or.inr rfl))
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun zj zvec => b3466 L { x with zj := zj, zvec := zvec }) rfl
    (fun _ _ _ M ok _ _ => look5_end M ok rfl) hinv hrep

end Bzip2.Bridge.Fn.BZ2_decompress

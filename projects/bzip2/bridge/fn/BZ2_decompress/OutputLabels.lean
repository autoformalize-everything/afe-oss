import fn.BZ2_decompress.State

/-!
# The labels of the blocks after the end-of-block symbol (`decompress.c:494-584`)

One abbreviation `lNNNN` for the label of each block `bbNNNN` from `bb3567` to `bb4098`: the
locals are taken from `x`, the block's own values (loop counters and the like) are arguments.
`step_lNNNN` says which block it runs.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge

abbrev l3567 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3567 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

theorem step_l3567 (E : Env) (L : Layout) (x : Locals) :
    step E (l3567 L x) =
    bb3567 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i := rfl

abbrev l3571 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3571 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

theorem step_l3571 (E : Env) (L : Layout) (x : Locals) :
    step E (l3571 L x) =
    bb3571 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i := rfl

abbrev l3577 (L : Layout) (x : Locals) (x_32 : Bits 32) : Label :=
  .g1 (.bb3577 x_32 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3577 (E : Env) (L : Layout) (x : Locals) (x_32 : Bits 32) :
    step E (l3577 L x x_32) =
    bb3577 E x_32 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j := rfl

abbrev l3579 (L : Layout) (x : Locals) (x_32 : Bits 32) : Label :=
  .g1 (.bb3579 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_32)

theorem step_l3579 (E : Env) (L : Layout) (x : Locals) (x_32 : Bits 32) :
    step E (l3579 L x x_32) =
    bb3579 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_32 := rfl

abbrev l3585 (L : Layout) (x : Locals) (x_32 : Bits 32) : Label :=
  .g1 (.bb3585 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_32)

theorem step_l3585 (E : Env) (L : Layout) (x : Locals) (x_32 : Bits 32) :
    step E (l3585 L x x_32) =
    bb3585 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_32 := rfl

abbrev l3593 (L : Layout) (x : Locals) (x_32 : Bits 32) : Label :=
  .g1 (.bb3593 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_32)

theorem step_l3593 (E : Env) (L : Layout) (x : Locals) (x_32 : Bits 32) :
    step E (l3593 L x x_32) =
    bb3593 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_32 := rfl

abbrev l3595 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3595 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3595 (E : Env) (L : Layout) (x : Locals) :
    step E (l3595 L x) =
    bb3595 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j := rfl

abbrev l3598 (L : Layout) (x : Locals) (x_33 : Bits 32) : Label :=
  .g1 (.bb3598 x_33 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3598 (E : Env) (L : Layout) (x : Locals) (x_33 : Bits 32) :
    step E (l3598 L x x_33) =
    bb3598 E x_33 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j := rfl

abbrev l3600 (L : Layout) (x : Locals) (x_33 : Bits 32) : Label :=
  .g1 (.bb3600 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_33)

theorem step_l3600 (E : Env) (L : Layout) (x : Locals) (x_33 : Bits 32) :
    step E (l3600 L x x_33) =
    bb3600 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_33 := rfl

abbrev l3612 (L : Layout) (x : Locals) (x_34 : Bits 32) : Label :=
  .g1 (.bb3612 x_34 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3612 (E : Env) (L : Layout) (x : Locals) (x_34 : Bits 32) :
    step E (l3612 L x x_34) =
    bb3612 E x_34 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j := rfl

abbrev l3614 (L : Layout) (x : Locals) (x_34 : Bits 32) : Label :=
  .g1 (.bb3614 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_34)

theorem step_l3614 (E : Env) (L : Layout) (x : Locals) (x_34 : Bits 32) :
    step E (l3614 L x x_34) =
    bb3614 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_34 := rfl

abbrev l3628 (L : Layout) (x : Locals) (x_35 : Bits 32) : Label :=
  .g1 (.bb3628 x_35 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3628 (E : Env) (L : Layout) (x : Locals) (x_35 : Bits 32) :
    step E (l3628 L x x_35) =
    bb3628 E x_35 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j := rfl

abbrev l3630 (L : Layout) (x : Locals) (x_35 : Bits 32) : Label :=
  .g1 (.bb3630 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_35)

theorem step_l3630 (E : Env) (L : Layout) (x : Locals) (x_35 : Bits 32) :
    step E (l3630 L x x_35) =
    bb3630 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_35 := rfl

abbrev l3636 (L : Layout) (x : Locals) (x_35 : Bits 32) : Label :=
  .g1 (.bb3636 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_35)

theorem step_l3636 (E : Env) (L : Layout) (x : Locals) (x_35 : Bits 32) :
    step E (l3636 L x x_35) =
    bb3636 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_35 := rfl

abbrev l3644 (L : Layout) (x : Locals) (x_35 : Bits 32) : Label :=
  .g1 (.bb3644 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_35)

theorem step_l3644 (E : Env) (L : Layout) (x : Locals) (x_35 : Bits 32) :
    step E (l3644 L x x_35) =
    bb3644 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_35 := rfl

abbrev l3647 (L : Layout) (x : Locals) (x_36 : Bits 32) : Label :=
  .g1 (.bb3647 x_36 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3647 (E : Env) (L : Layout) (x : Locals) (x_36 : Bits 32) :
    step E (l3647 L x x_36) =
    bb3647 E x_36 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j := rfl

abbrev l3649 (L : Layout) (x : Locals) (x_36 : Bits 32) : Label :=
  .g1 (.bb3649 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_36)

theorem step_l3649 (E : Env) (L : Layout) (x : Locals) (x_36 : Bits 32) :
    step E (l3649 L x x_36) =
    bb3649 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_36 := rfl

abbrev l3662 (L : Layout) (x : Locals) (x_36 : Bits 32) : Label :=
  .g1 (.bb3662 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_36)

theorem step_l3662 (E : Env) (L : Layout) (x : Locals) (x_36 : Bits 32) :
    step E (l3662 L x x_36) =
    bb3662 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_36 := rfl

abbrev l3664 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3664 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3664 (E : Env) (L : Layout) (x : Locals) :
    step E (l3664 L x) =
    bb3664 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j := rfl

abbrev l3672 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3672 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3672 (E : Env) (L : Layout) (x : Locals) :
    step E (l3672 L x) =
    bb3672 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j := rfl

abbrev l3675 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3675 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3675 (E : Env) (L : Layout) (x : Locals) :
    step E (l3675 L x) =
    bb3675 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j := rfl

abbrev l3680 (L : Layout) (x : Locals) (x_37 : Bits 32) : Label :=
  .g1 (.bb3680 x_37 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t)

theorem step_l3680 (E : Env) (L : Layout) (x : Locals) (x_37 : Bits 32) :
    step E (l3680 L x x_37) =
    bb3680 E x_37 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t := rfl

abbrev l3682 (L : Layout) (x : Locals) (x_37 : Bits 32) : Label :=
  .g1 (.bb3682 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_37)

theorem step_l3682 (E : Env) (L : Layout) (x : Locals) (x_37 : Bits 32) :
    step E (l3682 L x x_37) =
    bb3682 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_37 := rfl

abbrev l3693 (L : Layout) (x : Locals) (x_38 : Bits 32) : Label :=
  .g1 (.bb3693 x_38 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t)

theorem step_l3693 (E : Env) (L : Layout) (x : Locals) (x_38 : Bits 32) :
    step E (l3693 L x x_38) =
    bb3693 E x_38 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t := rfl

abbrev l3695 (L : Layout) (x : Locals) (x_38 : Bits 32) : Label :=
  .g1 (.bb3695 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_38)

theorem step_l3695 (E : Env) (L : Layout) (x : Locals) (x_38 : Bits 32) :
    step E (l3695 L x x_38) =
    bb3695 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_38 := rfl

abbrev l3714 (L : Layout) (x : Locals) (x_38 : Bits 32) (i3701 : Bits 8) : Label :=
  .g1 (.bb3714 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_38 i3701)

theorem step_l3714 (E : Env) (L : Layout) (x : Locals) (x_38 : Bits 32) (i3701 : Bits 8) :
    step E (l3714 L x x_38 i3701) =
    bb3714 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_38 i3701 := rfl

abbrev l3735 (L : Layout) (x : Locals) (x_38 : Bits 32) (i3701 : Bits 8) : Label :=
  .g1 (.bb3735 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_38 i3701)

theorem step_l3735 (E : Env) (L : Layout) (x : Locals) (x_38 : Bits 32) (i3701 : Bits 8) :
    step E (l3735 L x x_38 i3701) =
    bb3735 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_38 i3701 := rfl

abbrev l3757 (L : Layout) (x : Locals) (x_38 : Bits 32) (i3701 : Bits 8) : Label :=
  .g1 (.bb3757 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_38 i3701)

theorem step_l3757 (E : Env) (L : Layout) (x : Locals) (x_38 : Bits 32) (i3701 : Bits 8) :
    step E (l3757 L x x_38 i3701) =
    bb3757 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_38 i3701 := rfl

abbrev l3765 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3765 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t)

theorem step_l3765 (E : Env) (L : Layout) (x : Locals) :
    step E (l3765 L x) =
    bb3765 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t := rfl

abbrev l3787 (L : Layout) (x : Locals) (x_2639 : Bits 32) (x_39 : Bits 32) : Label :=
  .g1 (.bb3787 x_2639 x_39 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors
      x.nGroups x.alphaSize x.t)

theorem step_l3787 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (x_39 : Bits 32) :
    step E (l3787 L x x_2639 x_39) =
    bb3787 E x_2639 x_39 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors
      x.nGroups x.alphaSize x.t := rfl

abbrev l3815 (L : Layout) (x : Locals) (x_2639 : Bits 32) (x_39 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3815 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 x_39 i3806)

theorem step_l3815 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (x_39 : Bits 32) (i3806 : Bits 32) :
    step E (l3815 L x x_2639 x_39 i3806) =
    bb3815 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 x_39 i3806 := rfl

abbrev l3832 (L : Layout) (x : Locals) (x_2639 : Bits 32) (x_39 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3832 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 x_39 i3806)

theorem step_l3832 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (x_39 : Bits 32) (i3806 : Bits 32) :
    step E (l3832 L x x_2639 x_39 i3806) =
    bb3832 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 x_39 i3806 := rfl

abbrev l3851 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3851 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3851 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3851 L x x_2639 i3806) =
    bb3851 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3855 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3855 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3855 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3855 L x x_2639 i3806) =
    bb3855 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3863 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3863 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3863 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3863 L x x_2639 i3806) =
    bb3863 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3873 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3873 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3873 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3873 L x x_2639 i3806) =
    bb3873 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3912 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3912 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3912 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3912 L x x_2639 i3806) =
    bb3912 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3925 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3925 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3925 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3925 L x x_2639 i3806) =
    bb3925 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3928 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3928 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3928 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3928 L x x_2639 i3806) =
    bb3928 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3940 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3940 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3940 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3940 L x x_2639 i3806) =
    bb3940 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3948 (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) : Label :=
  .g1 (.bb3948 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x_2639 i3806)

theorem step_l3948 (E : Env) (L : Layout) (x : Locals) (x_2639 : Bits 32) (i3806 : Bits 32) :
    step E (l3948 L x x_2639 i3806) =
    bb3948 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x_2639 i3806 := rfl

abbrev l3986 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb3986 x_40 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j)

theorem step_l3986 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l3986 L x x_40) =
    bb3986 E x_40 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j := rfl

abbrev l3988 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb3988 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l3988 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l3988 L x x_40) =
    bb3988 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4014 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb4014 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4014 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4014 L x x_40) =
    bb4014 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4028 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb4028 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4028 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4028 L x x_40) =
    bb4028 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4038 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb4038 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4038 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4038 L x x_40) =
    bb4038 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4062 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb4062 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4062 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4062 L x x_40) =
    bb4062 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4075 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g1 (.bb4075 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4075 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4075 L x x_40) =
    bb4075 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4078 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g2 (.bb4078 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4078 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4078 L x x_40) =
    bb4078 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4090 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g2 (.bb4090 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4090 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4090 L x x_40) =
    bb4090 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

abbrev l4098 (L : Layout) (x : Locals) (x_40 : Bits 32) : Label :=
  .g2 (.bb4098 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x_40)

theorem step_l4098 (E : Env) (L : Layout) (x : Locals) (x_40 : Bits 32) :
    step E (l4098 L x x_40) =
    bb4098 E L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x_40 := rfl

end Bzip2.Bridge.Fn.BZ2_decompress

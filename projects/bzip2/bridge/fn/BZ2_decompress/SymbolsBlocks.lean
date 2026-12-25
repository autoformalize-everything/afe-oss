import fn.BZ2_decompress.StateArm

/-!
# The blocks of the symbol loop (`decompress.c:379-491`)

`bN L x` is the block `bbN` of `Lifted.lean` with the C locals `x`: every block of the loop
takes the locals in an order of its own. Extra arguments are the block's temporaries. The
labels `mtf1` to `mtf6` themselves are `labelBlock L x .mtf1` and so on.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge

namespace Sym

def b2703 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2703 L.dp x.nextSym x.es x.N x.zt x.zvec x.zj x.gPerm x.gBase x.gLimit x.gMinlen x.gSel
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2707 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2707 L.dp x.nextSym x.es x.N x.zt x.zj x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zn
      x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)

def b2720 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2720 L.dp x.nextSym x.es x.N x.zt x.zvec x.zj x.gPerm x.gBase x.gLimit x.gMinlen x.gSel
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2727 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2727 L.dp x.nextSym x.es x.N x.zt x.zvec x.zj x.gPerm x.gBase x.gLimit x.gMinlen x.gSel
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2762 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2762 L.dp x.nextSym x.es x.N x.zt x.zvec x.zj x.gPerm x.gBase x.gLimit x.gMinlen x.gSel
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2768 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2768 L.dp x.nextSym x.es x.N x.zt x.zvec x.zj x.gPerm x.gBase x.gLimit x.gMinlen x.gSel
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2770 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2770 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.nblock
      x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i L.dp
      x.nextSym x.es x.N x.zt)

def b2773 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2773 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2779 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2779 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2783 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2783 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2787 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2787 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zvec x.zn
      x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)

def b2798 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2798 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2805 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2805 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2840 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2840 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2846 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2846 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2850 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2850 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2856 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2856 L.dp x.nextSym x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec
      x.zn x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2863 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2863 L.dp x.es x.N x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)

def b2871 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2871 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i L.dp x.zt)

def b2874 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2874 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2878 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2878 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2879 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2879 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i L.dp x.zt)

def b2882 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2882 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2884 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2884 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2889 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2889 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2893 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2893 x.es L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2896 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2896 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i x.es x.N)

def b2900 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2900 L.dp x.zt x.zj x.zvec x.curr x.nblock x.nblockMAX x.nextSym x.EOB x.nSelectors
      x.nGroups x.alphaSize x.t x.j x.i x.es x.N x.groupNo)

def b2922 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2922 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.groupPos x.groupNo L.dp x.zt x.zj
      x.zvec x.curr x.nblock x.nblockMAX x.nextSym x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i x.es x.N)

def b2926 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2926 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2930 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2930 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2943 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2943 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2950 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2950 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2985 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2985 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2991 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2991 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b2993 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2993 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i L.dp x.zt)

def b2996 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2996 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3002 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3002 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3006 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3006 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3010 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3010 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3021 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3021 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3028 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3028 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3063 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3063 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3069 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3069 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3073 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3073 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3079 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3079 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3086 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3086 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i)

def b3100 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3100 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i x.nextSym)

def b3122 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3122 x.es x.nblock L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i x.nextSym uc)

def b3124 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3124 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i
      x.nextSym uc x.es x.nblock)

def b3127 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3127 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i
      x.nextSym uc x.es x.nblock)

def b3137 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3137 x.es x.nblock L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i x.nextSym uc)

def b3139 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3139 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i
      x.nextSym uc x.es x.nblock)

def b3142 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3142 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i
      x.nextSym uc x.es x.nblock)

def b3151 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3151 x.es x.nblock L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i x.nextSym)

def b3152 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3152 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3155 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3155 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3158 (L : Layout) (x : Locals) (nn : Bits 32) : Label :=
  .g1 (.bb3158 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i nn)

def b3167 (L : Layout) (x : Locals) (nn : Bits 32) (pp : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3167 nn L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i pp uc)

def b3169 (L : Layout) (x : Locals) (pp : Bits 32) (uc : Bits 8) (nn : Bits 32) : Label :=
  .g1 (.bb3169 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i pp uc nn)

def b3208 (L : Layout) (x : Locals) (nn : Bits 32) (pp : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3208 nn L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i pp uc)

def b3210 (L : Layout) (x : Locals) (pp : Bits 32) (uc : Bits 8) (nn : Bits 32) : Label :=
  .g1 (.bb3210 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i pp uc nn)

def b3222 (L : Layout) (x : Locals) (pp : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3222 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i pp uc)

def b3226 (L : Layout) (x : Locals) (nn : Bits 32) : Label :=
  .g1 (.bb3226 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i nn)

def b3238 (L : Layout) (x : Locals) (pz : Bits 32) (lno : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3238 pz L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i lno uc)

def b3244 (L : Layout) (x : Locals) (lno : Bits 32) (uc : Bits 8) (pz : Bits 32) : Label :=
  .g1 (.bb3244 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i lno uc pz)

def b3254 (L : Layout) (x : Locals) (lno : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3254 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i lno uc)

def b3260 (L : Layout) (x : Locals) (lno : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3260 lno L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
      x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc)

def b3262 (L : Layout) (x : Locals) (uc : Bits 8) (lno : Bits 32) : Label :=
  .g1 (.bb3262 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc lno)

def b3287 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3287 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc)

def b3303 (L : Layout) (x : Locals) (c15 : Bits 32) (c4095 : Bits 32) (uc : Bits 8) : Label :=
  .g1 (.bb3303 c15 c4095 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors
      x.nGroups x.alphaSize x.t x.j x.i uc)

def b3306 (L : Layout) (x : Locals) (c15 : Bits 32) (c4095 : Bits 32) (uc : Bits 8) (c152 : Bits 32) : Label :=
  .g1 (.bb3306 c15 c4095 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn
      x.curr x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors
      x.nGroups x.alphaSize x.t x.j x.i uc c152)

def b3308 (L : Layout) (x : Locals) (uc : Bits 8) (c15 : Bits 32) (c152 : Bits 32) (c4095 : Bits 32) : Label :=
  .g1 (.bb3308 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc c15 c152 c4095)

def b3324 (L : Layout) (x : Locals) (uc : Bits 8) (c15 : Bits 32) (c4095 : Bits 32) : Label :=
  .g1 (.bb3324 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc c15 c4095)

def b3333 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3333 uc L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3346 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3346 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc)

def b3356 (L : Layout) (x : Locals) (uc : Bits 8) : Label :=
  .g1 (.bb3356 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i uc)

def b3366 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3366 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3369 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3369 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i x.nblock)

def b3373 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3373 L.dp x.zt x.zj x.zvec x.curr x.N x.es x.nblockMAX x.nextSym x.EOB x.nSelectors
      x.nGroups x.alphaSize x.t x.j x.i x.nblock x.groupNo)

def b3395 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3395 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.groupPos x.groupNo L.dp x.zt x.zj
      x.zvec x.curr x.N x.es x.nblockMAX x.nextSym x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i x.nblock)

def b3399 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3399 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3403 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3403 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3416 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3416 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3423 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3423 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3458 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3458 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3464 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3464 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3466 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3466 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i L.dp x.zt)

def b3469 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3469 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3475 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3475 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3479 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3479 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3483 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3483 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3494 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3494 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3501 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3501 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3536 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3536 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3542 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3542 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3546 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3546 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3552 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3552 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
      x.alphaSize x.t x.j x.i)

def b3559 (L : Layout) (x : Locals) : Label :=
  .g1 (.bb3559 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N
      x.es x.nblock x.nblockMAX x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i)

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress

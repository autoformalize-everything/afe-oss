import fn.BZ2_decompress.StateArm

/-!
# Input loops in the remaining header arms

The lifted `GET_BITS` loops implement the reads in `decompress.c:234-259` and
`decompress.c:598-609`. Each `*_bits` theorem reaches the byte or bit-taking block
when input is available, and the common exit otherwise. Each `*_needInput` theorem
relates that exit to the Oracle state for an incomplete read.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The loop of `GET_BITS` of `blkhdr6`. -/
theorem blkhdr6_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1172 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1176 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1188 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1195 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1230 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1236 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `bcrc1`. -/
theorem bcrc1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1257 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1261 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1273 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1280 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1315 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1321 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `bcrc2`. -/
theorem bcrc2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1331 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1335 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1347 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1354 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1389 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1395 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `bcrc3`. -/
theorem bcrc3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1405 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1409 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1421 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1428 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1463 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1469 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `bcrc4`. -/
theorem bcrc4_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1479 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1483 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1495 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1502 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1537 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1543 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `randbit`. -/
theorem randbit_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (.g0 (.bb1553 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1557 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1570 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1577 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1612 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1618 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `origptr1`. -/
theorem origptr1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1623 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1627 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1639 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1646 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1681 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1687 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `origptr2`. -/
theorem origptr2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1697 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1701 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1713 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1720 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1755 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1761 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `origptr3`. -/
theorem origptr3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1771 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1775 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1787 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1794 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1829 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1835 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `endhdr6`. -/
theorem endhdr6_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4412 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4416 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4428 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4435 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4470 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4476 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `ccrc1`. -/
theorem ccrc1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4485 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4489 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4501 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4508 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4543 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4549 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `ccrc2`. -/
theorem ccrc2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4559 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4563 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4575 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4582 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4617 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4623 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `ccrc3`. -/
theorem ccrc3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4633 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4637 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4649 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4656 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4691 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4697 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- The loop of `GET_BITS` of `ccrc4`. -/
theorem ccrc4_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4707 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4711 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4723 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4730 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4765 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4771 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- Run `blkhdr6` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem blkhdr6_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .blkhdr6 s) (hr : Rep L g .blkhdr6 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .blkhdr6 x s (fill { s with pc := .blkhdr6 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .blkhdr6)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .blkhdr6 } 8).bsLive then
            (.g0 (.bb1176 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .blkhdr6) =
      gbSet L.dp (pcCode .blkhdr6) (.g0 (.bb1172 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (blkhdr6_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `bcrc1` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem bcrc1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc1 s) (hr : Rep L g .bcrc1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .bcrc1 x s (fill { s with pc := .bcrc1 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc1)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .bcrc1 } 8).bsLive then
            (.g0 (.bb1261 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .bcrc1) =
      gbSet L.dp (pcCode .bcrc1) (.g0 (.bb1257 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (bcrc1_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `bcrc2` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem bcrc2_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc2 s) (hr : Rep L g .bcrc2 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .bcrc2 x s (fill { s with pc := .bcrc2 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc2)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .bcrc2 } 8).bsLive then
            (.g0 (.bb1335 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .bcrc2) =
      gbSet L.dp (pcCode .bcrc2) (.g0 (.bb1331 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (bcrc2_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `bcrc3` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem bcrc3_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc3 s) (hr : Rep L g .bcrc3 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .bcrc3 x s (fill { s with pc := .bcrc3 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc3)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .bcrc3 } 8).bsLive then
            (.g0 (.bb1409 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .bcrc3) =
      gbSet L.dp (pcCode .bcrc3) (.g0 (.bb1405 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (bcrc3_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `bcrc4` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem bcrc4_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc4 s) (hr : Rep L g .bcrc4 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .bcrc4 x s (fill { s with pc := .bcrc4 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc4)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .bcrc4 } 8).bsLive then
            (.g0 (.bb1483 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .bcrc4) =
      gbSet L.dp (pcCode .bcrc4) (.g0 (.bb1479 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (bcrc4_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `randbit` through its lifted input loop. The result is at the byte-taking
block when one bit are available, and at the common exit otherwise. -/
theorem randbit_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .randbit s) (hr : Rep L g .randbit x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .randbit x s (fill { s with pc := .randbit } 1) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .randbit)).run m =
        (Step.run (step E) fuel
          (if 1 ≤ (fill { s with pc := .randbit } 1).bsLive then
            (.g0 (.bb1557 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .randbit) =
      gbSet L.dp (pcCode .randbit) (.g0 (.bb1553 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (randbit_loop E L x) hi hr (by omega : 1 ≤ 24)



/-- Run `origptr1` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem origptr1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .origptr1 s) (hr : Rep L g .origptr1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .origptr1 x s (fill { s with pc := .origptr1 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .origptr1)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .origptr1 } 8).bsLive then
            (.g0 (.bb1627 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .origptr1) =
      gbSet L.dp (pcCode .origptr1) (.g0 (.bb1623 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (origptr1_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `origptr2` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem origptr2_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .origptr2 s) (hr : Rep L g .origptr2 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .origptr2 x s (fill { s with pc := .origptr2 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .origptr2)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .origptr2 } 8).bsLive then
            (.g0 (.bb1701 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .origptr2) =
      gbSet L.dp (pcCode .origptr2) (.g0 (.bb1697 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (origptr2_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `origptr3` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem origptr3_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .origptr3 s) (hr : Rep L g .origptr3 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .origptr3 x s (fill { s with pc := .origptr3 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .origptr3)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .origptr3 } 8).bsLive then
            (.g0 (.bb1775 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .origptr3) =
      gbSet L.dp (pcCode .origptr3) (.g0 (.bb1771 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (origptr3_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `endhdr6` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem endhdr6_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .endhdr6 s) (hr : Rep L g .endhdr6 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .endhdr6 x s (fill { s with pc := .endhdr6 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .endhdr6)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .endhdr6 } 8).bsLive then
            (.g2 (.bb4416 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .endhdr6) =
      gbSet L.dp (pcCode .endhdr6) (.g2 (.bb4412 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (endhdr6_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `ccrc1` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem ccrc1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc1 s) (hr : Rep L g .ccrc1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .ccrc1 x s (fill { s with pc := .ccrc1 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc1)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .ccrc1 } 8).bsLive then
            (.g2 (.bb4489 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .ccrc1) =
      gbSet L.dp (pcCode .ccrc1) (.g2 (.bb4485 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (ccrc1_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `ccrc2` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem ccrc2_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc2 s) (hr : Rep L g .ccrc2 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .ccrc2 x s (fill { s with pc := .ccrc2 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc2)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .ccrc2 } 8).bsLive then
            (.g2 (.bb4563 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .ccrc2) =
      gbSet L.dp (pcCode .ccrc2) (.g2 (.bb4559 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (ccrc2_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `ccrc3` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem ccrc3_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc3 s) (hr : Rep L g .ccrc3 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .ccrc3 x s (fill { s with pc := .ccrc3 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc3)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .ccrc3 } 8).bsLive then
            (.g2 (.bb4637 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .ccrc3) =
      gbSet L.dp (pcCode .ccrc3) (.g2 (.bb4633 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (ccrc3_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- Run `ccrc4` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem ccrc4_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc4 s) (hr : Rep L g .ccrc4 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .ccrc4 x s (fill { s with pc := .ccrc4 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc4)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .ccrc4 } 8).bsLive then
            (.g2 (.bb4711 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .ccrc4) =
      gbSet L.dp (pcCode .ccrc4) (.g2 (.bb4707 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (ccrc4_loop E L x) hi hr (by omega : 8 ≤ 24)



/-- If the `blkhdr6` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem blkhdr6_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .blkhdr6 s) (hr : Rep L g .blkhdr6 x s m)
    (hno : (fill { s with pc := .blkhdr6 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .blkhdr6)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .blkhdr6 L g ((armF .blkhdr6).run.run s).1 ((armF .blkhdr6).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := blkhdr6_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .blkhdr6 } 8).bsLive)]
      using run
  · have horacle : (armF .blkhdr6).run.run s =
        (.error .needInput, fill { s with pc := .blkhdr6 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .blkhdr6 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `bcrc1` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem bcrc1_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc1 s) (hr : Rep L g .bcrc1 x s m)
    (hno : (fill { s with pc := .bcrc1 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc1)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .bcrc1 L g ((armF .bcrc1).run.run s).1 ((armF .bcrc1).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := bcrc1_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc1 } 8).bsLive)]
      using run
  · have horacle : (armF .bcrc1).run.run s =
        (.error .needInput, fill { s with pc := .bcrc1 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc1 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `bcrc2` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem bcrc2_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc2 s) (hr : Rep L g .bcrc2 x s m)
    (hno : (fill { s with pc := .bcrc2 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc2)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .bcrc2 L g ((armF .bcrc2).run.run s).1 ((armF .bcrc2).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := bcrc2_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc2 } 8).bsLive)]
      using run
  · have horacle : (armF .bcrc2).run.run s =
        (.error .needInput, fill { s with pc := .bcrc2 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc2 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `bcrc3` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem bcrc3_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc3 s) (hr : Rep L g .bcrc3 x s m)
    (hno : (fill { s with pc := .bcrc3 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc3)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .bcrc3 L g ((armF .bcrc3).run.run s).1 ((armF .bcrc3).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := bcrc3_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc3 } 8).bsLive)]
      using run
  · have horacle : (armF .bcrc3).run.run s =
        (.error .needInput, fill { s with pc := .bcrc3 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc3 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `bcrc4` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem bcrc4_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .bcrc4 s) (hr : Rep L g .bcrc4 x s m)
    (hno : (fill { s with pc := .bcrc4 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .bcrc4)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .bcrc4 L g ((armF .bcrc4).run.run s).1 ((armF .bcrc4).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := bcrc4_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc4 } 8).bsLive)]
      using run
  · have horacle : (armF .bcrc4).run.run s =
        (.error .needInput, fill { s with pc := .bcrc4 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .bcrc4 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `randbit` bit is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem randbit_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .randbit s) (hr : Rep L g .randbit x s m)
    (hno : (fill { s with pc := .randbit } 1).bsLive < 1) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .randbit)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .randbit L g ((armF .randbit).run.run s).1 ((armF .randbit).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := randbit_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬1 ≤ (fill { s with pc := .randbit } 1).bsLive)]
      using run
  · have horacle : (armF .randbit).run.run s =
        (.error .needInput, fill { s with pc := .randbit } 1) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬1 ≤ (fill { s with pc := .randbit } 1).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `origptr1` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem origptr1_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .origptr1 s) (hr : Rep L g .origptr1 x s m)
    (hno : (fill { s with pc := .origptr1 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .origptr1)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .origptr1 L g ((armF .origptr1).run.run s).1 ((armF .origptr1).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := origptr1_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .origptr1 } 8).bsLive)]
      using run
  · have horacle : (armF .origptr1).run.run s =
        (.error .needInput, fill { s with pc := .origptr1 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .origptr1 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `origptr2` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem origptr2_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .origptr2 s) (hr : Rep L g .origptr2 x s m)
    (hno : (fill { s with pc := .origptr2 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .origptr2)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .origptr2 L g ((armF .origptr2).run.run s).1 ((armF .origptr2).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := origptr2_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .origptr2 } 8).bsLive)]
      using run
  · have horacle : (armF .origptr2).run.run s =
        (.error .needInput, fill { s with pc := .origptr2 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .origptr2 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `origptr3` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem origptr3_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .origptr3 s) (hr : Rep L g .origptr3 x s m)
    (hno : (fill { s with pc := .origptr3 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .origptr3)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .origptr3 L g ((armF .origptr3).run.run s).1 ((armF .origptr3).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := origptr3_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .origptr3 } 8).bsLive)]
      using run
  · have horacle : (armF .origptr3).run.run s =
        (.error .needInput, fill { s with pc := .origptr3 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .origptr3 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `endhdr6` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem endhdr6_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .endhdr6 s) (hr : Rep L g .endhdr6 x s m)
    (hno : (fill { s with pc := .endhdr6 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .endhdr6)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .endhdr6 L g ((armF .endhdr6).run.run s).1 ((armF .endhdr6).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := endhdr6_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .endhdr6 } 8).bsLive)]
      using run
  · have horacle : (armF .endhdr6).run.run s =
        (.error .needInput, fill { s with pc := .endhdr6 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .endhdr6 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `ccrc1` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem ccrc1_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc1 s) (hr : Rep L g .ccrc1 x s m)
    (hno : (fill { s with pc := .ccrc1 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc1)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .ccrc1 L g ((armF .ccrc1).run.run s).1 ((armF .ccrc1).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := ccrc1_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc1 } 8).bsLive)]
      using run
  · have horacle : (armF .ccrc1).run.run s =
        (.error .needInput, fill { s with pc := .ccrc1 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc1 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `ccrc2` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem ccrc2_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc2 s) (hr : Rep L g .ccrc2 x s m)
    (hno : (fill { s with pc := .ccrc2 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc2)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .ccrc2 L g ((armF .ccrc2).run.run s).1 ((armF .ccrc2).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := ccrc2_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc2 } 8).bsLive)]
      using run
  · have horacle : (armF .ccrc2).run.run s =
        (.error .needInput, fill { s with pc := .ccrc2 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc2 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `ccrc3` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem ccrc3_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc3 s) (hr : Rep L g .ccrc3 x s m)
    (hno : (fill { s with pc := .ccrc3 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc3)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .ccrc3 L g ((armF .ccrc3).run.run s).1 ((armF .ccrc3).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := ccrc3_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc3 } 8).bsLive)]
      using run
  · have horacle : (armF .ccrc3).run.run s =
        (.error .needInput, fill { s with pc := .ccrc3 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc3 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



/-- If the `ccrc4` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem ccrc4_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .ccrc4 s) (hr : Rep L g .ccrc4 x s m)
    (hno : (fill { s with pc := .ccrc4 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .ccrc4)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .ccrc4 L g ((armF .ccrc4).run.run s).1 ((armF .ccrc4).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := ccrc4_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc4 } 8).bsLive)]
      using run
  · have horacle : (armF .ccrc4).run.run s =
        (.error .needInput, fill { s with pc := .ccrc4 } 8) := by
      simp [armF, arm, expect, blockCrcByte, origPtrByte, combinedCrcByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .ccrc4 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf



end Bzip2.Bridge.Fn.BZ2_decompress

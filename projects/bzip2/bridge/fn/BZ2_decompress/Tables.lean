import fn.BZ2_decompress.StateArm

/-!
The `GET_BITS` refill loops for the mapping bit, the selector fields and the code lengths
(`decompress.c:276-331`). Each refill proof runs from a resumed label to the bit-taking block,
or to the need-input exit. The mapping2 and selector3 taking proofs consume their bit and reach
the branch that follows it. The rest of each arm starts at those branches.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (fill)

private def selector3Head (L : Layout) (x : Locals) : Label :=
  (.g0 (.bb2203 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize x.j x.i))

private def selector3Take (L : Layout) (x : Locals) : Label :=
  (.g0 (.bb2207 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize x.j x.i))

private def selector3Check (L : Layout) (x : Locals) : Label :=
  (.g0 (.bb2219 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize x.j x.i))

private def selector3Refill (L : Layout) (x : Locals) : Label :=
  (.g0 (.bb2226 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize x.j x.i))

private def selector3Hi (L : Layout) (x : Locals) : Label :=
  (.g0 (.bb2261 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize x.j x.i))

private def selector3Latch (L : Layout) (x : Locals) : Label :=
  (.g0 (.bb2267 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize x.j x.i))

/-- The lifted refill loop for a bit of the selector's unary digit. -/
theorem selector3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (selector3Head L x) (selector3Take L x) (selector3Check L x)
      (selector3Refill L x) (selector3Hi L x) (selector3Latch L x)
      (exitBlock L x 0) := by
  constructor <;> rfl

/-- State storage at the resumed selector3 label leads to its GET_BITS loop. -/
theorem selector3_set (E : Env) (L : Layout) (x : Locals) :
    step E (labelBlock L x .selector3) =
      gbSet L.dp (pcCode .selector3) (selector3Head L x) := rfl

/-- The selector3 input step either fills one bit or exits for more input,
preserving the state relation and the scratch frame. -/
theorem selector3_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hinv : Inv .selector3 s)
    (hrep : Rep L g .selector3 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .selector3 x s (fill { s with pc := .selector3 } 1) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .selector3)).run m =
        (Step.run (step E) fuel
          (if 1 ≤ (fill { s with pc := .selector3 } 1).bsLive then
            selector3Take L x else exitBlock L x 0)).run m' := by
  exact label_bits (selector3_set E L x) (selector3_loop E L x) hinv hrep (by omega)

private def selector3Tail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) := do
  let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (0 : BitVec 32))
  if (← c.branch) then
    pure (.jump (.g0 (.bb2277 L.dp L.pp x.t x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
      x.alphaSize x.j x.i)))
  else
    pure (.jump (.g0 (.bb2272 L.dp L.pp x.t x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
      x.alphaSize x.j x.i)))

/-- The lifted `selector3` taking block consumes the unary bit and branches to
its zero or one continuation (`decompress.c:294-297`). -/
theorem selector3_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (selector3Take L x)).run m' =
        (selector3Tail L x (Bits.ofBitVec (gbValue f 1).toBitVec)).run m'' := by
  have hstep : step E (selector3Take L x) =
      gbTake L.dp (BitVec.ofNat 32 1) 1 (selector3Tail L x) := rfl
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
      (selector3Tail L x) f m' hf.core hf.reader hf.inv.bsLive hbits
      (by omega) (by decide)
  exact ⟨m'', hframe, hcore, hreader, by rw [hstep, hrun]⟩

private def selector1Head (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2057 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.alphaSize x.j x.i)

private def selector1Take (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2061 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.alphaSize x.j x.i)

private def selector1Check (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2072 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.alphaSize x.j x.i)

private def selector1Refill (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2079 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.alphaSize x.j x.i)

private def selector1Hi (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2114 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.alphaSize x.j x.i)

private def selector1Latch (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2120 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.alphaSize x.j x.i)

/-- The lifted refill loop for the 3-bit selector1 input. -/
theorem selector1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 3)
      (selector1Head L x) (selector1Take L x) (selector1Check L x)
      (selector1Refill L x) (selector1Hi L x) (selector1Latch L x)
      (exitBlock L x 0) := by
  constructor <;> rfl

/-- The resumed selector1 label records its state before reading bits. -/
theorem selector1_set (E : Env) (L : Layout) (x : Locals) :
    step E (labelBlock L x .selector1) =
      gbSet L.dp (pcCode .selector1) (selector1Head L x) := rfl

/-- The selector1 input step fills 3 bits or exits for more input. -/
theorem selector1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hinv : Inv .selector1 s)
    (hrep : Rep L g .selector1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .selector1 x s (fill { s with pc := .selector1 } 3) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .selector1)).run m =
        (Step.run (step E) fuel
          (if 3 ≤ (fill { s with pc := .selector1 } 3).bsLive then
            selector1Take L x else exitBlock L x 0)).run m' := by
  exact label_bits (selector1_set E L x) (selector1_loop E L x) hinv hrep (by omega)

private def selector2Head (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2129 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize x.j x.i)

private def selector2Take (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2133 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize x.j x.i)

private def selector2Check (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2144 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize x.j x.i)

private def selector2Refill (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2151 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize x.j x.i)

private def selector2Hi (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2186 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize x.j x.i)

private def selector2Latch (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2192 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups x.alphaSize x.j x.i)

/-- The lifted refill loop for the 15-bit selector2 input. -/
theorem selector2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 15)
      (selector2Head L x) (selector2Take L x) (selector2Check L x)
      (selector2Refill L x) (selector2Hi L x) (selector2Latch L x)
      (exitBlock L x 0) := by
  constructor <;> rfl

/-- The resumed selector2 label records its state before reading bits. -/
theorem selector2_set (E : Env) (L : Layout) (x : Locals) :
    step E (labelBlock L x .selector2) =
      gbSet L.dp (pcCode .selector2) (selector2Head L x) := rfl

/-- The selector2 input step fills 15 bits or exits for more input. -/
theorem selector2_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hinv : Inv .selector2 s)
    (hrep : Rep L g .selector2 x s m) :
    ∃ k, k ≤ 13 ∧ ∃ m',
      Filled L g .selector2 x s (fill { s with pc := .selector2 } 15) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .selector2)).run m =
        (Step.run (step E) fuel
          (if 15 ≤ (fill { s with pc := .selector2 } 15).bsLive then
            selector2Take L x else exitBlock L x 0)).run m' := by
  exact label_bits (selector2_set E L x) (selector2_loop E L x) hinv hrep (by omega)

/-- Once three selector bits have been taken, the lifted code checks that the group
count is between two and six (`decompress.c:287-288`). -/
private def selector1Tail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) := do
  let low := Bits.slt v (Bits.ofBitVec (2 : BitVec 32))
  let high := Bits.slt (Bits.ofBitVec (6 : BitVec 32)) v
  if (← (low ||| high).branch) then
    pure (.jump (.g2 (.bb4782 x.gPerm x.gBase x.gLimit
      (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi x.zj)
      (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr)
      (Bits.phi x.N) (Bits.phi x.es) (Bits.phi x.nblock)
      (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
      (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
      (Bits.phi x.nSelectors) (Bits.phi v) (Bits.phi x.alphaSize)
      (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i)
      (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)))
  else
    pure (.jump (.g0 (.bb2127 (Bits.phi v) (Bits.phi x.alphaSize)
      (Bits.phi x.j) (Bits.phi x.i) L.dp L.pp x.t x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
      x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm)))

/-- The `selector1` taking block consumes three bits and checks the group count. -/
theorem selector1_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .selector1 x s f m m') (hbits : 3 ≤ f.bsLive) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 3) m'' ∧ Reader L g (gbDrop f 3) m'' ∧
      (step E (selector1Take L x)).run m' =
        (selector1Tail L x (Bits.ofBitVec (gbValue f 3).toBitVec)).run m'' := by
  have hstep : step E (selector1Take L x) =
      gbTake L.dp (BitVec.ofNat 32 3) 7 (selector1Tail L x) := rfl
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    gbTake_run (L := L) (g := g) (nn := 3) (mask := 7)
      (selector1Tail L x) f m' hf.core hf.reader hf.inv.bsLive hbits
      (by omega) (by decide)
  exact ⟨m'', hframe, hcore, hreader, by rw [hstep, hrun]⟩

private def selector2Tail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) := do
  if (← (Bits.slt v (Bits.ofBitVec (1 : BitVec 32))).branch) then
    pure (.jump (.g2 (.bb4782 x.gPerm x.gBase x.gLimit
      (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi x.zj)
      (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr)
      (Bits.phi x.N) (Bits.phi x.es) (Bits.phi x.nblock)
      (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
      (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
      (Bits.phi v) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
      (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i)
      (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)))
  else
    pure (.jump (.g0 (.bb2197 (Bits.phi v) (Bits.phi x.nGroups)
      (Bits.phi x.alphaSize) (Bits.phi x.j) (Bits.ofBitVec (0 : BitVec 32))
      L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
      x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)))

/-- The `selector2` taking block consumes fifteen bits and rejects zero selectors
(`decompress.c:289-290`). -/
theorem selector2_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .selector2 x s f m m') (hbits : 15 ≤ f.bsLive) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 15) m'' ∧ Reader L g (gbDrop f 15) m'' ∧
      (step E (selector2Take L x)).run m' =
        (selector2Tail L x (Bits.ofBitVec (gbValue f 15).toBitVec)).run m'' := by
  have hstep : step E (selector2Take L x) =
      gbTake L.dp (BitVec.ofNat 32 15) 32767 (selector2Tail L x) := rfl
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    gbTake_run (L := L) (g := g) (nn := 15) (mask := 32767)
      (selector2Tail L x) f m' hf.core hf.reader hf.inv.bsLive hbits
      (by omega) (by decide)
  exact ⟨m'', hframe, hcore, hreader, by rw [hstep, hrun]⟩


private def mapping2Head (L : Layout) (x : Locals) : Label :=
  .g0 (.bb1965 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm x.j x.i)

private def mapping2Take (L : Layout) (x : Locals) : Label :=
  .g0 (.bb1969 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm x.j x.i)

private def mapping2Check (L : Layout) (x : Locals) : Label :=
  .g0 (.bb1981 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm x.j x.i)

private def mapping2Refill (L : Layout) (x : Locals) : Label :=
  .g0 (.bb1988 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm x.j x.i)

private def mapping2Hi (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2023 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm x.j x.i)

private def mapping2Latch (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2029 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
    x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm x.j x.i)

/-- The lifted refill loop for the 1-bit mapping2 input. -/
theorem mapping2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (mapping2Head L x) (mapping2Take L x) (mapping2Check L x)
      (mapping2Refill L x) (mapping2Hi L x) (mapping2Latch L x)
      (exitBlock L x 0) := by
  constructor <;> rfl

/-- The resumed mapping2 label records its state before reading bits. -/
theorem mapping2_set (E : Env) (L : Layout) (x : Locals) :
    step E (labelBlock L x .mapping2) =
      gbSet L.dp (pcCode .mapping2) (mapping2Head L x) := rfl

/-- The mapping2 input step fills 1 bits or exits for more input. -/
theorem mapping2_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hinv : Inv .mapping2 s)
    (hrep : Rep L g .mapping2 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .mapping2 x s (fill { s with pc := .mapping2 } 1) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .mapping2)).run m =
        (Step.run (step E) fuel
          (if 1 ≤ (fill { s with pc := .mapping2 } 1).bsLive then
            mapping2Take L x else exitBlock L x 0)).run m' := by
  exact label_bits (mapping2_set E L x) (mapping2_loop E L x) hinv hrep (by omega)

private def mapping2Tail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) := do
  let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (1 : BitVec 32))
  if (← c.branch) then
    pure (.jump (.g0 (.bb2033 L.dp L.pp x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm x.j x.i)))
  else
    pure (.jump (.g0 (.bb2040 L.dp L.pp x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm x.j x.i)))

/-- The lifted `mapping2` taking block consumes the mapping bit and branches
according to whether it marks this byte as used (`decompress.c:279-280`). -/
theorem mapping2_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .mapping2 x s f m m') (hbits : 1 ≤ f.bsLive) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (mapping2Take L x)).run m' =
        (mapping2Tail L x (Bits.ofBitVec (gbValue f 1).toBitVec)).run m'' := by
  have hstep : step E (mapping2Take L x) =
      gbTake L.dp (BitVec.ofNat 32 1) 1 (mapping2Tail L x) := rfl
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
      (mapping2Tail L x) f m' hf.core hf.reader hf.inv.bsLive hbits
      (by omega) (by decide)
  exact ⟨m'', hframe, hcore, hreader, by rw [hstep, hrun]⟩

private def coding1Head (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2335 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding1Take (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2339 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups x.alphaSize
    x.t x.j)

private def coding1Check (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2350 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding1Refill (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2357 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding1Hi (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2392 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding1Latch (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2398 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

/-- The lifted refill loop for the 5-bit coding1 input. -/
theorem coding1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 5)
      (coding1Head L x) (coding1Take L x) (coding1Check L x)
      (coding1Refill L x) (coding1Hi L x) (coding1Latch L x)
      (exitBlock L x 0) := by
  constructor <;> rfl

/-- The resumed coding1 label records its state before reading bits. -/
theorem coding1_set (E : Env) (L : Layout) (x : Locals) :
    step E (labelBlock L x .coding1) =
      gbSet L.dp (pcCode .coding1) (coding1Head L x) := rfl

/-- The coding1 input step fills 5 bits or exits for more input. -/
theorem coding1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hinv : Inv .coding1 s)
    (hrep : Rep L g .coding1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .coding1 x s (fill { s with pc := .coding1 } 5) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .coding1)).run m =
        (Step.run (step E) fuel
          (if 5 ≤ (fill { s with pc := .coding1 } 5).bsLive then
            coding1Take L x else exitBlock L x 0)).run m' := by
  exact label_bits (coding1_set E L x) (coding1_loop E L x) hinv hrep (by omega)

private def coding1Tail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) :=
  pure (.jump (.g1 (.bb2400 v x.nSelectors x.nGroups x.alphaSize x.t
    x.j (0 : BitVec 32) L.dp x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm)))

/-- The lifted `coding1` taking block consumes the first five-bit code length
and enters the loop over symbols (`decompress.c:323-325`). -/
theorem coding1_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .coding1 x s f m m') (hbits : 5 ≤ f.bsLive) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 5) m'' ∧ Reader L g (gbDrop f 5) m'' ∧
      (step E (coding1Take L x)).run m' =
        (coding1Tail L x (Bits.ofBitVec (gbValue f 5).toBitVec)).run m'' := by
  have hstep : step E (coding1Take L x) =
      gbTake L.dp (BitVec.ofNat 32 5) 31 (coding1Tail L x) := rfl
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    gbTake_run (L := L) (g := g) (nn := 5) (mask := 31)
      (coding1Tail L x) f m' hf.core hf.reader hf.inv.bsLive hbits
      (by omega) (by decide)
  exact ⟨m'', hframe, hcore, hreader, by rw [hstep, hrun]⟩

private def coding3Head (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2483 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding3Take (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2487 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding3Check (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2499 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding3Refill (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2506 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding3Hi (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2541 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

private def coding3Latch (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2547 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
    x.es x.N x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
    x.alphaSize x.t x.j x.i)

/-- The lifted refill loop for the 1-bit coding3 input. -/
theorem coding3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (coding3Head L x) (coding3Take L x) (coding3Check L x)
      (coding3Refill L x) (coding3Hi L x) (coding3Latch L x)
      (exitBlock L x 0) := by
  constructor <;> rfl

/-- The resumed coding3 label records its state before reading bits. -/
theorem coding3_set (E : Env) (L : Layout) (x : Locals) :
    step E (labelBlock L x .coding3) =
      gbSet L.dp (pcCode .coding3) (coding3Head L x) := rfl

/-- The coding3 input step fills 1 bits or exits for more input. -/
theorem coding3_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hinv : Inv .coding3 s)
    (hrep : Rep L g .coding3 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .coding3 x s (fill { s with pc := .coding3 } 1) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .coding3)).run m =
        (Step.run (step E) fuel
          (if 1 ≤ (fill { s with pc := .coding3 } 1).bsLive then
            coding3Take L x else exitBlock L x 0)).run m' := by
  exact label_bits (coding3_set E L x) (coding3_loop E L x) hinv hrep (by omega)

private def coding3Tail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) := do
  let zero := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (0 : BitVec 32))
  let up ← add true false x.curr (Bits.ofBitVec (1 : BitVec 32))
  let down ← add true false x.curr (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
  let curr ← Bits.select zero up down
  pure (.jump (.g1 (.bb2403 (Bits.phi curr) (Bits.phi x.nSelectors)
    (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.t)
    (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)))

/-- The lifted `coding3` taking block consumes the adjustment bit and chooses
the next code length (`decompress.c:329-330`). -/
theorem coding3_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (coding3Take L x)).run m' =
        (coding3Tail L x (Bits.ofBitVec (gbValue f 1).toBitVec)).run m'' := by
  have hstep : step E (coding3Take L x) =
      gbTake L.dp (BitVec.ofNat 32 1) 1 (coding3Tail L x) := rfl
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
      (coding3Tail L x) f m' hf.core hf.reader hf.inv.bsLive hbits
      (by omega) (by decide)
  exact ⟨m'', hframe, hcore, hreader, by rw [hstep, hrun]⟩

/-- A zero unary digit ends the selector's move-to-front index
(`decompress.c:294-295`). -/
theorem selector3_tail_zero (L : Layout) (x : Locals) (m : Mem) :
    (selector3Tail L x (Bits.ofBitVec (0 : BitVec 32))).run m =
      .ok (.jump (.g0 (.bb2277 L.dp L.pp x.t x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
        x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
        x.alphaSize x.j x.i)), m) := by
  rfl

/-- A one unary digit continues the selector index (`decompress.c:294-297`). -/
theorem selector3_tail_one (L : Layout) (x : Locals) (m : Mem) :
    (selector3Tail L x (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (.jump (.g0 (.bb2272 L.dp L.pp x.t x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
        x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
        x.alphaSize x.j x.i)), m) := by
  rfl

/-- A zero mapping bit skips the write to `inUse[i * 16 + j]`
(`decompress.c:279-280`). -/
theorem mapping2_tail_zero (L : Layout) (x : Locals) (m : Mem) :
    (mapping2Tail L x (Bits.ofBitVec (0 : BitVec 32))).run m =
      .ok (.jump (.g0 (.bb2040 L.dp L.pp x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i)), m) := by
  rfl

/-- A one mapping bit enters the write to `inUse[i * 16 + j]`
(`decompress.c:279-280`). -/
theorem mapping2_tail_one (L : Layout) (x : Locals) (m : Mem) :
    (mapping2Tail L x (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (.jump (.g0 (.bb2033 L.dp L.pp x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i)), m) := by
  rfl

/-- Taking a zero mapping bit reaches the loop continuation without changing `inUse`.
The bit-buffer write is accounted for by the returned frame (`decompress.c:279-280`). -/
theorem mapping2_take_zero (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .mapping2 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32)) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (mapping2Take L x)).run m' =
        .ok (.jump (.g0 (.bb2040 L.dp L.pp x.t x.alphaSize x.nGroups
          x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
          x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm x.j x.i)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    mapping2_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hzero, mapping2_tail_zero] at hrun
  exact hrun

/-- Taking a one mapping bit reaches the `inUse` write, with the bit-buffer
write accounted for by the returned frame (`decompress.c:279-280`). -/
theorem mapping2_take_one (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .mapping2 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32)) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (mapping2Take L x)).run m' =
        .ok (.jump (.g0 (.bb2033 L.dp L.pp x.t x.alphaSize x.nGroups
          x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
          x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm x.j x.i)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    mapping2_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hone, mapping2_tail_one] at hrun
  exact hrun

/-- A zero unary digit ends the selector index. The returned frame accounts for
the bit-buffer write (`decompress.c:294-295`). -/
theorem selector3_take_zero (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32)) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (selector3Take L x)).run m' =
        .ok (.jump (.g0 (.bb2277 L.dp L.pp x.t x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
          x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
          x.alphaSize x.j x.i)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector3_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hzero, selector3_tail_zero] at hrun
  exact hrun

/-- A one unary digit enters the selector index increment and bounds check
(`decompress.c:294-297`). -/
theorem selector3_take_one (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32)) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (selector3Take L x)).run m' =
        .ok (.jump (.g0 (.bb2272 L.dp L.pp x.t x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
          x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
          x.alphaSize x.j x.i)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector3_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hone, selector3_tail_one] at hrun
  exact hrun

/-- A valid three-bit group count passes the lifted range check and enters the
selector-count read (`decompress.c:287-289`). -/
theorem selector1_tail_valid (L : Layout) (x : Locals) (m : Mem) (n : Nat)
    (hn : 2 ≤ n ∧ n ≤ 6) :
    (selector1Tail L x (Bits.ofBitVec (BitVec.ofNat 32 n))).run m =
      .ok (.jump (.g0 (.bb2127 (Bits.ofBitVec (BitVec.ofNat 32 n))
        (Bits.phi x.alphaSize) (Bits.phi x.j) (Bits.phi x.i) L.dp L.pp x.t
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
        x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm)), m) := by
  obtain ⟨hlo, hhi⟩ := hn
  interval_cases n <;> rfl

/-- After consuming a valid group count, the lifted take block enters the
selector-count read with the updated bit-buffer and no other writes. -/
theorem selector1_take_valid (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (n : Nat)
    (hf : Filled L g .selector1 x s f m m') (hbits : 3 ≤ f.bsLive)
    (hv : (gbValue f 3).toBitVec = BitVec.ofNat 32 n)
    (hn : 2 ≤ n ∧ n ≤ 6) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 3) m'' ∧ Reader L g (gbDrop f 3) m'' ∧
      (step E (selector1Take L x)).run m' =
        .ok (.jump (.g0 (.bb2127 (Bits.ofBitVec (BitVec.ofNat 32 n))
          (Bits.phi x.alphaSize) (Bits.phi x.j) (Bits.phi x.i) L.dp L.pp x.t
          x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
          x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
          x.gBase x.gPerm)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector1_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hv, selector1_tail_valid L x m'' n hn] at hrun
  exact hrun

/-- A positive selector count passes the lifted zero-count check and starts
reading the unary selector digits (`decompress.c:289-294`). -/
theorem selector2_tail_positive (L : Layout) (x : Locals) (m : Mem) (n : Nat)
    (hpos : 0 < n) (h15 : n < 2 ^ 15) :
    (selector2Tail L x (Bits.ofBitVec (BitVec.ofNat 32 n))).run m =
      .ok (.jump (.g0 (.bb2197 (Bits.ofBitVec (BitVec.ofNat 32 n))
        (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.j)
        (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.t x.EOB x.groupNo
        x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m) := by
  unfold selector2Tail
  rw [Bits.slt_ofBitVec, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 n 1 (by omega) (by omega)]
  have hnonzero : decide (n < 1) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  simp only [hnonzero, run_bind, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure]
  rfl

/-- Consuming a positive selector count enters the selector loop, with the
reader's bit-buffer write accounted for by the frame. -/
theorem selector2_take_positive (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (n : Nat)
    (hf : Filled L g .selector2 x s f m m') (hbits : 15 ≤ f.bsLive)
    (hv : (gbValue f 15).toBitVec = BitVec.ofNat 32 n)
    (hpos : 0 < n) (h15 : n < 2 ^ 15) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 15) m'' ∧ Reader L g (gbDrop f 15) m'' ∧
      (step E (selector2Take L x)).run m' =
        .ok (.jump (.g0 (.bb2197 (Bits.ofBitVec (BitVec.ofNat 32 n))
          (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.j)
          (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.t x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt
          x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector2_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hv, selector2_tail_positive L x m'' n hpos h15] at hrun
  exact hrun

/-- A zero selector count goes to the data-error exit (`decompress.c:289-290`). -/
theorem selector2_tail_zero (L : Layout) (x : Locals) (m : Mem) :
    (selector2Tail L x (Bits.ofBitVec (BitVec.ofNat 32 0))).run m =
      .ok (.jump (.g2 (.bb4782 x.gPerm x.gBase x.gLimit
        (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi x.zj)
        (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr)
        (Bits.phi x.N) (Bits.phi x.es) (Bits.phi x.nblock)
        (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
        (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
        (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 0))) (Bits.phi x.nGroups)
        (Bits.phi x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i)
        (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)), m) := by
  rfl

/-- Consuming a zero selector count reaches the data-error block with its
bit-buffer write accounted for by the frame. -/
theorem selector2_take_zero (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem)
    (hf : Filled L g .selector2 x s f m m') (hbits : 15 ≤ f.bsLive)
    (hv : (gbValue f 15).toBitVec = BitVec.ofNat 32 0) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 15) m'' ∧ Reader L g (gbDrop f 15) m'' ∧
      (step E (selector2Take L x)).run m' =
        .ok (.jump (.g2 (.bb4782 x.gPerm x.gBase x.gLimit
          (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi x.zj)
          (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr)
          (Bits.phi x.N) (Bits.phi x.es) (Bits.phi x.nblock)
          (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
          (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
          (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 0))) (Bits.phi x.nGroups)
          (Bits.phi x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i)
          (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector2_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hv, selector2_tail_zero L x m''] at hrun
  exact hrun

/-- The other three-bit group counts take the data-error exit
(`decompress.c:287-288`). -/
theorem selector1_tail_invalid (L : Layout) (x : Locals) (m : Mem) (n : Nat)
    (h3 : n < 8) (hbad : n < 2 ∨ 6 < n) :
    (selector1Tail L x (Bits.ofBitVec (BitVec.ofNat 32 n))).run m =
      .ok (.jump (.g2 (.bb4782 x.gPerm x.gBase x.gLimit
        (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi x.zj)
        (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr)
        (Bits.phi x.N) (Bits.phi x.es) (Bits.phi x.nblock)
        (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
        (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
        (Bits.phi x.nSelectors) (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 n)))
        (Bits.phi x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i)
        (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)), m) := by
  interval_cases n <;> first | omega | rfl

/-- Consuming an invalid three-bit group count reaches the data-error block,
with the bit-buffer update accounted for by the frame (`decompress.c:287-288`). -/
theorem selector1_take_invalid (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (n : Nat)
    (hf : Filled L g .selector1 x s f m m') (hbits : 3 ≤ f.bsLive)
    (hv : (gbValue f 3).toBitVec = BitVec.ofNat 32 n)
    (h3 : n < 8) (hbad : n < 2 ∨ 6 < n) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 3) m'' ∧ Reader L g (gbDrop f 3) m'' ∧
      (step E (selector1Take L x)).run m' =
        .ok (.jump (.g2 (.bb4782 x.gPerm x.gBase x.gLimit
          (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi x.zj)
          (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr)
          (Bits.phi x.N) (Bits.phi x.es) (Bits.phi x.nblock)
          (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
          (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
          (Bits.phi x.nSelectors) (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 n)))
          (Bits.phi x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i)
          (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector1_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hv, selector1_tail_invalid L x m'' n h3 hbad] at hrun
  exact hrun

/-! ## The selector unary-index bounds check -/

private def selector3Increment (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2272 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i)

private def selector3Continue (L : Layout) (x : Locals) (j : Nat) : Label :=
  .g0 (.bb2200 (Bits.phi x.nSelectors) (Bits.phi x.nGroups)
    (Bits.phi x.alphaSize) (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 j)))
    (Bits.phi x.i) L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

private def selector3Error (L : Layout) (x : Locals) (j : Nat) : Label :=
  .g2 (.bb4782 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen)
    (Bits.phi x.gSel) (Bits.phi x.zj) (Bits.phi x.zvec)
    (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.N) (Bits.phi x.es)
    (Bits.phi x.nblock) (Bits.phi x.nblockMAX) (Bits.phi x.nextSym)
    (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB)
    (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
    (Bits.phi x.t) (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 j)))
    (Bits.phi x.i) (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)

/-- One more unary `1` advances the selector index while it remains below the group count
(`decompress.c:294-297`). -/
theorem selector3_increment_valid (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (j ng : Nat) (hj : x.j = Bits.ofBitVec (BitVec.ofNat 32 j))
    (hg : x.nGroups = Bits.ofBitVec (BitVec.ofNat 32 ng))
    (hbound : j + 1 < ng) (hgroups : ng ≤ 6) :
    (step E (selector3Increment L x)).run m =
      .ok (.jump (selector3Continue L x (j + 1)), m) := by
  have a0 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 j))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (j + 1)), m) := by
    rw [run_add_nsw (by
      rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
      exact sadd_small j 1 (by omega) (by omega)), BitVec.ofNat_add]
    rfl
  change (bb2272 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i).run m = _
  unfold bb2272
  rw [hj, hg]
  simp only [run_bind, a0, Bits.sle_ofBitVec,
    Fn.BZ2_hbCreateDecodeTables.sle_ofNat32 ng (j + 1) (by omega) (by omega),
    show decide (ng ≤ j + 1) = false by simp [show ¬ ng ≤ j + 1 by omega],
    Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  simp only [selector3Continue, hg]

/-- One more unary `1` reaches the group count and takes the data-error exit
(`decompress.c:294-297`). -/
theorem selector3_increment_invalid (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (j ng : Nat) (hj : x.j = Bits.ofBitVec (BitVec.ofNat 32 j))
    (hg : x.nGroups = Bits.ofBitVec (BitVec.ofNat 32 ng))
    (hbound : ng ≤ j + 1) (hjmax : j < 6) (hgroups : ng ≤ 6) :
    (step E (selector3Increment L x)).run m =
      .ok (.jump (selector3Error L x (j + 1)), m) := by
  have a0 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 j))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (j + 1)), m) := by
    rw [run_add_nsw (by
      rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
      exact sadd_small j 1 (by omega) (by omega)), BitVec.ofNat_add]
    rfl
  change (bb2272 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i).run m = _
  unfold bb2272
  rw [hj, hg]
  simp only [run_bind, a0, Bits.sle_ofBitVec,
    Fn.BZ2_hbCreateDecodeTables.sle_ofNat32 ng (j + 1) (by omega) (by omega),
    show decide (ng ≤ j + 1) = true by simp [hbound],
    Bits.run_branch, ↓reduceIte, run_pure]
  simp only [selector3Error, hg]

/-! ## Selector storage bound -/

private def selector3StoreCheck (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2277 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i)

private def selector3Store (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2279 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i)

private def selector3Skip (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2285 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i)

/-- A selector index below the storage cap enters the `selectorMtf` write
(`decompress.c:301-302`). -/
theorem selector3_store_in_range (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (i : Nat) (hi : x.i = Bits.ofBitVec (BitVec.ofNat 32 i))
    (hbound : i < 18002) :
    (step E (selector3StoreCheck L x)).run m =
      .ok (.jump (selector3Store L x), m) := by
  change (bb2277 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i).run m = _
  unfold bb2277
  rw [hi]
  simp only [Bits.slt_ofBitVec,
    show (18002 : BitVec 32) = BitVec.ofNat 32 18002 from rfl,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 i 18002 (by omega) (by omega),
    show decide (i < 18002) = true by simp [hbound],
    run_bind, Bits.run_branch, ↓reduceIte, run_pure]
  simp only [selector3Store, hi]

/-- Excess selectors are ignored after their unary digit is parsed
(`decompress.c:298-303`). -/
theorem selector3_store_out_of_range (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (i : Nat) (hi : x.i = Bits.ofBitVec (BitVec.ofNat 32 i))
    (hbound : 18002 ≤ i) (hmax : i < 2 ^ 15) :
    (step E (selector3StoreCheck L x)).run m =
      .ok (.jump (selector3Skip L x), m) := by
  change (bb2277 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i).run m = _
  unfold bb2277
  rw [hi]
  simp only [Bits.slt_ofBitVec,
    show (18002 : BitVec 32) = BitVec.ofNat 32 18002 from rfl,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 i 18002 (by omega) (by omega),
    show decide (i < 18002) = false by simp [show ¬ i < 18002 by omega],
    run_bind, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  simp only [selector3Skip, hi]

private def selector3Next (L : Layout) (x : Locals) (i : Nat) : Label :=
  .g0 (.bb2197 (Bits.phi x.nSelectors) (Bits.phi x.nGroups)
    (Bits.phi x.alphaSize) (Bits.phi x.j)
    (Bits.phi (Bits.ofBitVec (BitVec.ofNat 32 i))) L.dp L.pp x.t x.EOB
    x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

/-- After a selector digit, the lifted loop advances to the next selector,
including when its index exceeds the storage cap (`decompress.c:290-304`). -/
theorem selector3_skip_next (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (i : Nat) (hi : x.i = Bits.ofBitVec (BitVec.ofNat 32 i))
    (hmax : i < 2 ^ 15) :
    (step E (selector3Skip L x)).run m =
      .ok (.jump (selector3Next L x (i + 1)), m) := by
  have a0 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 i))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (i + 1)), m) := by
    rw [run_add_nsw (by
      rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
      exact sadd_small i 1 (by omega) (by omega)), BitVec.ofNat_add]
    rfl
  change (bb2285 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
    x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
    x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
    x.alphaSize x.j x.i).run m = _
  unfold bb2285
  rw [hi]
  simp only [run_bind, a0, run_pure]
  rfl

/-- A completed unary digit beyond the selector storage cap consumes its bit and
advances the selector loop without writing `selectorMtf` (`decompress.c:298-304`). -/
theorem selector3_excess_zero (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (i : Nat)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32))
    (hi : x.i = Bits.ofBitVec (BitVec.ofNat 32 i))
    (hcap : 18002 ≤ i) (hmax : i < 2 ^ 15) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 3) (selector3Take L x)).run m' =
        (Step.run (step E) fuel (selector3Next L x (i + 1))).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    selector3_take_zero E L g x s f m m' hf hbits hzero
  change (step E (selector3Take L x)).run m' =
    .ok (.jump (selector3StoreCheck L x), m'') at htake
  have hstore := selector3_store_out_of_range E L x m'' i hi hcap hmax
  have hskip := selector3_skip_next E L x m'' i hi hmax
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 3) (selector3Take L x)).run m'
        = (Step.run (step E) (fuel + 2) (selector3StoreCheck L x)).run m'' := by
          rw [show fuel + 3 = (fuel + 2) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) (fuel + 1) (selector3Skip L x)).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, hstore]
    _ = (Step.run (step E) fuel (selector3Next L x (i + 1))).run m'' := by
          rw [run_step_succ, hskip]

/-- A unary one below the group count continues the selector digit at the next
index (`decompress.c:294-297`). The input bit is consumed before the bounds check. -/
theorem selector3_one_continue (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (j ng : Nat)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hj : x.j = Bits.ofBitVec (BitVec.ofNat 32 j))
    (hg : x.nGroups = Bits.ofBitVec (BitVec.ofNat 32 ng))
    (hbound : j + 1 < ng) (hgroups : ng ≤ 6) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (selector3Take L x)).run m' =
        (Step.run (step E) fuel (selector3Continue L x (j + 1))).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    selector3_take_one E L g x s f m m' hf hbits hone
  change (step E (selector3Take L x)).run m' =
    .ok (.jump (selector3Increment L x), m'') at htake
  have hinc := selector3_increment_valid E L x m'' j ng hj hg hbound hgroups
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 2) (selector3Take L x)).run m'
        = (Step.run (step E) (fuel + 1) (selector3Increment L x)).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) fuel (selector3Continue L x (j + 1))).run m'' := by
          rw [run_step_succ, hinc]

/-- A unary one that reaches the group count takes the data-error path
(`decompress.c:294-297`). -/
theorem selector3_one_invalid (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (j ng : Nat)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hj : x.j = Bits.ofBitVec (BitVec.ofNat 32 j))
    (hg : x.nGroups = Bits.ofBitVec (BitVec.ofNat 32 ng))
    (hbound : ng ≤ j + 1) (hjmax : j < 6) (hgroups : ng ≤ 6) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (selector3Take L x)).run m' =
        (Step.run (step E) fuel (selector3Error L x (j + 1))).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    selector3_take_one E L g x s f m m' hf hbits hone
  change (step E (selector3Take L x)).run m' =
    .ok (.jump (selector3Increment L x), m'') at htake
  have hinc := selector3_increment_invalid E L x m'' j ng hj hg hbound hjmax hgroups
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 2) (selector3Take L x)).run m'
        = (Step.run (step E) (fuel + 1) (selector3Increment L x)).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) fuel (selector3Error L x (j + 1))).run m'' := by
          rw [run_step_succ, hinc]

/-! ## Coding-length adjustment -/

private abbrev tabN32 (c : Nat) : Bits 32 :=
  Bits.ofBitVec (BitVec.ofNat 32 c)

/-- The first code-length read enters the symbol loop when another symbol remains
(`decompress.c:323-325`). -/
theorem coding1_symbol_in_range (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (i a : Nat) (hi : x.i = tabN32 i)
    (ha : x.alphaSize = tabN32 a) (hbound : i < a) (haMax : a < 2 ^ 31) :
    (step E (.g1 (.bb2400 x.curr x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm))).run m =
      .ok (.jump (.g1 (.bb2403 (Bits.phi x.curr) (Bits.phi x.nSelectors)
        (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.t)
        (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m) := by
  change (bb2400 E x.curr x.nSelectors x.nGroups x.alphaSize x.t
    x.j x.i L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
    x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm).run m = _
  unfold bb2400
  rw [hi, ha]
  simp only [tabN32, Bits.slt_ofBitVec,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 i a (by omega) haMax,
    show decide (i < a) = true by simp [hbound],
    run_bind, Bits.run_branch, ↓reduceIte, run_pure]

/-- When every symbol in the group has a length, the lifted loop enters the
group-completion blocks (`decompress.c:323-333`). -/
theorem coding1_symbols_done (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (i a : Nat) (hi : x.i = tabN32 i)
    (ha : x.alphaSize = tabN32 a) (hbound : a ≤ i)
    (hiMax : i < 2 ^ 31) :
    (step E (.g1 (.bb2400 x.curr x.nSelectors x.nGroups x.alphaSize x.t
      x.j x.i L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm))).run m =
      .ok (.jump (.g1 (.bb2566 L.dp x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr
        x.nSelectors x.nGroups x.alphaSize x.t x.j x.i)), m) := by
  change (bb2400 E x.curr x.nSelectors x.nGroups x.alphaSize x.t
    x.j x.i L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
    x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm).run m = _
  unfold bb2400
  rw [hi, ha]
  simp only [tabN32, Bits.slt_ofBitVec,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 i a hiMax (by omega),
    show decide (i < a) = false by simp [show ¬ i < a by omega],
    run_bind, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-! ## Code-length validity before the coding2 bit -/

private theorem codingLength_orBranch (m : Mem) (a b : Bool) :
    ((Bits.ofBool a ||| Bits.ofBool b).branch).run m =
      .ok (a || b, m) := by
  cases a <;> cases b <;> rfl

private def codingLengthCheck (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2403 (Bits.phi x.curr) (Bits.phi x.nSelectors)
    (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.t)
    (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

private def codingLengthValid (L : Layout) (x : Locals) : Label :=
  .g1 (.bb2409 (Bits.phi x.curr) (Bits.phi x.nSelectors)
    (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.t)
    (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

private def codingLengthError (L : Layout) (x : Locals) : Label :=
  .g2 (.bb4782 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen)
    (Bits.phi x.gSel) (Bits.phi x.zj) (Bits.phi x.zvec)
    (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.N)
    (Bits.phi x.es) (Bits.phi x.nblock) (Bits.phi x.nblockMAX)
    (Bits.phi x.nextSym) (Bits.phi x.groupPos) (Bits.phi x.groupNo)
    (Bits.phi x.EOB) (Bits.phi x.nSelectors) (Bits.phi x.nGroups)
    (Bits.phi x.alphaSize) (Bits.phi x.t) (Bits.phi x.j)
    (Bits.phi x.i) (Bits.ofBitVec (BitVec.ofInt 32 (-4))) L.dp x.zt)

/-- A code length in `1..20` enters the coding2 input arm
(`decompress.c:323-325`). -/
theorem codingLength_valid (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (c : Nat) (hc : x.curr = tabN32 c)
    (hlo : 1 ≤ c) (hhi : c ≤ 20) :
    (step E (codingLengthCheck L x)).run m =
      .ok (.jump (codingLengthValid L x), m) := by
  change (bb2403 E x.curr x.nSelectors x.nGroups x.alphaSize x.t
    x.j x.i L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
    x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm).run m = _
  unfold bb2403
  rw [hc]
  simp only [tabN32, Bits.slt_ofBitVec,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    show (20 : BitVec 32) = BitVec.ofNat 32 20 from rfl,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 c 1 (by omega) (by omega),
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 20 c (by omega) (by omega),
    show decide (c < 1) = false by simp [show ¬ c < 1 by omega],
    show decide (20 < c) = false by simp [show ¬ 20 < c by omega],
    run_bind, codingLength_orBranch,
    Bool.false_eq_true, ↓reduceIte, run_pure]
  simp [codingLengthValid, hc, tabN32, run_pure]
  rfl

/-- An invalid code length takes the data-error exit before reading its bit
(`decompress.c:323-325`). -/
theorem codingLength_invalid (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (c : Nat) (hc : x.curr = tabN32 c)
    (hbad : c < 1 ∨ 20 < c) (hhi : c < 32) :
    (step E (codingLengthCheck L x)).run m =
      .ok (.jump (codingLengthError L x), m) := by
  change (bb2403 E x.curr x.nSelectors x.nGroups x.alphaSize x.t
    x.j x.i L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
    x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm).run m = _
  unfold bb2403
  rw [hc]
  simp only [tabN32, Bits.slt_ofBitVec,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    show (20 : BitVec 32) = BitVec.ofNat 32 20 from rfl,
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 c 1 (by omega) (by omega),
    Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 20 c (by omega) (by omega),
    run_bind, codingLength_orBranch,
    show (decide (c < 1) || decide (20 < c)) = true by
      cases hbad with
      | inl h => simp [h]
      | inr h => simp [h],
    ↓reduceIte, run_pure]
  simp only [codingLengthError, hc, tabN32]

/-- A zero adjustment bit increments the current code length.  The opposite
arithmetic is evaluated by the lifted block too, so both operations must be
defined (`decompress.c:327-331`). -/
theorem coding3_tail_zero (L : Layout) (x : Locals) (m : Mem) (c : Nat)
    (hc : x.curr = tabN32 c) (hlo : 0 < c) (hhi : c ≤ 20) :
    (coding3Tail L x (tabN32 0)).run m =
      .ok (.jump (.g1 (.bb2403 (Bits.phi (tabN32 (c + 1)))
        (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
        (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo
        x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
        x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m) := by
  have hu : (add true false (tabN32 c) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (tabN32 (c + 1), m) := by
    rw [run_add_nsw (by
      rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
      exact sadd_small c 1 (by omega) (by omega))]
    simp only [tabN32, BitVec.ofNat_add]
    rfl
  have hd : (add true false (tabN32 c)
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (tabN32 (c - 1), m) := by
    have e : BitVec.ofNat 32 c + BitVec.ofInt 32 (-1) =
        BitVec.ofNat 32 (c - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel, BitVec.ofNat_add,
        show BitVec.ofInt 32 (-1) = -(BitVec.ofNat 32 1) by decide,
        BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]
    rw [run_add_nsw (by
      intro h
      have h1 : (BitVec.ofNat 32 c).toInt = c :=
        Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 c (by omega)
      have h2 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
      simp only [BitVec.saddOverflow, h1, h2, Bool.or_eq_true,
        decide_eq_true_eq] at h
      omega), e]
  unfold coding3Tail
  rw [hc]
  simp only [run_bind, hu, hd, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec,
    Bits.run_select, run_pure]
  rfl

/-- A zero adjustment bit advances the lifted coding3 block to the next
length check with `curr + 1` (`decompress.c:327-331`). -/
theorem coding3_take_zero (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (c : Nat)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32))
    (hc : x.curr = tabN32 c) (hlo : 0 < c) (hhi : c ≤ 20) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (coding3Take L x)).run m' =
        .ok (.jump (.g1 (.bb2403 (Bits.phi (tabN32 (c + 1)))
          (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
          (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
          x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    coding3_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hzero] at hrun
  rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl] at hrun
  rw [coding3_tail_zero L x m'' c hc hlo hhi] at hrun
  exact hrun

/-- A one adjustment bit decrements the current length.  Both arithmetic
operations remain defined before the select (`decompress.c:327-331`). -/
theorem coding3_tail_one (L : Layout) (x : Locals) (m : Mem) (c : Nat)
    (hc : x.curr = tabN32 c) (hlo : 0 < c) (hhi : c ≤ 20) :
    (coding3Tail L x (tabN32 1)).run m =
      .ok (.jump (.g1 (.bb2403 (Bits.phi (tabN32 (c - 1)))
        (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
        (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo
        x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
        x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m) := by
  have hu : (add true false (tabN32 c) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (tabN32 (c + 1), m) := by
    rw [run_add_nsw (by
      rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
      exact sadd_small c 1 (by omega) (by omega))]
    simp only [tabN32, BitVec.ofNat_add]
    rfl
  have hd : (add true false (tabN32 c)
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (tabN32 (c - 1), m) := by
    have e : BitVec.ofNat 32 c + BitVec.ofInt 32 (-1) =
        BitVec.ofNat 32 (c - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel, BitVec.ofNat_add,
        show BitVec.ofInt 32 (-1) = -(BitVec.ofNat 32 1) by decide,
        BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]
    rw [run_add_nsw (by
      intro h
      have h1 : (BitVec.ofNat 32 c).toInt = c :=
        Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 c (by omega)
      have h2 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
      simp only [BitVec.saddOverflow, h1, h2, Bool.or_eq_true,
        decide_eq_true_eq] at h
      omega), e]
  unfold coding3Tail
  rw [hc]
  simp only [run_bind, hu, hd, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec,
    Bits.run_select, run_pure]
  rfl

/-- A one adjustment bit advances the lifted coding3 block with `curr - 1`
(`decompress.c:327-331`). -/
theorem coding3_take_one (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s f : PState) (m m' : Mem) (c : Nat)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hc : x.curr = tabN32 c) (hlo : 0 < c) (hhi : c ≤ 20) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      (step E (coding3Take L x)).run m' =
        .ok (.jump (.g1 (.bb2403 (Bits.phi (tabN32 (c - 1)))
          (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
          (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
          x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m'') := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    coding3_take E L g x s f m m' hf hbits
  refine ⟨m'', hframe, hcore, hreader, ?_⟩
  rw [hone] at hrun
  rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl] at hrun
  rw [coding3_tail_one L x m'' c hc hlo hhi] at hrun
  exact hrun

/-- A valid five-bit initial length enters the first symbol's coding2 input arm,
after the symbol-count and length checks (`decompress.c:321-325`). -/
theorem coding1_first_length_valid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (c a : Nat)
    (hf : Filled L g .coding1 x s f m m') (hbits : 5 ≤ f.bsLive)
    (hv : (gbValue f 5).toBitVec = BitVec.ofNat 32 c)
    (ha : x.alphaSize = tabN32 a) (haPos : 0 < a)
    (haMax : a < 2 ^ 31) (hcLo : 1 ≤ c) (hcHi : c ≤ 20) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 5) m'' ∧ Reader L g (gbDrop f 5) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 3) (coding1Take L x)).run m' =
        (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 c, i := tabN32 0 })).run m'' := by
  let y : Locals := { x with curr := tabN32 c, i := tabN32 0 }
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    coding1_take E L g x s f m m' hf hbits
  have hfirst : (step E (.g1 (.bb2400 y.curr y.nSelectors y.nGroups
      y.alphaSize y.t y.j y.i L.dp y.EOB y.groupNo y.groupPos
      y.nextSym y.nblockMAX y.nblock y.es y.N y.zt y.zn y.zvec
      y.zj y.gSel y.gMinlen y.gLimit y.gBase y.gPerm))).run m'' =
      .ok (.jump (codingLengthCheck L y), m'') := by
    simpa only [codingLengthCheck, y] using
      coding1_symbol_in_range E L y m'' 0 a rfl ha (by omega) haMax
  have hvalid := codingLength_valid E L y m'' c rfl hcLo hcHi
  rw [hv] at htake
  change (step E (coding1Take L x)).run m' =
    .ok (.jump (.g1 (.bb2400 y.curr y.nSelectors y.nGroups
      y.alphaSize y.t y.j y.i L.dp y.EOB y.groupNo y.groupPos
      y.nextSym y.nblockMAX y.nblock y.es y.N y.zt y.zn y.zvec
      y.zj y.gSel y.gMinlen y.gLimit y.gBase y.gPerm)), m'') at htake
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 3) (coding1Take L x)).run m'
        = (Step.run (step E) (fuel + 2)
            (.g1 (.bb2400 y.curr y.nSelectors y.nGroups y.alphaSize y.t
              y.j y.i L.dp y.EOB y.groupNo y.groupPos y.nextSym y.nblockMAX
              y.nblock y.es y.N y.zt y.zn y.zvec y.zj y.gSel y.gMinlen
              y.gLimit y.gBase y.gPerm))).run m'' := by
          rw [show fuel + 3 = (fuel + 2) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) (fuel + 1) (codingLengthCheck L y)).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, hfirst]
    _ = (Step.run (step E) fuel (codingLengthValid L y)).run m'' := by
          rw [run_step_succ, hvalid]

/-- An initial length outside `1..20` reaches the data-error block before
reading a coding2 bit (`decompress.c:321-325`). -/
theorem coding1_first_length_invalid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (c a : Nat)
    (hf : Filled L g .coding1 x s f m m') (hbits : 5 ≤ f.bsLive)
    (hv : (gbValue f 5).toBitVec = BitVec.ofNat 32 c)
    (ha : x.alphaSize = tabN32 a) (haPos : 0 < a)
    (haMax : a < 2 ^ 31) (hbad : c < 1 ∨ 20 < c) (hcMax : c < 32) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 5) m'' ∧ Reader L g (gbDrop f 5) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 3) (coding1Take L x)).run m' =
        (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 c, i := tabN32 0 })).run m'' := by
  let y : Locals := { x with curr := tabN32 c, i := tabN32 0 }
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    coding1_take E L g x s f m m' hf hbits
  have hfirst : (step E (.g1 (.bb2400 y.curr y.nSelectors y.nGroups
      y.alphaSize y.t y.j y.i L.dp y.EOB y.groupNo y.groupPos
      y.nextSym y.nblockMAX y.nblock y.es y.N y.zt y.zn y.zvec
      y.zj y.gSel y.gMinlen y.gLimit y.gBase y.gPerm))).run m'' =
      .ok (.jump (codingLengthCheck L y), m'') := by
    simpa only [codingLengthCheck, y] using
      coding1_symbol_in_range E L y m'' 0 a rfl ha (by omega) haMax
  have herror := codingLength_invalid E L y m'' c rfl hbad hcMax
  rw [hv] at htake
  change (step E (coding1Take L x)).run m' =
    .ok (.jump (.g1 (.bb2400 y.curr y.nSelectors y.nGroups
      y.alphaSize y.t y.j y.i L.dp y.EOB y.groupNo y.groupPos
      y.nextSym y.nblockMAX y.nblock y.es y.N y.zt y.zn y.zvec
      y.zj y.gSel y.gMinlen y.gLimit y.gBase y.gPerm)), m'') at htake
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 3) (coding1Take L x)).run m'
        = (Step.run (step E) (fuel + 2)
            (.g1 (.bb2400 y.curr y.nSelectors y.nGroups y.alphaSize y.t
              y.j y.i L.dp y.EOB y.groupNo y.groupPos y.nextSym y.nblockMAX
              y.nblock y.es y.N y.zt y.zn y.zvec y.zj y.gSel y.gMinlen
              y.gLimit y.gBase y.gPerm))).run m'' := by
          rw [show fuel + 3 = (fuel + 2) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) (fuel + 1) (codingLengthCheck L y)).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, hfirst]
    _ = (Step.run (step E) fuel (codingLengthError L y)).run m'' := by
          rw [run_step_succ, herror]

/-- A zero adjustment bit increments a length below 20 and passes the next
length check (`decompress.c:327-331`). -/
theorem coding3_increment_valid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (c : Nat)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32))
    (hc : x.curr = tabN32 c) (hlo : 0 < c) (hhi : c < 20) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' =
        (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c + 1) })).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    coding3_take_zero E L g x s f m m' c hf hbits hzero hc hlo (by omega)
  change (step E (coding3Take L x)).run m' =
    .ok (.jump (codingLengthCheck L { x with curr := tabN32 (c + 1) }), m'') at htake
  have hvalid := codingLength_valid E L { x with curr := tabN32 (c + 1) }
    m'' (c + 1) rfl (by omega) (by omega)
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 2) (coding3Take L x)).run m'
        = (Step.run (step E) (fuel + 1)
            (codingLengthCheck L { x with curr := tabN32 (c + 1) })).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c + 1) })).run m'' := by
          rw [run_step_succ, hvalid]

/-- Incrementing length 20 reaches the lifted data-error check
(`decompress.c:327-331`). -/
theorem coding3_increment_invalid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32))
    (hc : x.curr = tabN32 20) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' =
        (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 21 })).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    coding3_take_zero E L g x s f m m' 20 hf hbits hzero hc (by omega) (by omega)
  change (step E (coding3Take L x)).run m' =
    .ok (.jump (codingLengthCheck L { x with curr := tabN32 21 }), m'') at htake
  have herror := codingLength_invalid E L { x with curr := tabN32 21 }
    m'' 21 rfl (by omega) (by omega)
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 2) (coding3Take L x)).run m'
        = (Step.run (step E) (fuel + 1)
            (codingLengthCheck L { x with curr := tabN32 21 })).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 21 })).run m'' := by
          rw [run_step_succ, herror]

/-- A one adjustment bit decrements a length above one and passes the next
length check (`decompress.c:327-331`). -/
theorem coding3_decrement_valid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (c : Nat)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hc : x.curr = tabN32 c) (hlo : 1 < c) (hhi : c ≤ 20) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' =
        (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c - 1) })).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    coding3_take_one E L g x s f m m' c hf hbits hone hc (by omega) hhi
  change (step E (coding3Take L x)).run m' =
    .ok (.jump (codingLengthCheck L { x with curr := tabN32 (c - 1) }), m'') at htake
  have hvalid := codingLength_valid E L { x with curr := tabN32 (c - 1) }
    m'' (c - 1) rfl (by omega) (by omega)
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 2) (coding3Take L x)).run m'
        = (Step.run (step E) (fuel + 1)
            (codingLengthCheck L { x with curr := tabN32 (c - 1) })).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c - 1) })).run m'' := by
          rw [run_step_succ, hvalid]

/-- Decrementing length one reaches the lifted data-error check
(`decompress.c:327-331`). -/
theorem coding3_decrement_invalid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem)
    (hf : Filled L g .coding3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hc : x.curr = tabN32 1) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' =
        (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 0 })).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, htake⟩ :=
    coding3_take_one E L g x s f m m' 1 hf hbits hone hc (by omega) (by omega)
  change (step E (coding3Take L x)).run m' =
    .ok (.jump (codingLengthCheck L { x with curr := tabN32 0 }), m'') at htake
  have herror := codingLength_invalid E L { x with curr := tabN32 0 }
    m'' 0 rfl (by omega) (by omega)
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 2) (coding3Take L x)).run m'
        = (Step.run (step E) (fuel + 1)
            (codingLengthCheck L { x with curr := tabN32 0 })).run m'' := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, htake]
    _ = (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 0 })).run m'' := by
          rw [run_step_succ, herror]

/-! ## Selector unary-loop back edge -/

/-- The selector's unary loop header passes its updated digit index to the
resumed selector3 block (`decompress.c:294-297`). -/
theorem selector3_continue_reenters (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (j : Nat) :
    (step E (selector3Continue L x j)).run m =
      .ok (.jump (labelBlock L { x with j := tabN32 j } .selector3), m) := by
  rfl

/-- A unary one below the group count consumes its bit, increments the digit,
and returns to the selector3 input label (`decompress.c:294-297`). -/
theorem selector3_one_reenters (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (j ng : Nat)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hj : x.j = tabN32 j) (hg : x.nGroups = tabN32 ng)
    (hbound : j + 1 < ng) (hgroups : ng ≤ 6) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 3) (selector3Take L x)).run m' =
        (Step.run (step E) fuel
          (labelBlock L { x with j := tabN32 (j + 1) } .selector3)).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector3_one_continue E L g x s f m m' j ng hf hbits hone hj hg hbound hgroups
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 3) (selector3Take L x)).run m'
        = (Step.run (step E) (fuel + 1)
            (selector3Continue L x (j + 1))).run m'' := by
          rw [show fuel + 3 = (fuel + 1) + 2 by omega, hrun]
    _ = (Step.run (step E) fuel
          (labelBlock L { x with j := tabN32 (j + 1) } .selector3)).run m'' := by
          rw [run_step_succ, selector3_continue_reenters]

/-- With another selector to read, the outer selector loop clears the unary
digit and enters selector3 for the next selector (`decompress.c:290-304`). -/
theorem selector3_next_reenters (E : Env) (L : Layout) (x : Locals)
    (m : Mem) (i ns : Nat) (hns : x.nSelectors = tabN32 ns)
    (hi : i < ns) (hmax : ns < 2 ^ 15) :
    ∀ fuel, (Step.run (step E) (fuel + 2) (selector3Next L x i)).run m =
      (Step.run (step E) fuel
        (labelBlock L { x with i := tabN32 i, j := tabN32 0 } .selector3)).run m := by
  have hnext : (step E (selector3Next L x i)).run m =
      .ok (.jump (selector3Continue L { x with i := tabN32 i } 0), m) := by
    change (bb2197 E x.nSelectors x.nGroups x.alphaSize x.j
      (tabN32 i) L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
      x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m = _
    unfold bb2197
    rw [hns]
    simp only [tabN32, Bits.slt_ofBitVec,
      Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 i ns (by omega) (by omega),
      show decide (i < ns) = true by simp [hi],
      run_bind, Bits.run_branch, ↓reduceIte, run_pure]
    rfl
  intro fuel
  calc
    (Step.run (step E) (fuel + 2) (selector3Next L x i)).run m
        = (Step.run (step E) (fuel + 1)
            (selector3Continue L { x with i := tabN32 i } 0)).run m := by
          rw [show fuel + 2 = (fuel + 1) + 1 by omega,
            run_step_succ, hnext]
    _ = (Step.run (step E) fuel
          (labelBlock L { x with i := tabN32 i, j := tabN32 0 } .selector3)).run m := by
          rw [run_step_succ, selector3_continue_reenters]

/-- An excess selector is parsed without a store, then the next selector
begins with a cleared unary digit (`decompress.c:298-304`). -/
theorem selector3_excess_zero_reenters (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (i ns : Nat)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hzero : (gbValue f 1).toBitVec = (0 : BitVec 32))
    (hindex : x.i = tabN32 i) (hcap : 18002 ≤ i)
    (hns : x.nSelectors = tabN32 ns) (hnext : i + 1 < ns)
    (hmax : ns < 2 ^ 15) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 5) (selector3Take L x)).run m' =
        (Step.run (step E) fuel
          (labelBlock L { x with i := tabN32 (i + 1), j := tabN32 0 }
            .selector3)).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector3_excess_zero E L g x s f m m' i hf hbits hzero
      hindex hcap (by omega)
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + 5) (selector3Take L x)).run m'
        = (Step.run (step E) (fuel + 2)
            (selector3Next L x (i + 1))).run m'' := by
          rw [show fuel + 5 = (fuel + 2) + 3 by omega, hrun]
    _ = (Step.run (step E) fuel
          (labelBlock L { x with i := tabN32 (i + 1), j := tabN32 0 }
            .selector3)).run m'' :=
          selector3_next_reenters E L x m'' (i + 1) ns hns hnext hmax fuel

/-- A unary selector digit that reaches the group count takes the common
data-error exit, with the incremented digit passed to the save-state block
(`decompress.c:294-297`, `decompress.c:619-646`). -/
theorem selector3_one_data_error (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s f : PState) (m m' : Mem) (j ng : Nat)
    (hf : Filled L g .selector3 x s f m m') (hbits : 1 ≤ f.bsLive)
    (hone : (gbValue f 1).toBitVec = (1 : BitVec 32))
    (hj : x.j = tabN32 j) (hg : x.nGroups = tabN32 ng)
    (hbound : ng ≤ j + 1) (hjmax : j < 6) (hgroups : ng ≤ 6) :
    ∃ m'', Frame (GbW L) m' m'' ∧
      Core L g (gbDrop f 1) m'' ∧ Reader L g (gbDrop f 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (selector3Take L x)).run m' =
        (Step.run (step E) fuel
          (exitBlock L { x with j := tabN32 (j + 1) } (retCode .dataError))).run m'' := by
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector3_one_invalid E L g x s f m m' j ng
      hf hbits hone hj hg hbound hjmax hgroups
  refine ⟨m'', hframe, hcore, hreader, fun fuel => ?_⟩
  simpa only [selector3Error, exitBlock, retCode, tabN32, Bits.phi] using hrun fuel

/-- From the resumed selector3 label, a unary `1` that reaches `nGroups`
fills and consumes its bit, then enters the data-error exit
(`decompress.c:294-297`). -/
theorem selector3_label_one_data_error (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem) (j ng : Nat)
    (hinv : Inv .selector3 s) (hrep : Rep L g .selector3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .selector3 } 1).bsLive)
    (hone : (gbValue (fill { s with pc := .selector3 } 1) 1).toBitVec =
      (1 : BitVec 32))
    (hj : x.j = tabN32 j) (hg : x.nGroups = tabN32 ng)
    (hbound : ng ≤ j + 1) (hjmax : j < 6) (hgroups : ng ≤ 6) :
    ∃ k, k ≤ 10 ∧ ∃ m' m'',
      Filled L g .selector3 x s (fill { s with pc := .selector3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .selector3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .selector3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .selector3)).run m =
        (Step.run (step E) fuel
          (exitBlock L { x with j := tabN32 (j + 1) }
            (retCode .dataError))).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    selector3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, herror⟩ :=
    selector3_one_data_error E L g x s
      (fill { s with pc := .selector3 } 1) m m' j ng
      hf hbits hone hj hg hbound hjmax hgroups
  refine ⟨k + 2, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .selector3)).run m
        = (Step.run (step E) (fuel + 2) (selector3Take L x)).run m' := by
          rw [show fuel + (k + 2) = (fuel + 2) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (exitBlock L { x with j := tabN32 (j + 1) }
            (retCode .dataError))).run m'' := herror fuel

/-- A valid unary one, starting at the resumed selector label, advances the
digit and returns to that label for the next bit (`decompress.c:294-297`). -/
theorem selector3_label_one_reenters (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem) (j ng : Nat)
    (hinv : Inv .selector3 s) (hrep : Rep L g .selector3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .selector3 } 1).bsLive)
    (hone : (gbValue (fill { s with pc := .selector3 } 1) 1).toBitVec =
      (1 : BitVec 32))
    (hj : x.j = tabN32 j) (hg : x.nGroups = tabN32 ng)
    (hbound : j + 1 < ng) (hgroups : ng ≤ 6) :
    ∃ k, k ≤ 11 ∧ ∃ m' m'',
      Filled L g .selector3 x s (fill { s with pc := .selector3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .selector3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .selector3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .selector3)).run m =
        (Step.run (step E) fuel
          (labelBlock L { x with j := tabN32 (j + 1) } .selector3)).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    selector3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, hnext⟩ :=
    selector3_one_reenters E L g x s
      (fill { s with pc := .selector3 } 1) m m' j ng
      hf hbits hone hj hg hbound hgroups
  refine ⟨k + 3, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 3))
        (labelBlock L x .selector3)).run m
        = (Step.run (step E) (fuel + 3) (selector3Take L x)).run m' := by
          rw [show fuel + (k + 3) = (fuel + 3) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (labelBlock L { x with j := tabN32 (j + 1) } .selector3)).run m'' :=
          hnext fuel

/-- An excess selector's terminating zero, starting at the resumed label,
skips its store and enters the next selector (`decompress.c:298-304`). -/
theorem selector3_label_excess_zero_reenters (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem) (i ns : Nat)
    (hinv : Inv .selector3 s) (hrep : Rep L g .selector3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .selector3 } 1).bsLive)
    (hzero : (gbValue (fill { s with pc := .selector3 } 1) 1).toBitVec =
      (0 : BitVec 32))
    (hindex : x.i = tabN32 i) (hcap : 18002 ≤ i)
    (hns : x.nSelectors = tabN32 ns) (hnext : i + 1 < ns)
    (hmax : ns < 2 ^ 15) :
    ∃ k, k ≤ 13 ∧ ∃ m' m'',
      Filled L g .selector3 x s (fill { s with pc := .selector3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .selector3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .selector3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .selector3)).run m =
        (Step.run (step E) fuel
          (labelBlock L { x with i := tabN32 (i + 1), j := tabN32 0 }
            .selector3)).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    selector3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    selector3_excess_zero_reenters E L g x s
      (fill { s with pc := .selector3 } 1) m m' i ns
      hf hbits hzero hindex hcap hns hnext hmax
  refine ⟨k + 5, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 5))
        (labelBlock L x .selector3)).run m
        = (Step.run (step E) (fuel + 5) (selector3Take L x)).run m' := by
          rw [show fuel + (k + 5) = (fuel + 5) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (labelBlock L { x with i := tabN32 (i + 1), j := tabN32 0 }
            .selector3)).run m'' := hrun fuel

/-- A zero adjustment bit at length twenty reaches the invalid length check,
starting at the resumed coding3 label (`decompress.c:327-331`). -/
theorem coding3_label_increment_invalid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem)
    (hinv : Inv .coding3 s) (hrep : Rep L g .coding3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .coding3 } 1).bsLive)
    (hzero : (gbValue (fill { s with pc := .coding3 } 1) 1).toBitVec =
      (0 : BitVec 32))
    (hc : x.curr = tabN32 20) :
    ∃ k, k ≤ 10 ∧ ∃ m' m'',
      Filled L g .coding3 x s (fill { s with pc := .coding3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .coding3)).run m =
        (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 21 })).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    coding3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    coding3_increment_invalid E L g x s
      (fill { s with pc := .coding3 } 1) m m' hf hbits hzero hc
  refine ⟨k + 2, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .coding3)).run m
        = (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' := by
          rw [show fuel + (k + 2) = (fuel + 2) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 21 })).run m'' := hrun fuel

/-- A zero adjustment bit at a length below twenty returns to the valid
length check, starting at the resumed coding3 label (`decompress.c:327-331`). -/
theorem coding3_label_increment_valid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem) (c : Nat)
    (hinv : Inv .coding3 s) (hrep : Rep L g .coding3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .coding3 } 1).bsLive)
    (hzero : (gbValue (fill { s with pc := .coding3 } 1) 1).toBitVec =
      (0 : BitVec 32))
    (hc : x.curr = tabN32 c) (hlo : 1 ≤ c) (hhi : c < 20) :
    ∃ k, k ≤ 10 ∧ ∃ m' m'',
      Filled L g .coding3 x s (fill { s with pc := .coding3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .coding3)).run m =
        (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c + 1) })).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    coding3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    coding3_increment_valid E L g x s
      (fill { s with pc := .coding3 } 1) m m' c hf hbits hzero hc hlo hhi
  refine ⟨k + 2, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .coding3)).run m
        = (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' := by
          rw [show fuel + (k + 2) = (fuel + 2) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c + 1) })).run m'' := hrun fuel

/-- A one adjustment bit at length one returns to the invalid length check,
starting at the resumed coding3 label (`decompress.c:327-331`). -/
theorem coding3_label_decrement_invalid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem)
    (hinv : Inv .coding3 s) (hrep : Rep L g .coding3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .coding3 } 1).bsLive)
    (hone : (gbValue (fill { s with pc := .coding3 } 1) 1).toBitVec =
      (1 : BitVec 32))
    (hc : x.curr = tabN32 1) :
    ∃ k, k ≤ 10 ∧ ∃ m' m'',
      Filled L g .coding3 x s (fill { s with pc := .coding3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .coding3)).run m =
        (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 0 })).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    coding3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    coding3_decrement_invalid E L g x s
      (fill { s with pc := .coding3 } 1) m m' hf hbits hone hc
  refine ⟨k + 2, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .coding3)).run m
        = (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' := by
          rw [show fuel + (k + 2) = (fuel + 2) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (codingLengthError L { x with curr := tabN32 0 })).run m'' := hrun fuel

/-- A one adjustment bit at a length above one returns to the valid length
check, starting at the resumed coding3 label (`decompress.c:327-331`). -/
theorem coding3_label_decrement_valid (E : Env) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem) (c : Nat)
    (hinv : Inv .coding3 s) (hrep : Rep L g .coding3 x s m)
    (hbits : 1 ≤ (fill { s with pc := .coding3 } 1).bsLive)
    (hone : (gbValue (fill { s with pc := .coding3 } 1) 1).toBitVec =
      (1 : BitVec 32))
    (hc : x.curr = tabN32 c) (hlo : 1 < c) (hhi : c ≤ 20) :
    ∃ k, k ≤ 10 ∧ ∃ m' m'',
      Filled L g .coding3 x s (fill { s with pc := .coding3 } 1) m m' ∧
      Frame (GbW L) m' m'' ∧
      Core L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      Reader L g (gbDrop (fill { s with pc := .coding3 } 1) 1) m'' ∧
      ∀ fuel, (Step.run (step E) (fuel + k)
        (labelBlock L x .coding3)).run m =
        (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c - 1) })).run m'' := by
  obtain ⟨k, hk, m', hf, hfill⟩ :=
    coding3_bits E L g x s m hinv hrep
  obtain ⟨m'', hframe, hcore, hreader, hrun⟩ :=
    coding3_decrement_valid E L g x s
      (fill { s with pc := .coding3 } 1) m m' c hf hbits hone hc hlo hhi
  refine ⟨k + 2, by omega, m', m'', hf, hframe, hcore, hreader,
    fun fuel => ?_⟩
  calc
    (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .coding3)).run m
        = (Step.run (step E) (fuel + 2) (coding3Take L x)).run m' := by
          rw [show fuel + (k + 2) = (fuel + 2) + k by omega, hfill]
          simp only [ite_eq_left hbits]
    _ = (Step.run (step E) fuel
          (codingLengthValid L { x with curr := tabN32 (c - 1) })).run m'' := hrun fuel

end Bzip2.Bridge.Fn.BZ2_decompress

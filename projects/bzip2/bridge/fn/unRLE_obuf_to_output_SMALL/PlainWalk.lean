import fn.unRLE_obuf_to_output_SMALL.PlainBlocks

/-!
# `unRLE_obuf_to_output_SMALL`: the plain branch, the steps of the walk

* `pnext`: `Walk.next` of a block that is not randomised.
* `pwalk_bb609`, ...: each `BZ_GET_SMALL; s->nblock_used++;` (`bzlib.c:784-800`) is one block,
  the Oracle's `Walk.next`.
* `pgrp_bb609`, `pgrp_bb669`, `pgrp_bb729`: with the tests that follow (`bzlib.c:785-796`), the
  three ways `smallLoop` goes on after each of the first three bytes of a run.
* `pgrp4`: the count and the next `k0` (`bzlib.c:798-800`).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

theorem pnext (tt : Array UInt32) (t u : Nat) (rd : Rand.State) :
    Walk.next tt false ⟨t, u, rd⟩ =
      ((tt[t]! &&& 0xff).toUInt8, ⟨(tt[t]! >>> 8).toNat, u + 1, rd⟩) := rfl

theorem pnext_fields (tt : Array UInt32) (v : Walk) :
    (Walk.next tt false v).2.tPos = (tt[v.tPos]! >>> 8).toNat ∧
      (Walk.next tt false v).2.used = v.used + 1 ∧ (Walk.next tt false v).2.rand = v.rand := by
  simp [Walk.next]

section walk
variable {E : Env} {m : Mem} {L : Lay}

/-- `BZ_GET_SMALL(k1); s->nblock_used++;` from `bb609`: the Oracle's `Walk.next`, in one
block. -/
theorem pwalk_bb609 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt false ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb609 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len,
          BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u,
              crc⟩) zs out) =
        (Step.run (step E) fuel (if w.used == nb + 1 then .bb515 (.mem L.sb L.so) else .bb652 (.mem
            L.sb L.so) k1.toBitVec)).run
          (cur m L (fastDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
              BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used, crc⟩) zs out) := by
  rw [pnext tt t u ⟨x, y⟩] at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  refine ⟨1, by norm_num, fun fuel => ?_⟩
  rw [run_jump (pbb609 hix h hs htt h20 hnb hnbv t u ht hu _ _ _ _ _ _ _ _)]

/-- `BZ_GET_SMALL(k1); s->nblock_used++;` from `bb669`: the Oracle's `Walk.next`, in one
block. -/
theorem pwalk_bb669 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt false ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb669 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len,
          BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u,
              crc⟩) zs out) =
        (Step.run (step E) fuel (if w.used == nb + 1 then .bb515 (.mem L.sb L.so) else .bb712 (.mem
            L.sb L.so) k1.toBitVec)).run
          (cur m L (fastDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
              BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used, crc⟩) zs out) := by
  rw [pnext tt t u ⟨x, y⟩] at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  refine ⟨1, by norm_num, fun fuel => ?_⟩
  rw [run_jump (pbb669 hix h hs htt h20 hnb hnbv t u ht hu _ _ _ _ _ _ _ _)]

/-- `BZ_GET_SMALL(k1); s->nblock_used++;` from `bb729`: the Oracle's `Walk.next`, in one
block. -/
theorem pwalk_bb729 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt false ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb729 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len,
          BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u,
              crc⟩) zs out) =
        (Step.run (step E) fuel (if w.used == nb + 1 then .bb515 (.mem L.sb L.so) else .bb772 (.mem
            L.sb L.so) k1.toBitVec)).run
          (cur m L (fastDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
              BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used, crc⟩) zs out) := by
  rw [pnext tt t u ⟨x, y⟩] at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  refine ⟨1, by norm_num, fun fuel => ?_⟩
  rw [run_jump (pbb729 hix h hs htt h20 hnb hnbv t u ht hu _ _ _ _ _ _ _ _)]

/-- The fourth `BZ_GET_SMALL`, `nblock_used++`, the count
`s->state_out_len = ((Int32)k1) + 4` and the bound check of the fifth (`bzlib.c:798-800`),
from `bb788` to `bb834`. -/
theorem pwalk_bb788 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt false ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb788 (.mem L.sb L.so))).run
          (cur m L (fastDs ⟨ch, len, BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0,
            BitVec.ofNat 32 u, crc⟩) zs out) =
        (Step.run (step E) fuel (.bb834 (.mem L.sb L.so))).run
          (cur m L (fastDs ⟨ch, BitVec.ofNat 32 (k1.toNat + 4), BitVec.ofNat 32 w.rand.rNToGo,
            BitVec.ofNat 32 w.rand.rTPos, BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used,
            crc⟩) zs out) := by
  rw [pnext tt t u ⟨x, y⟩] at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  exact ⟨1, by norm_num, fun fuel =>
    run_jump (pbb788 hix h hs htt h20 bs hbs hbsv hnbs t u ht hu _ _ _ _ _ _ _ _)⟩

/-- The fifth `BZ_GET_SMALL` into `k0` and `nblock_used++` (`bzlib.c:800`), from `bb834` back
to the top of the loop. -/
theorem pwalk_bb834 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt false ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb834 (.mem L.sb L.so))).run
          (cur m L (fastDs ⟨ch, len, BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0,
            BitVec.ofNat 32 u, crc⟩) zs out) =
        (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run
          (cur m L (fastDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
            BitVec.ofNat 32 w.tPos, BitVec.ofNat 32 k1.toNat, BitVec.ofNat 32 w.used, crc⟩) zs
            out) := by
  rw [pnext tt t u ⟨x, y⟩] at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  exact ⟨1, by norm_num, fun fuel =>
    run_jump (pbb834 hix h hs htt h20 t u ht hu _ _ _ _ _ _ _ _)⟩

/-- One new byte of the run from `bb609` (`bzlib.c:782-786`): the Oracle's step `smallLoop` takes
after its `Walk.next`. -/
theorem pgrp_bb609 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb)) (bs : Nat) (hbs
        : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt false = (k1,
        w)) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 6 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb609 (.mem L.sb L.so))).run (cur m L (fastDs (dR r)) zs out)
          =
        if w.used == nb + 1 then
          (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run (cur m L (fastDs (dR { r with walk
              := w })) zs out)
        else if k1 != r.k0 then
          (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run
            (cur m L (fastDs (dR { r with walk := w, k0 := k1 })) zs out)
        else (Step.run (step E) fuel (.bb669 (.mem L.sb L.so))).run (cur m L (fastDs (dR { r with
            walk := w, len := 2 })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := pwalk_bb609 h hix hs htt h20 hnb hnbv r.walk.tPos r.walk.used r.walk.rand.rNToGo
    r.walk.rand.rTPos ht hu k1 w hw r.ch.toBitVec (BitVec.ofNat 32 r.len)
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hwt := (pnext_fields tt r.walk).1
  rw [hw] at hwt
  have hl := htt.links _ ht
  simp only at hwt
  simp only [dR]
  by_cases c1 : (w.used == nb + 1) = true
  · simp only [c1, ↓reduceIte] at e1 ⊢
    exact ⟨j1, by omega, e1⟩
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
    refine ⟨j1 + 2, by omega, fun fuel => ?_⟩
    rw [show fuel + (j1 + 2) = fuel + 1 + 1 + j1 by omega, e1 (fuel + 1 + 1),
      run_jump (pbb652 h k1 r.k0 _ _ _ _ _ _ _ _ _)]
    by_cases c2 : (k1 != r.k0) = true
    · simp only [c2, ↓reduceIte]
      rw [run_jump (pbb657 h k1 _ _ _ _ _ _ _ _ _ _)]
    · simp only [c2, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (pbb660 h bs hbs hbsv w.tPos (by omega) _ _ _ _ _ _ _ _ _)]

/-- One new byte of the run from `bb669` (`bzlib.c:788-791`): the Oracle's step `smallLoop` takes
after its `Walk.next`. -/
theorem pgrp_bb669 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb)) (bs : Nat) (hbs
        : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt false = (k1,
        w)) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 6 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb669 (.mem L.sb L.so))).run (cur m L (fastDs (dR r)) zs out)
          =
        if w.used == nb + 1 then
          (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run (cur m L (fastDs (dR { r with walk
              := w })) zs out)
        else if k1 != r.k0 then
          (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run
            (cur m L (fastDs (dR { r with walk := w, k0 := k1 })) zs out)
        else (Step.run (step E) fuel (.bb729 (.mem L.sb L.so))).run (cur m L (fastDs (dR { r with
            walk := w, len := 3 })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := pwalk_bb669 h hix hs htt h20 hnb hnbv r.walk.tPos r.walk.used r.walk.rand.rNToGo
    r.walk.rand.rTPos ht hu k1 w hw r.ch.toBitVec (BitVec.ofNat 32 r.len)
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hwt := (pnext_fields tt r.walk).1
  rw [hw] at hwt
  have hl := htt.links _ ht
  simp only at hwt
  simp only [dR]
  by_cases c1 : (w.used == nb + 1) = true
  · simp only [c1, ↓reduceIte] at e1 ⊢
    exact ⟨j1, by omega, e1⟩
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
    refine ⟨j1 + 2, by omega, fun fuel => ?_⟩
    rw [show fuel + (j1 + 2) = fuel + 1 + 1 + j1 by omega, e1 (fuel + 1 + 1),
      run_jump (pbb712 h k1 r.k0 _ _ _ _ _ _ _ _ _)]
    by_cases c2 : (k1 != r.k0) = true
    · simp only [c2, ↓reduceIte]
      rw [run_jump (pbb717 h k1 _ _ _ _ _ _ _ _ _ _)]
    · simp only [c2, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (pbb720 h bs hbs hbsv w.tPos (by omega) _ _ _ _ _ _ _ _ _)]

/-- One new byte of the run from `bb729` (`bzlib.c:793-796`): the Oracle's step `smallLoop` takes
after its `Walk.next`. -/
theorem pgrp_bb729 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb)) (bs : Nat) (hbs
        : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 1 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt false = (k1,
        w)) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 6 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb729 (.mem L.sb L.so))).run (cur m L (fastDs (dR r)) zs out)
          =
        if w.used == nb + 1 then
          (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run (cur m L (fastDs (dR { r with walk
              := w })) zs out)
        else if k1 != r.k0 then
          (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run
            (cur m L (fastDs (dR { r with walk := w, k0 := k1 })) zs out)
        else (Step.run (step E) fuel (.bb788 (.mem L.sb L.so))).run (cur m L (fastDs (dR { r with
            walk := w })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := pwalk_bb729 h hix hs htt h20 hnb hnbv r.walk.tPos r.walk.used r.walk.rand.rNToGo
    r.walk.rand.rTPos ht hu k1 w hw r.ch.toBitVec (BitVec.ofNat 32 r.len)
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hwt := (pnext_fields tt r.walk).1
  rw [hw] at hwt
  have hl := htt.links _ ht
  simp only at hwt
  simp only [dR]
  by_cases c1 : (w.used == nb + 1) = true
  · simp only [c1, ↓reduceIte] at e1 ⊢
    exact ⟨j1, by omega, e1⟩
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
    refine ⟨j1 + 2, by omega, fun fuel => ?_⟩
    rw [show fuel + (j1 + 2) = fuel + 1 + 1 + j1 by omega, e1 (fuel + 1 + 1),
      run_jump (pbb772 h k1 r.k0 _ _ _ _ _ _ _ _ _)]
    by_cases c2 : (k1 != r.k0) = true
    · simp only [c2, ↓reduceIte]
      rw [run_jump (pbb777 h k1 _ _ _ _ _ _ _ _ _ _)]
    · simp only [c2, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (pbb780 h bs hbs hbsv w.tPos (by omega) _ _ _ _ _ _ _ _ _)]

/-- The count and the next `k0` (`bzlib.c:798-800`): `smallLoop`'s last two `Walk.next`. -/
theorem pgrp4 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 3 < 2 ^ 31)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt false = (k1, w))
    (k0 : UInt8) (w' : Walk) (hw' : w.next tt false = (k0, w'))
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 8 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb788 (.mem L.sb L.so))).run
          (cur m L (fastDs (dR r)) zs out) =
        (Step.run (step E) fuel (.bb515 (.mem L.sb L.so))).run
          (cur m L (fastDs (dR { r with len := k1.toNat + 4, k0, walk := w' })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := pwalk_bb788 h hix hs htt h20 hnb bs hbs hbsv hnbs r.walk.tPos r.walk.used
    r.walk.rand.rNToGo r.walk.rand.rTPos ht (by omega) k1 w hw r.ch.toBitVec
    (BitVec.ofNat 32 r.len) (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hf := pnext_fields tt r.walk
  rw [hw] at hf
  simp only at hf
  have hl := htt.links _ ht
  obtain ⟨j2, hj2, e2⟩ := pwalk_bb834 h hix hs htt h20 hnb w.tPos w.used w.rand.rNToGo w.rand.rTPos
    (by omega) (by omega) k0 w' hw' r.ch.toBitVec (BitVec.ofNat 32 (k1.toNat + 4))
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  refine ⟨j2 + j1, by omega, fun fuel => ?_⟩
  simp only [dR]
  rw [show fuel + (j2 + j1) = fuel + j2 + j1 by omega, e1 (fuel + j2), e2 fuel]

end walk

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

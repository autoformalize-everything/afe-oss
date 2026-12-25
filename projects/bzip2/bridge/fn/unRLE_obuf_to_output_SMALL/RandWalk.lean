import fn.unRLE_obuf_to_output_SMALL.RandBlocks

/-!
# `unRLE_obuf_to_output_SMALL`: the randomised branch, the steps of the walk

* `next_r1`-`next_r3`: `Walk.next` of a randomised block, by the three cases of
  `BZ_RAND_UPD_MASK` (`bzlib_private.h:143-149`).
* `walk_bb98`, ...: the blocks of one `BZ_GET_SMALL; BZ_RAND_UPD_MASK; k1 ^= BZ_RAND_MASK;
  s->nblock_used++;` (`bzlib.c:735-736`) are the Oracle's `Walk.next`.
* `grp_bb98`, `grp_bb189`, `grp_bb280`: with the tests that follow (`bzlib.c:737-738`), the three
  ways `smallLoop` goes on after each of the first three bytes of a run.
* `grp4`: the count and the next `k0` (`bzlib.c:752-756`).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

theorem next_r1 (tt : Array UInt32) (t u x y : Nat) (hx : x ≠ 0) :
    Walk.next tt true ⟨t, u, ⟨x, y⟩⟩ =
      (if (x - 1 == 1) = true then (tt[t]! &&& 0xff).toUInt8 ^^^ 1 else (tt[t]! &&& 0xff).toUInt8,
        ⟨(tt[t]! >>> 8).toNat, u + 1, ⟨x - 1, y⟩⟩) := by
  simp [Walk.next, Rand.next, hx]

theorem next_r2 (tt : Array UInt32) (t u y : Nat) (hy : y + 1 ≠ 512) :
    Walk.next tt true ⟨t, u, ⟨0, y⟩⟩ =
      (if (Rand.rNums[y]! - 1 == 1) = true then (tt[t]! &&& 0xff).toUInt8 ^^^ 1
        else (tt[t]! &&& 0xff).toUInt8,
        ⟨(tt[t]! >>> 8).toNat, u + 1, ⟨Rand.rNums[y]! - 1, y + 1⟩⟩) := by
  simp [Walk.next, Rand.next]
  omega

theorem next_r3 (tt : Array UInt32) (t u y : Nat) (hy : y + 1 = 512) :
    Walk.next tt true ⟨t, u, ⟨0, y⟩⟩ =
      (if (Rand.rNums[y]! - 1 == 1) = true then (tt[t]! &&& 0xff).toUInt8 ^^^ 1
        else (tt[t]! &&& 0xff).toUInt8,
        ⟨(tt[t]! >>> 8).toNat, u + 1, ⟨Rand.rNums[y]! - 1, 0⟩⟩) := by
  simp [Walk.next, Rand.next, hy]

theorem next_fields (tt : Array UInt32) (v : Walk) :
    (Walk.next tt true v).2.tPos = (tt[v.tPos]! >>> 8).toNat ∧
      (Walk.next tt true v).2.used = v.used + 1 := by
  simp [Walk.next]

/-- After a step of the walk `rNToGo` is below `2 ^ 31` and `rTPos` below 512. -/
theorem next_bounds (tt : Array UInt32) (v : Walk) (hx : v.rand.rNToGo < 2 ^ 31)
    (hy : v.rand.rTPos < 512) :
    (Walk.next tt true v).2.rand.rNToGo < 2 ^ 31 ∧ (Walk.next tt true v).2.rand.rTPos < 512 := by
  rcases v with ⟨t, u, ⟨x, y⟩⟩
  simp only at hx hy
  by_cases hx0 : x = 0
  · subst hx0
    have hp := rnums_pos y hy
    by_cases hy1 : y + 1 = 512
    · rw [next_r3 tt t u y hy1]; simp only; omega
    · rw [next_r2 tt t u y hy1]; simp only; omega
  · rw [next_r1 tt t u x y hx0]; simp only; omega

section walk
variable {E : Env} {m : Mem} {L : Lay}

/-- `BZ_GET_SMALL`, `BZ_RAND_UPD_MASK`, the flip and `nblock_used++` from `bb98`: the Oracle's
`Walk.next`, in 2 to 4 blocks. -/
theorem walk_bb98 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hy : y < 512)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt true ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb98 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len,
          BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u,
              crc⟩) zs out) =
        (Step.run (step E) fuel (if w.used == nb + 1 then .bb4 (.mem L.sb L.so) else .bb172 (.mem
            L.sb L.so) k1.toBitVec)).run
          (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
              BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used, crc⟩) zs out) := by
  have hl := htt.links t ht
  by_cases hx0 : x = 0
  · subst hx0
    have hp := rnums_pos y hy
    have c0 : (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true := by decide
    by_cases hy1 : y + 1 = 512
    · rw [next_r3 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = true := by simpa using hy1
      refine ⟨4, le_refl _, fun fuel => ?_⟩
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
          run_jump (rbb98 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb134 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, ↓reduceIte]
      rw [run_jump (rbb147 h _ _ _ _ _ _ _ _ _ _ _),
          run_jump (rbb150 h nb hnb hnbv _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _ _)]
    · rw [next_r2 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = false := by simpa using hy1
      refine ⟨3, by norm_num, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl,
          run_jump (rbb98 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb134 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb150 h nb hnb hnbv _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _ _)]
  · rw [next_r1 tt t u x y hx0] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have c0 : (BitVec.ofNat 32 x == (0 : BitVec 32)) = false := by
      rw [beq0 x (by omega)]; simpa using hx0
    refine ⟨2, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 from rfl,
        run_jump (rbb98 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb150 h nb hnb hnbv _ (x) u (by omega) hx hu _ _ _ _ _ _ _ _)]

/-- `BZ_GET_SMALL`, `BZ_RAND_UPD_MASK`, the flip and `nblock_used++` from `bb189`: the Oracle's
`Walk.next`, in 2 to 4 blocks. -/
theorem walk_bb189 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hy : y < 512)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt true ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb189 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len,
          BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u,
              crc⟩) zs out) =
        (Step.run (step E) fuel (if w.used == nb + 1 then .bb4 (.mem L.sb L.so) else .bb263 (.mem
            L.sb L.so) k1.toBitVec)).run
          (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
              BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used, crc⟩) zs out) := by
  have hl := htt.links t ht
  by_cases hx0 : x = 0
  · subst hx0
    have hp := rnums_pos y hy
    have c0 : (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true := by decide
    by_cases hy1 : y + 1 = 512
    · rw [next_r3 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = true := by simpa using hy1
      refine ⟨4, le_refl _, fun fuel => ?_⟩
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
          run_jump (rbb189 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb225 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, ↓reduceIte]
      rw [run_jump (rbb238 h _ _ _ _ _ _ _ _ _ _ _),
          run_jump (rbb241 h nb hnb hnbv _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _ _)]
    · rw [next_r2 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = false := by simpa using hy1
      refine ⟨3, by norm_num, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl,
          run_jump (rbb189 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb225 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb241 h nb hnb hnbv _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _ _)]
  · rw [next_r1 tt t u x y hx0] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have c0 : (BitVec.ofNat 32 x == (0 : BitVec 32)) = false := by
      rw [beq0 x (by omega)]; simpa using hx0
    refine ⟨2, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 from rfl,
        run_jump (rbb189 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb241 h nb hnb hnbv _ (x) u (by omega) hx hu _ _ _ _ _ _ _ _)]

/-- `BZ_GET_SMALL`, `BZ_RAND_UPD_MASK`, the flip and `nblock_used++` from `bb280`: the Oracle's
`Walk.next`, in 2 to 4 blocks. -/
theorem walk_bb280 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hy : y < 512)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt true ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb280 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len,
          BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u,
              crc⟩) zs out) =
        (Step.run (step E) fuel (if w.used == nb + 1 then .bb4 (.mem L.sb L.so) else .bb354 (.mem
            L.sb L.so) k1.toBitVec)).run
          (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
              BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used, crc⟩) zs out) := by
  have hl := htt.links t ht
  by_cases hx0 : x = 0
  · subst hx0
    have hp := rnums_pos y hy
    have c0 : (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true := by decide
    by_cases hy1 : y + 1 = 512
    · rw [next_r3 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = true := by simpa using hy1
      refine ⟨4, le_refl _, fun fuel => ?_⟩
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
          run_jump (rbb280 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb316 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, ↓reduceIte]
      rw [run_jump (rbb329 h _ _ _ _ _ _ _ _ _ _ _),
          run_jump (rbb332 h nb hnb hnbv _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _ _)]
    · rw [next_r2 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = false := by simpa using hy1
      refine ⟨3, by norm_num, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl,
          run_jump (rbb280 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb316 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb332 h nb hnb hnbv _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _ _)]
  · rw [next_r1 tt t u x y hx0] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have c0 : (BitVec.ofNat 32 x == (0 : BitVec 32)) = false := by
      rw [beq0 x (by omega)]; simpa using hx0
    refine ⟨2, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 from rfl,
        run_jump (rbb280 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb332 h nb hnb hnbv _ (x) u (by omega) hx hu _ _ _ _ _ _ _ _)]

/-- One new byte of the run from `bb98` (`bzlib.c:733-738`): the Oracle's step `smallLoop` takes
after its `Walk.next`. -/
theorem grp_bb98 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb)) (bs : Nat) (hbs
        : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 1 < 2 ^ 31)
    (hx : r.walk.rand.rNToGo < 2 ^ 31) (hy : r.walk.rand.rTPos < 512)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt true = (k1,
        w)) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 6 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb98 (.mem L.sb L.so))).run (cur m L (randDs (dR r)) zs out)
          =
        if w.used == nb + 1 then
          (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run (cur m L (randDs (dR { r with walk
              := w })) zs out)
        else if k1 != r.k0 then
          (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run
            (cur m L (randDs (dR { r with walk := w, k0 := k1 })) zs out)
        else (Step.run (step E) fuel (.bb189 (.mem L.sb L.so))).run (cur m L (randDs (dR { r with
            walk := w, len := 2 })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := walk_bb98 h hr hix hs htt h20 hnb hnbv r.walk.tPos r.walk.used r.walk.rand.rNToGo
    r.walk.rand.rTPos ht hu hx hy k1 w hw r.ch.toBitVec (BitVec.ofNat 32 r.len)
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hwt := (next_fields tt r.walk).1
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
      run_jump (rbb172 h k1 r.k0 _ _ _ _ _ _ _ _ _)]
    by_cases c2 : (k1 != r.k0) = true
    · simp only [c2, ↓reduceIte]
      rw [run_jump (rbb177 h k1 _ _ _ _ _ _ _ _ _ _)]
    · simp only [c2, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb180 h bs hbs hbsv w.tPos (by omega) _ _ _ _ _ _ _ _ _)]

/-- One new byte of the run from `bb189` (`bzlib.c:740-744`): the Oracle's step `smallLoop` takes
after its `Walk.next`. -/
theorem grp_bb189 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb)) (bs : Nat) (hbs
        : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 1 < 2 ^ 31)
    (hx : r.walk.rand.rNToGo < 2 ^ 31) (hy : r.walk.rand.rTPos < 512)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt true = (k1,
        w)) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 6 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb189 (.mem L.sb L.so))).run (cur m L (randDs (dR r)) zs out)
          =
        if w.used == nb + 1 then
          (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run (cur m L (randDs (dR { r with walk
              := w })) zs out)
        else if k1 != r.k0 then
          (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run
            (cur m L (randDs (dR { r with walk := w, k0 := k1 })) zs out)
        else (Step.run (step E) fuel (.bb280 (.mem L.sb L.so))).run (cur m L (randDs (dR { r with
            walk := w, len := 3 })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := walk_bb189 h hr hix hs htt h20 hnb hnbv r.walk.tPos r.walk.used r.walk.rand.rNToGo
    r.walk.rand.rTPos ht hu hx hy k1 w hw r.ch.toBitVec (BitVec.ofNat 32 r.len)
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hwt := (next_fields tt r.walk).1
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
      run_jump (rbb263 h k1 r.k0 _ _ _ _ _ _ _ _ _)]
    by_cases c2 : (k1 != r.k0) = true
    · simp only [c2, ↓reduceIte]
      rw [run_jump (rbb268 h k1 _ _ _ _ _ _ _ _ _ _)]
    · simp only [c2, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb271 h bs hbs hbsv w.tPos (by omega) _ _ _ _ _ _ _ _ _)]

/-- One new byte of the run from `bb280` (`bzlib.c:746-750`): the Oracle's step `smallLoop` takes
after its `Walk.next`. -/
theorem grp_bb280 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb)) (bs : Nat) (hbs
        : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 1 < 2 ^ 31)
    (hx : r.walk.rand.rNToGo < 2 ^ 31) (hy : r.walk.rand.rTPos < 512)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt true = (k1,
        w)) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 6 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb280 (.mem L.sb L.so))).run (cur m L (randDs (dR r)) zs out)
          =
        if w.used == nb + 1 then
          (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run (cur m L (randDs (dR { r with walk
              := w })) zs out)
        else if k1 != r.k0 then
          (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run
            (cur m L (randDs (dR { r with walk := w, k0 := k1 })) zs out)
        else (Step.run (step E) fuel (.bb370 (.mem L.sb L.so))).run (cur m L (randDs (dR { r with
            walk := w })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := walk_bb280 h hr hix hs htt h20 hnb hnbv r.walk.tPos r.walk.used r.walk.rand.rNToGo
    r.walk.rand.rTPos ht hu hx hy k1 w hw r.ch.toBitVec (BitVec.ofNat 32 r.len)
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hwt := (next_fields tt r.walk).1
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
      run_jump (rbb354 h k1 r.k0 _ _ _ _ _ _ _ _ _)]
    by_cases c2 : (k1 != r.k0) = true
    · simp only [c2, ↓reduceIte]
      rw [run_jump (rbb359 h k1 _ _ _ _ _ _ _ _ _ _)]
    · simp only [c2, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb362 h bs hbs hbsv w.tPos (by omega) _ _ _ _ _ _ _ _ _)]

/-- The fourth `BZ_GET_SMALL` with its mask, the count `s->state_out_len = ((Int32)k1) + 4` and the
bound check of the fifth (`bzlib.c:752-755`), from `bb370` to `bb447`. -/
theorem walk_bb370 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hy : y < 512)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt true ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb370 (.mem L.sb L.so))).run
          (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0,
            BitVec.ofNat 32 u, crc⟩) zs out) =
        (Step.run (step E) fuel (.bb447 (.mem L.sb L.so))).run
          (cur m L (randDs ⟨ch, BitVec.ofNat 32 (k1.toNat + 4), BitVec.ofNat 32 w.rand.rNToGo,
            BitVec.ofNat 32 w.rand.rTPos, BitVec.ofNat 32 w.tPos, k0, BitVec.ofNat 32 w.used,
            crc⟩) zs out) := by
  have hl := htt.links t ht
  by_cases hx0 : x = 0
  · subst hx0
    have hp := rnums_pos y hy
    have c0 : (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true := by decide
    by_cases hy1 : y + 1 = 512
    · rw [next_r3 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = true := by simpa using hy1
      refine ⟨4, le_refl _, fun fuel => ?_⟩
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
        run_jump (rbb370 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb406 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, ↓reduceIte]
      rw [run_jump (rbb419 h _ _ _ _ _ _ _ _ _ _ _),
        run_jump (rbb422 h bs hbs hbsv (tt[t]! >>> 8).toNat (by omega) _ (Rand.rNums[y]!) u hp.1
          (by omega) hu _ _ _ _ _ _ _)]
    · rw [next_r2 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = false := by simpa using hy1
      refine ⟨3, by norm_num, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl,
        run_jump (rbb370 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb406 h hr y hy _ _ _ _ _ _ _ _ _ _)]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb422 h bs hbs hbsv (tt[t]! >>> 8).toNat (by omega) _ (Rand.rNums[y]!) u hp.1
          (by omega) hu _ _ _ _ _ _ _)]
  · rw [next_r1 tt t u x y hx0] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have c0 : (BitVec.ofNat 32 x == (0 : BitVec 32)) = false := by
      rw [beq0 x (by omega)]; simpa using hx0
    refine ⟨2, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 from rfl,
      run_jump (rbb370 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb422 h bs hbs hbsv (tt[t]! >>> 8).toNat (by omega) _ x u (by omega) hx hu
      _ _ _ _ _ _ _)]

/-- The fifth `BZ_GET_SMALL` into `k0`, its mask and `nblock_used++` (`bzlib.c:755-756`), from
`bb447` back to the top of the loop. -/
theorem walk_bb447 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (t u x y : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (hx : x < 2 ^ 31) (hy : y < 512)
    (k1 : UInt8) (w : Walk) (hw : Walk.next tt true ⟨t, u, ⟨x, y⟩⟩ = (k1, w))
    (ch : BitVec 8) (len k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 4 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb447 (.mem L.sb L.so))).run
          (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 x, BitVec.ofNat 32 y, BitVec.ofNat 32 t, k0,
            BitVec.ofNat 32 u, crc⟩) zs out) =
        (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run
          (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 w.rand.rNToGo, BitVec.ofNat 32 w.rand.rTPos,
            BitVec.ofNat 32 w.tPos, BitVec.ofNat 32 k1.toNat, BitVec.ofNat 32 w.used, crc⟩) zs
            out) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hp := rnums_pos y hy
    have c0 : (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true := by decide
    by_cases hy1 : y + 1 = 512
    · rw [next_r3 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = true := by simpa using hy1
      refine ⟨4, le_refl _, fun fuel => ?_⟩
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
        run_jump (rbb447 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb483 h hr y hy _ _ _ _ _ _ _ _ _)]
      simp only [c1, ↓reduceIte]
      rw [run_jump (rbb496 h _ _ _ _ _ _ _ _ _ _),
        run_jump (rbb499 h _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _)]
    · rw [next_r2 tt t u y hy1] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have c1 : (y + 1 == 512) = false := by simpa using hy1
      refine ⟨3, by norm_num, fun fuel => ?_⟩
      rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl,
        run_jump (rbb447 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
      simp only [c0, ↓reduceIte]
      rw [run_jump (rbb483 h hr y hy _ _ _ _ _ _ _ _ _)]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb499 h _ (Rand.rNums[y]!) u hp.1 (by omega) hu _ _ _ _ _ _ _)]
  · rw [next_r1 tt t u x y hx0] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have c0 : (BitVec.ofNat 32 x == (0 : BitVec 32)) = false := by
      rw [beq0 x (by omega)]; simpa using hx0
    refine ⟨2, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 from rfl,
      run_jump (rbb447 hix h hs htt h20 t ht _ _ _ _ _ _ _ _ _)]
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb499 h _ x u (by omega) hx hu _ _ _ _ _ _ _)]

/-- The count and the next `k0` (`bzlib.c:752-756`): `smallLoop`'s last two `Walk.next`. -/
theorem grp4 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (r : Regs) (ht : r.walk.tPos < nb) (hu : r.walk.used + 3 < 2 ^ 31)
    (hx : r.walk.rand.rNToGo < 2 ^ 31) (hy : r.walk.rand.rTPos < 512)
    (k1 : UInt8) (w : Walk) (hw : r.walk.next tt true = (k1, w))
    (k0 : UInt8) (w' : Walk) (hw' : w.next tt true = (k0, w'))
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    ∃ j, j ≤ 8 ∧ ∀ fuel,
      (Step.run (step E) (fuel + j) (.bb370 (.mem L.sb L.so))).run
          (cur m L (randDs (dR r)) zs out) =
        (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run
          (cur m L (randDs (dR { r with len := k1.toNat + 4, k0, walk := w' })) zs out) := by
  obtain ⟨j1, hj1, e1⟩ := walk_bb370 h hr hix hs htt h20 hnb bs hbs hbsv hnbs r.walk.tPos r.walk.used
    r.walk.rand.rNToGo r.walk.rand.rTPos ht (by omega) hx hy k1 w hw r.ch.toBitVec
    (BitVec.ofNat 32 r.len) (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  have hf := next_fields tt r.walk
  have hb := next_bounds tt r.walk hx hy
  rw [hw] at hf hb
  simp only at hf hb
  have hl := htt.links _ ht
  obtain ⟨j2, hj2, e2⟩ := walk_bb447 h hr hix hs htt h20 hnb w.tPos w.used w.rand.rNToGo w.rand.rTPos
    (by omega) (by omega) hb.1 hb.2 k0 w' hw' r.ch.toBitVec (BitVec.ofNat 32 (k1.toNat + 4))
    (BitVec.ofNat 32 r.k0.toNat) r.crc.toBitVec zs out
  refine ⟨j2 + j1, by omega, fun fuel => ?_⟩
  simp only [dR]
  rw [show fuel + (j2 + j1) = fuel + j2 + j1 by omega, e1 (fuel + j2), e2 fuel]

end walk

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

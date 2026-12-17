import unRLE_obuf_to_output_FAST.RandE

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop is `smallLoop`

`nr1` to `nr4` are `smallLoop`'s new run in a randomised block (`bzlib.c:563-586`), cut where the
run's bytes start: `nr1` at `state_out_len = 1`, `nr2` at `= 2`, `nr3` at `= 3`, `nr4` at the
fourth byte. `sl_nr`: a pass of `smallLoop` that starts a new run is `nr1` after the write.
`g10`, `g17`, `g24` and `g31` run the nodes from those points to the top of the loop (node 1),
and `rloop` is the loop from node 1, by induction on `smallLoop`'s fuel: each pass that goes back
to node 1 takes at least one step of the walk, and the walk ends `nblock_used` at most
`save_nblock + 2`.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs smallLoop)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- `smallLoop`'s new run from its fourth byte (`bzlib.c:582-586`), then the next pass. -/
def nr4 (tt : Array UInt32) (nb fuel : Nat) (r : Regs) : Regs × Bool :=
  let (k1, w) := r.walk.next tt true
  let (k0, w) := w.next tt true
  smallLoop tt true nb fuel { r with len := k1.toNat + 4, k0, walk := w }

/-- `smallLoop`'s new run from `state_out_len = 3` (`bzlib.c:576-580`). -/
def nr3 (tt : Array UInt32) (nb fuel : Nat) (r : Regs) : Regs × Bool :=
  let r := { r with len := 3 }
  let (k1, w) := r.walk.next tt true
  let r := { r with walk := w }
  if w.used == nb + 1 then smallLoop tt true nb fuel r
  else if k1 != r.k0 then smallLoop tt true nb fuel { r with k0 := k1 }
  else nr4 tt nb fuel r

/-- `smallLoop`'s new run from `state_out_len = 2` (`bzlib.c:570-574`). -/
def nr2 (tt : Array UInt32) (nb fuel : Nat) (r : Regs) : Regs × Bool :=
  let r := { r with len := 2 }
  let (k1, w) := r.walk.next tt true
  let r := { r with walk := w }
  if w.used == nb + 1 then smallLoop tt true nb fuel r
  else if k1 != r.k0 then smallLoop tt true nb fuel { r with k0 := k1 }
  else nr3 tt nb fuel r

/-- `smallLoop`'s new run (`bzlib.c:563-568`). -/
def nr1 (tt : Array UInt32) (nb fuel : Nat) (r : Regs) : Regs × Bool :=
  let r := { r with len := 1, ch := r.k0 }
  let (k1, w) := r.walk.next tt true
  let r := { r with walk := w }
  if w.used == nb + 1 then smallLoop tt true nb fuel r
  else if k1 != r.k0 then smallLoop tt true nb fuel { r with k0 := k1 }
  else nr2 tt nb fuel r

section
variable {tt : Array UInt32} {rnd : Bool} {nb fuel : Nat} {r : Regs}

theorem sl_av (h0 : (r.write (min r.len r.avail)).avail = 0) :
    smallLoop tt rnd nb (fuel + 1) r = ((r.write (min r.len r.avail)), false) := by
  simp [smallLoop, h0]

theorem sl_end (h0 : (r.write (min r.len r.avail)).avail ≠ 0)
    (h1 : (r.write (min r.len r.avail)).walk.used = nb + 1) :
    smallLoop tt rnd nb (fuel + 1) r = ((r.write (min r.len r.avail)), false) := by
  simp [smallLoop, h0, h1]

theorem sl_gt (h0 : (r.write (min r.len r.avail)).avail ≠ 0)
    (h1 : (r.write (min r.len r.avail)).walk.used ≠ nb + 1)
    (h2 : (r.write (min r.len r.avail)).walk.used > nb + 1) :
    smallLoop tt rnd nb (fuel + 1) r = ((r.write (min r.len r.avail)), true) := by
  simp [smallLoop, h0, h1, h2]

theorem sl_nr (h0 : (r.write (min r.len r.avail)).avail ≠ 0)
    (h1 : (r.write (min r.len r.avail)).walk.used ≠ nb + 1)
    (h2 : ¬ (r.write (min r.len r.avail)).walk.used > nb + 1) :
    smallLoop tt true nb (fuel + 1) r = nr1 tt nb fuel (r.write (min r.len r.avail)) := by
  simp only [smallLoop, nr1, nr2, nr3, nr4, beq_iff_eq, h0, h1, h2, ite_false, ↓reduceIte,
    Bool.false_eq_true]

end

/-- What the randomised loop keeps of the registers. -/
structure RI (c : Ctx) (r : Regs) : Prop where
  wi : WI c r.walk
  used : r.walk.used ≤ c.nb + 2
  len : r.len < 2 ^ 31
  room : r.out.size + r.avail ≤ c.av

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {f0 : Fl} {r : Regs} {lo hi : BitVec 32}

/-- Nodes 31 to 39: the run's fourth byte and the next `k0` (`bzlib.c:582-586`), `nr4`. -/
theorem g31 (hc : c.Ok) (G : c.Good) (fuel : Nat) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb)
    (hroom : r.out.size + r.avail ≤ c.av)
    (k : ∀ r' st' s', RK c st' → M c rb s0 s' (Fr c f0 r' lo hi) →
      nr4 c.tt c.nb fuel r = smallLoop c.tt true c.nb fuel r' → RI c r' →
      r.walk.used < r'.walk.used → Ends env 1 st' s' Q) :
    Ends env 31 st s Q := by
  refine r31 hc G hM hK hW.tp (fun st1 hk1 => ?_)
  have hK1 := hK.keep hk1 (by decide)
  refine w32 hc G hM hK1 hW (by omega) (fun k1 w st2 s2 hK2 hM2 e1 => ?_)
  have hW2 := next_wi G hW e1
  have hu2 := next_used_t c.tt r.walk e1
  refine w36 hc G hM2 hK2 hW2 (show w.used ≤ c.nb + 1 by omega) (fun k0 w' s3 hM3 e2 => ?_)
  have e2' : w.next c.tt true = (k0, w') := e2
  have hW3 := next_wi G hW2 e2'
  have hu3 := next_used_t c.tt w e2'
  have hk1 := k1.toNat_lt
  refine k _ st2 s3 hK2 hM3 ?_ ⟨hW3, ?_, ?_, hroom⟩ ?_
  · simp only [nr4, e1, e2']
  · show w'.used ≤ c.nb + 2; omega
  · show k1.toNat + 4 < 2 ^ 31; omega
  · show r.walk.used < w'.used; omega

/-- Nodes 24 to 30: the run's third byte (`bzlib.c:576-580`), `nr3`. -/
theorem g24 (hc : c.Ok) (G : c.Good) (fuel : Nat) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb)
    (hroom : r.out.size + r.avail ≤ c.av)
    (k : ∀ r' st' s', RK c st' → M c rb s0 s' (Fr c f0 r' lo hi) →
      nr3 c.tt c.nb fuel r = smallLoop c.tt true c.nb fuel r' → RI c r' →
      r.walk.used < r'.walk.used → Ends env 1 st' s' Q) :
    Ends env 24 st s Q := by
  refine r24 hc G hM hK hW.tp (fun st1 s1 hk1 hM1 => ?_)
  have hK1 := hK.keep hk1 (by decide)
  refine w25 hc G hM1 hK1 hW (show r.walk.used ≤ c.nb + 1 by omega)
    (fun k1 w st2 s2 hK2 h42 hM2 e1 hn => ?_) (fun k1 w st2 s2 hK2 h42 hM2 e1 hn => ?_)
  · have e1' : r.walk.next c.tt true = (k1, w) := e1
    have hW2 := next_wi G hW e1'
    have hu2 := next_used_t c.tt r.walk e1'
    refine k _ st2 s2 hK2 hM2 ?_ ⟨hW2, ?_, ?_, hroom⟩ ?_
    · simp only [nr3, e1', beq_iff_eq, eq_true hn, ↓reduceIte]
    · show w.used ≤ c.nb + 2; omega
    · show 3 < 2 ^ 31; omega
    · show r.walk.used < w.used; omega
  · have e1' : r.walk.next c.tt true = (k1, w) := e1
    have hW2 := next_wi G hW e1'
    have hu2 := next_used_t c.tt r.walk e1'
    refine r29 hc hM2 hK2 h42 (fun hne => r30 hc hM2 hK2 h42 (fun s3 hM3 => ?_)) (fun heq => ?_)
    · have hne' : k1 ≠ r.k0 := hne
      refine k _ st2 s3 hK2 hM3 ?_ ⟨hW2, ?_, ?_, hroom⟩ ?_
      · simp only [nr3, e1', beq_iff_eq, eq_false hn, bne_iff_ne, ne_eq, eq_false hne',
          not_false_eq_true, ↓reduceIte]
      · show w.used ≤ c.nb + 2; omega
      · show 3 < 2 ^ 31; omega
      · show r.walk.used < w.used; omega
    · have heq' : k1 = r.k0 := heq
      refine g31 hc G fuel hM2 hK2 hW2 (show w.used ≤ c.nb by omega) hroom
        (fun r' st' s' hK' hM' e hI hlt => k r' st' s' hK' hM' ?_ hI ?_)
      · rw [← e]
        simp only [nr3, e1', beq_iff_eq, eq_false hn, bne_iff_ne, ne_eq, eq_true heq',
          not_true_eq_false, ↓reduceIte]
      · have hlt' : w.used < r'.walk.used := hlt
        omega

/-- Nodes 17 to 23: the run's second byte (`bzlib.c:570-574`), `nr2`. -/
theorem g17 (hc : c.Ok) (G : c.Good) (fuel : Nat) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb)
    (hroom : r.out.size + r.avail ≤ c.av)
    (k : ∀ r' st' s', RK c st' → M c rb s0 s' (Fr c f0 r' lo hi) →
      nr2 c.tt c.nb fuel r = smallLoop c.tt true c.nb fuel r' → RI c r' →
      r.walk.used < r'.walk.used → Ends env 1 st' s' Q) :
    Ends env 17 st s Q := by
  refine r17 hc G hM hK hW.tp (fun st1 s1 hk1 hM1 => ?_)
  have hK1 := hK.keep hk1 (by decide)
  refine w18 hc G hM1 hK1 hW (show r.walk.used ≤ c.nb + 1 by omega)
    (fun k1 w st2 s2 hK2 h40 hM2 e1 hn => ?_) (fun k1 w st2 s2 hK2 h40 hM2 e1 hn => ?_)
  · have e1' : r.walk.next c.tt true = (k1, w) := e1
    have hW2 := next_wi G hW e1'
    have hu2 := next_used_t c.tt r.walk e1'
    refine k _ st2 s2 hK2 hM2 ?_ ⟨hW2, ?_, ?_, hroom⟩ ?_
    · simp only [nr2, e1', beq_iff_eq, eq_true hn, ↓reduceIte]
    · show w.used ≤ c.nb + 2; omega
    · show 2 < 2 ^ 31; omega
    · show r.walk.used < w.used; omega
  · have e1' : r.walk.next c.tt true = (k1, w) := e1
    have hW2 := next_wi G hW e1'
    have hu2 := next_used_t c.tt r.walk e1'
    refine r22 hc hM2 hK2 h40 (fun hne => r23 hc hM2 hK2 h40 (fun s3 hM3 => ?_)) (fun heq => ?_)
    · have hne' : k1 ≠ r.k0 := hne
      refine k _ st2 s3 hK2 hM3 ?_ ⟨hW2, ?_, ?_, hroom⟩ ?_
      · simp only [nr2, e1', beq_iff_eq, eq_false hn, bne_iff_ne, ne_eq, eq_false hne',
          not_false_eq_true, ↓reduceIte]
      · show w.used ≤ c.nb + 2; omega
      · show 2 < 2 ^ 31; omega
      · show r.walk.used < w.used; omega
    · have heq' : k1 = r.k0 := heq
      refine g24 hc G fuel hM2 hK2 hW2 (show w.used ≤ c.nb by omega) hroom
        (fun r' st' s' hK' hM' e hI hlt => k r' st' s' hK' hM' ?_ hI ?_)
      · rw [← e]
        simp only [nr2, e1', beq_iff_eq, eq_false hn, bne_iff_ne, ne_eq, eq_true heq',
          not_true_eq_false, ↓reduceIte]
      · have hlt' : w.used < r'.walk.used := hlt
        omega

/-- Nodes 10 to 16: the run's first byte (`bzlib.c:563-568`), `nr1`. -/
theorem g10 (hc : c.Ok) (G : c.Good) (fuel : Nat) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (hK : RK c st) (hW : WI c r.walk) (hu : r.walk.used ≤ c.nb)
    (hroom : r.out.size + r.avail ≤ c.av)
    (k : ∀ r' st' s', RK c st' → M c rb s0 s' (Fr c f0 r' lo hi) →
      nr1 c.tt c.nb fuel r = smallLoop c.tt true c.nb fuel r' → RI c r' →
      r.walk.used < r'.walk.used → Ends env 1 st' s' Q) :
    Ends env 10 st s Q := by
  refine r10 hc G hM hK hW.tp (fun st1 s1 hk1 hM1 => ?_)
  have hK1 := hK.keep hk1 (by decide)
  refine w11 hc G hM1 hK1 hW (show r.walk.used ≤ c.nb + 1 by omega)
    (fun k1 w st2 s2 hK2 h38 hM2 e1 hn => ?_) (fun k1 w st2 s2 hK2 h38 hM2 e1 hn => ?_)
  · have e1' : r.walk.next c.tt true = (k1, w) := e1
    have hW2 := next_wi G hW e1'
    have hu2 := next_used_t c.tt r.walk e1'
    refine k _ st2 s2 hK2 hM2 ?_ ⟨hW2, ?_, ?_, hroom⟩ ?_
    · simp only [nr1, e1', beq_iff_eq, eq_true hn, ↓reduceIte]
    · show w.used ≤ c.nb + 2; omega
    · show 1 < 2 ^ 31; omega
    · show r.walk.used < w.used; omega
  · have e1' : r.walk.next c.tt true = (k1, w) := e1
    have hW2 := next_wi G hW e1'
    have hu2 := next_used_t c.tt r.walk e1'
    refine r15 hc hM2 hK2 h38 (fun hne => r16 hc hM2 hK2 h38 (fun s3 hM3 => ?_)) (fun heq => ?_)
    · have hne' : k1 ≠ r.k0 := hne
      refine k _ st2 s3 hK2 hM3 ?_ ⟨hW2, ?_, ?_, hroom⟩ ?_
      · simp only [nr1, e1', beq_iff_eq, eq_false hn, bne_iff_ne, ne_eq, eq_false hne',
          not_false_eq_true, ↓reduceIte]
      · show w.used ≤ c.nb + 2; omega
      · show 1 < 2 ^ 31; omega
      · show r.walk.used < w.used; omega
    · have heq' : k1 = r.k0 := heq
      refine g17 hc G fuel hM2 hK2 hW2 (show w.used ≤ c.nb by omega) hroom
        (fun r' st' s' hK' hM' e hI hlt => k r' st' s' hK' hM' ?_ hI ?_)
      · rw [← e]
        simp only [nr1, e1', beq_iff_eq, eq_false hn, bne_iff_ne, ne_eq, eq_true heq',
          not_true_eq_false, ↓reduceIte]
      · have hlt' : w.used < r'.walk.used := hlt
        omega

/-- The randomised loop from its top (node 1) is `smallLoop c.tt true c.nb fuel r`, given more
fuel than the steps the walk has left: it returns through node 67 with `False` (0) or `True` (1)
in slot 35, the fields holding the registers `smallLoop` ends with. `total_out` is left free. -/
theorem rloop (hc : c.Ok) (G : c.Good) : ∀ (fuel : Nat) (r : Regs) (st : St) (s : GlobalState)
    (lo hi : BitVec 32), c.nb + 2 - r.walk.used < fuel → RI c r →
    M c rb s0 s (Fr c f0 r lo hi) → RK c st →
    (∀ st' s' lo' hi', st' 35 = PoisonOr.value (if (smallLoop c.tt true c.nb fuel r).2 then
        BitVec.ofInt 8 1 else BitVec.ofInt 8 0) →
      M c rb s0 s' (Fr c f0 (smallLoop c.tt true c.nb fuel r).1 lo' hi') →
      Ends env 67 st' s' Q) →
    Ends env 1 st s Q := by
  intro fuel
  induction fuel with
  | zero => intro r st s lo hi hf; omega
  | succ fuel ih =>
    intro r st s lo hi hf hI hM hK k
    have hav : r.avail < 2 ^ 32 := by have := hI.room; have := G.av; omega
    have hw : (r.write (min r.len r.avail)).walk = r.walk := Regs.write_walk _ _
    refine r1 (rinner hc r.len r st s lo hi rfl hM hK hI.room hav hI.len
      (fun st' s' lo' hi' _ h0 h35 hM' => ?_) (fun st' s' lo' hi' hK' h0 _ hM' => ?_))
    · have e := sl_av (tt := c.tt) (rnd := true) (nb := c.nb) (fuel := fuel) h0
      refine k st' s' lo' hi' ?_ ?_
      · rw [e]; exact h35
      · rw [e]; exact hM'
    · have hu : (r.write (min r.len r.avail)).walk.used ≤ c.nb + 2 := by
        rw [hw]; exact hI.used
      refine r8 hc G hM' hK' hu (fun h st2 h35 _ => ?_) (fun h st2 hk2 => ?_)
      · have e := sl_end (tt := c.tt) (rnd := true) (fuel := fuel) h0 h
        refine k st2 s' lo' hi' ?_ ?_
        · rw [e]; exact h35
        · rw [e]; exact hM'
      · have hK2 := hK'.keep hk2 (by decide)
        refine r9 hc G hM' hK2 hu (fun h' st3 h35 _ => ?_) (fun h' st3 hk3 => ?_)
        · have e := sl_gt (tt := c.tt) (rnd := true) (fuel := fuel) h0 h h'
          refine k st3 s' lo' hi' ?_ ?_
          · rw [e]; exact h35
          · rw [e]; exact hM'
        · have hK3 := hK2.keep hk3 (by decide)
          have hroom : (r.write (min r.len r.avail)).out.size +
              (r.write (min r.len r.avail)).avail ≤ c.av := by
            rw [Regs.write_size, Regs.write_avail]; have := hI.room; omega
          have hW : WI c (r.write (min r.len r.avail)).walk := by rw [hw]; exact hI.wi
          have hu0 : (r.write (min r.len r.avail)).walk.used ≤ c.nb := by omega
          have e := sl_nr (tt := c.tt) (fuel := fuel) h0 h h'
          refine g10 hc G fuel hM' hK3 hW hu0 hroom (fun r' st4 s4 hK4 hM4 e' hI4 hlt => ?_)
          rw [hw] at hlt hu0
          refine ih r' st4 s4 lo' hi' (by omega) hI4 hM4 hK4
            (fun st5 s5 lo5 hi5 h35 hM5 => k st5 s5 lo5 hi5 ?_ ?_)
          · rw [e, e']; exact h35
          · rw [e, e']; exact hM5

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

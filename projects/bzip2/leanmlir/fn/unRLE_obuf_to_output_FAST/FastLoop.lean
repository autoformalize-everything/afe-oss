import unRLE_obuf_to_output_FAST.FastC

/-!
# `unRLE_obuf_to_output_FAST`: the plain loop is the Oracle's `fastLoop`

`loop`: from each of `fastLoop`'s entries (`.top` at node 41, `.oneLeft` at node 45, `.newRun` at
node 47), with the registers `r` in the slots (`PE`) and the bytes `r.out` written, the C code goes
where `fastLoop c.tt c.nb fuel e r` says: to `return_notr` (node 64) with its registers when it
returns `false`, and to `return True` (node 67) when it returns `true` (`Exits`).

The proof follows `fastLoop`'s recursion, one pass at a time (`step_top`, `step_oneLeft`,
`step_newRun`), with the inner loop that writes a run (nodes 42 to 44, `inner`) by induction on
the number of bytes. `fuel` is enough as long as `erank e + 3 * (nblock + 2 - used)` is below it:
every pass either goes down an entry or reads the walk (`Inv`, `bzlib.c:633-660`).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs Entry fastLoop)

set_option linter.unusedSimpArgs false

/-! ### `fastLoop`, one pass at a time -/

theorem Regs.write_zero (r : Regs) : r.write 0 = r := by
  cases r; simp [Regs.write, emit]

theorem Regs.write_succ (r : Regs) (m : Nat) : (r.write 1).write m = r.write (m + 1) := by
  cases r
  simp only [Regs.write, emit, Nat.sub_sub, Nat.add_comm 1 m]

theorem emit_size (ch : UInt8) : ∀ (n : Nat) (out : ByteArray) (crc : UInt32),
    (emit out crc ch n).1.size = out.size + n
  | 0, _, _ => rfl
  | n + 1, out, crc => by
    rw [show emit out crc ch (n + 1) = emit (out.push ch) (Crc.updateByte crc ch) ch n from rfl,
      emit_size ch n, ByteArray.size_push]
    omega

theorem Regs.write_size (r : Regs) (n : Nat) : (r.write n).out.size = r.out.size + n := by
  simp only [Regs.write, emit_size]

section
variable {tt : Array UInt32} {nb fuel : Nat} {r : Regs}

theorem fl_top (h : r.len > 0) :
    fastLoop tt nb (fuel + 1) .top r =
      if (r.write (min (r.len - 1) r.avail)).avail == 0 then (r.write (min (r.len - 1) r.avail), false)
      else fastLoop tt nb fuel .oneLeft (r.write (min (r.len - 1) r.avail)) := by
  simp only [fastLoop, h, ite_true]

theorem fl_top0 (h : r.len = 0) : fastLoop tt nb (fuel + 1) .top r = fastLoop tt nb fuel .newRun r := by
  simp [fastLoop, h]

theorem fl_one0 (h : r.avail = 0) :
    fastLoop tt nb (fuel + 1) .oneLeft r = ({ r with len := 1 }, false) := by
  simp [fastLoop, h]

theorem fl_one (h : r.avail ≠ 0) :
    fastLoop tt nb (fuel + 1) .oneLeft r = fastLoop tt nb fuel .newRun
      { r with out := r.out.push r.ch, crc := Crc.updateByte r.crc r.ch, avail := r.avail - 1 } := by
  simp [fastLoop, h, emit]

theorem fl_gt (h : r.walk.used > nb + 1) : fastLoop tt nb (fuel + 1) .newRun r = (r, true) := by
  simp [fastLoop, h]

theorem fl_end (h2 : r.walk.used = nb + 1) :
    fastLoop tt nb (fuel + 1) .newRun r = ({ r with len := 0 }, false) := by
  simp [fastLoop, h2]

theorem fl_c (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 ≠ r.k0) :
    fastLoop tt nb (fuel + 1) .newRun r = fastLoop tt nb fuel .oneLeft
      { r with ch := r.k0, walk := (r.walk.next tt false).2, k0 := (r.walk.next tt false).1 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_false_eq_true,
    ite_true]

theorem fl_d (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 = r.k0) (h4 : (r.walk.next tt false).2.used = nb + 1) :
    fastLoop tt nb (fuel + 1) .newRun r =
      fastLoop tt nb fuel .oneLeft { r with ch := r.k0, walk := (r.walk.next tt false).2 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_true_eq_false, h4,
    ite_true]

theorem fl_e (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 = r.k0) (h4 : (r.walk.next tt false).2.used ≠ nb + 1)
    (h5 : ((r.walk.next tt false).2.next tt false).2.used = nb + 1) :
    fastLoop tt nb (fuel + 1) .newRun r = fastLoop tt nb fuel .top
      { r with ch := r.k0, walk := ((r.walk.next tt false).2.next tt false).2, len := 2 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_true_eq_false, h4,
    h5, ite_true]

theorem fl_f (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 = r.k0) (h4 : (r.walk.next tt false).2.used ≠ nb + 1)
    (h5 : ((r.walk.next tt false).2.next tt false).2.used ≠ nb + 1)
    (h6 : ((r.walk.next tt false).2.next tt false).1 ≠ r.k0) :
    fastLoop tt nb (fuel + 1) .newRun r = fastLoop tt nb fuel .top
      { r with ch := r.k0, walk := ((r.walk.next tt false).2.next tt false).2, len := 2,
               k0 := ((r.walk.next tt false).2.next tt false).1 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_true_eq_false, h4,
    h5, h6, not_false_eq_true, ite_true]

theorem fl_g (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 = r.k0) (h4 : (r.walk.next tt false).2.used ≠ nb + 1)
    (h5 : ((r.walk.next tt false).2.next tt false).2.used ≠ nb + 1)
    (h6 : ((r.walk.next tt false).2.next tt false).1 = r.k0)
    (h7 : (((r.walk.next tt false).2.next tt false).2.next tt false).2.used = nb + 1) :
    fastLoop tt nb (fuel + 1) .newRun r = fastLoop tt nb fuel .top
      { r with ch := r.k0, walk := (((r.walk.next tt false).2.next tt false).2.next tt false).2,
               len := 3 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_true_eq_false, h4,
    h5, h6, h7, ite_true]

theorem fl_h (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 = r.k0) (h4 : (r.walk.next tt false).2.used ≠ nb + 1)
    (h5 : ((r.walk.next tt false).2.next tt false).2.used ≠ nb + 1)
    (h6 : ((r.walk.next tt false).2.next tt false).1 = r.k0)
    (h7 : (((r.walk.next tt false).2.next tt false).2.next tt false).2.used ≠ nb + 1)
    (h8 : (((r.walk.next tt false).2.next tt false).2.next tt false).1 ≠ r.k0) :
    fastLoop tt nb (fuel + 1) .newRun r = fastLoop tt nb fuel .top
      { r with ch := r.k0, walk := (((r.walk.next tt false).2.next tt false).2.next tt false).2,
               len := 3, k0 := (((r.walk.next tt false).2.next tt false).2.next tt false).1 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_true_eq_false, h4,
    h5, h6, h7, h8, not_false_eq_true, ite_true]

theorem fl_i (h1 : ¬ r.walk.used > nb + 1) (h2 : r.walk.used ≠ nb + 1)
    (h3 : (r.walk.next tt false).1 = r.k0) (h4 : (r.walk.next tt false).2.used ≠ nb + 1)
    (h5 : ((r.walk.next tt false).2.next tt false).2.used ≠ nb + 1)
    (h6 : ((r.walk.next tt false).2.next tt false).1 = r.k0)
    (h7 : (((r.walk.next tt false).2.next tt false).2.next tt false).2.used ≠ nb + 1)
    (h8 : (((r.walk.next tt false).2.next tt false).2.next tt false).1 = r.k0) :
    fastLoop tt nb (fuel + 1) .newRun r = fastLoop tt nb fuel .top
      { r with ch := r.k0,
               walk := (((((r.walk.next tt false).2.next tt false).2.next tt false).2.next tt
                 false).2.next tt false).2,
               len := ((((r.walk.next tt false).2.next tt false).2.next tt false).2.next tt
                 false).1.toNat + 4,
               k0 := (((((r.walk.next tt false).2.next tt false).2.next tt false).2.next tt
                 false).2.next tt false).1 } := by
  simp only [fastLoop, h1, h2, beq_iff_eq, ite_false, bne_iff_ne, ne_eq, h3, not_true_eq_false, h4,
    h5, h6, h7, h8, ite_true]

end

/-! ### The C side -/

/-- Node of each entry of `fastLoop`. -/
def enode : Entry → Nat
  | .top => 41
  | .oneLeft => 45
  | .newRun => 47

/-- The part of the measure that goes down along a pass without a read of the walk. -/
def erank : Entry → Nat
  | .top => 2
  | .oneLeft => 1
  | .newRun => 0

/-- The slots at each entry. -/
def PE (c : Ctx) : Entry → St → Regs → Prop
  | .top => P41 c
  | .oneLeft => P45 c
  | .newRun => P47 c

/-- The bounds the loop keeps: the walk inside `tt` and at most two steps past the block's end,
the run's length an `Int32`, and the room as `avail_out` at the call less what was written. -/
structure Inv (c : Ctx) (r : Regs) : Prop where
  tp : r.walk.tPos < c.tt.size
  used : r.walk.used ≤ c.nb + 2
  len : r.len < 2 ^ 31
  room : r.out.size + r.avail = c.av

/-- What the C code does at the loop's exits, for `fastLoop`'s result `res`: `return_notr` with
the registers `res.1` (`ok`), or `return True` (`bad`). -/
structure Exits (env : Env) (c : Ctx) (rb : BitVec 8) (s0 : GlobalState) (f0 : Fl)
    (Q : Ret → GlobalState → Prop) (res : Regs × Bool) : Prop where
  ok : res.2 = false → ∀ st' s', FK c st' → P64 c st' res.1 → Inv c res.1 →
    M c rb s0 s' { f0 with out := res.1.out } → Ends env 64 st' s' Q
  bad : res.2 = true → ∀ st' s', st' 35 = PoisonOr.value (BitVec.ofInt 8 1) →
    M c rb s0 s' { f0 with out := res.1.out } → Ends env 67 st' s' Q

theorem P47.keep {c : Ctx} {st st' : St} {r : Regs} {l : List Nat} (h : P47 c st r)
    (hk : Keeps st st' l)
    (hl : 20 ∉ l ∧ 21 ∉ l ∧ 22 ∉ l ∧ 23 ∉ l ∧ 24 ∉ l ∧ 25 ∉ l ∧ 26 ∉ l) : P47 c st' r :=
  ⟨(hk.get hl.1).trans h.tp, (hk.get hl.2.1).trans h.nx, (hk.get hl.2.2.1).trans h.k0,
    (hk.get hl.2.2.2.1).trans h.us, (hk.get hl.2.2.2.2.1).trans h.ch,
    (hk.get hl.2.2.2.2.2.1).trans h.cr, (hk.get hl.2.2.2.2.2.2).trans h.av⟩

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 : GlobalState} {f0 : Fl}
  {Q : Ret → GlobalState → Prop}

/-- The inner loop (nodes 42 to 44, `bzlib.c:612-620`) writes `m = min (len - 1) avail` bytes of
the run, then leaves for `return_notr` (no room left) or `s_state_out_len_eq_one`. -/
theorem inner (hc : c.Ok) : ∀ (m : Nat) (r : Regs) (st : St) (s : GlobalState),
    m = min (r.len - 1) r.avail → 1 ≤ r.len → r.len < 2 ^ 31 → r.avail < 2 ^ 32 →
    r.out.size + r.avail ≤ c.av → FK c st → P42 c st r → M c rb s0 s { f0 with out := r.out } →
    ((r.write m).avail = 0 → ∀ st' s', FK c st' → P64 c st' (r.write m) →
      M c rb s0 s' { f0 with out := (r.write m).out } → Ends env 64 st' s' Q) →
    ((r.write m).avail ≠ 0 → ∀ st' s', FK c st' → P45 c st' (r.write m) →
      M c rb s0 s' { f0 with out := (r.write m).out } → Ends env 45 st' s' Q) →
    Ends env 42 st s Q
  | 0, r, st, s, hm, h1, hl, ha, _, hF, hP, hM, k64, k45 => by
    rw [Regs.write_zero] at k64 k45
    refine e42 hF hP ha (fun h0 st' hF' hP' => k64 h0 st' s hF' hP' hM) (fun h0 st' hF' hP' => ?_)
    refine e43 hF' hP' hl (fun _ st'' hF'' hP'' => k45 h0 st'' s hF'' hP'' hM) (fun h1' _ _ _ => ?_)
    exfalso; omega
  | m + 1, r, st, s, hm, h1, hl, ha, hroom, hF, hP, hM, k64, k45 => by
    refine e42 hF hP ha (fun h0 _ _ _ => ?_) (fun h0 st' hF' hP' => ?_)
    · exfalso; omega
    refine e43 hF' hP' hl (fun h1' _ _ _ => ?_) (fun h1' st'' hF'' hP'' => ?_)
    · exfalso; omega
    refine e44 hc hF'' hP'' hM hroom (by omega) (by omega) hl ha (fun st3 s3 hF3 hP3 hM3 => ?_)
    rw [← Regs.write_succ] at k64 k45
    have e1 : (r.write 1).len = r.len - 1 := rfl
    have e2 : (r.write 1).avail = r.avail - 1 := rfl
    have e3 : (r.write 1).out.size = r.out.size + 1 := by
      simp only [Regs.write_one, ByteArray.size_push]
    exact inner hc m (r.write 1) st3 s3 (by omega) (by omega) (by omega) (by omega) (by omega)
      hF3 hP3 hM3 k64 k45

/-- `fastLoop`'s `.top` pass (`bzlib.c:611-620`). -/
theorem step_top (hc : c.Ok) (G : c.Good) {fuel : Nat}
    (IH : ∀ (e : Entry) (r : Regs) (st : St) (s : GlobalState),
      erank e + 3 * (c.nb + 2 - r.walk.used) < fuel → Inv c r → FK c st → PE c e st r →
      M c rb s0 s { f0 with out := r.out } → Exits env c rb s0 f0 Q (fastLoop c.tt c.nb fuel e r) →
      Ends env (enode e) st s Q)
    {r : Regs} {st : St} {s : GlobalState}
    (hfuel : 2 + 3 * (c.nb + 2 - r.walk.used) < fuel + 1) (hI : Inv c r) (hF : FK c st)
    (hP : P41 c st r) (hM : M c rb s0 s { f0 with out := r.out })
    (hX : Exits env c rb s0 f0 Q (fastLoop c.tt c.nb (fuel + 1) .top r)) :
    Ends env 41 st s Q := by
  have hav := G.av; have hroom := hI.room; have hl := hI.len
  refine e41 hF hP hI.len (fun hpos st' hF' hP' => ?_) (fun h0 st' hF' hP' => ?_)
  · rw [fl_top hpos] at hX
    have e1 : (r.write (min (r.len - 1) r.avail)).len = r.len - min (r.len - 1) r.avail := rfl
    have e2 : (r.write (min (r.len - 1) r.avail)).avail = r.avail - min (r.len - 1) r.avail := rfl
    have e4 : (r.write (min (r.len - 1) r.avail)).walk = r.walk := rfl
    have e3 : ∀ n, (r.write n).out.size = r.out.size + n := fun n => Regs.write_size r n
    have hI' : Inv c (r.write (min (r.len - 1) r.avail)) :=
      ⟨by rw [e4]; exact hI.tp, by rw [e4]; exact hI.used, by omega, by rw [e3]; omega⟩
    refine inner hc _ r st' s rfl (by omega) hI.len (by omega) (by omega) hF' hP' hM
      (fun h0 st'' s'' hF'' hP'' hM'' => ?_) (fun h0 st'' s'' hF'' hP'' hM'' => ?_)
    · simp only [h0, beq_self_eq_true, ite_true] at hX
      exact hX.ok rfl st'' s'' hF'' hP'' hI' hM''
    · simp only [beq_iff_eq, h0, ite_false] at hX
      exact IH .oneLeft _ st'' s'' (by simp only [erank]; rw [e4]; omega) hI' hF'' hP'' hM'' hX
  · rw [fl_top0 h0] at hX
    exact IH .newRun r st' s (by simp only [erank]; omega) hI hF' hP' hM hX

/-- `fastLoop`'s `.oneLeft` pass (`bzlib.c:621-630`). -/
theorem step_oneLeft (hc : c.Ok) (G : c.Good) {fuel : Nat}
    (IH : ∀ (e : Entry) (r : Regs) (st : St) (s : GlobalState),
      erank e + 3 * (c.nb + 2 - r.walk.used) < fuel → Inv c r → FK c st → PE c e st r →
      M c rb s0 s { f0 with out := r.out } → Exits env c rb s0 f0 Q (fastLoop c.tt c.nb fuel e r) →
      Ends env (enode e) st s Q)
    {r : Regs} {st : St} {s : GlobalState}
    (hfuel : 1 + 3 * (c.nb + 2 - r.walk.used) < fuel + 1) (hI : Inv c r) (hF : FK c st)
    (hP : P45 c st r) (hM : M c rb s0 s { f0 with out := r.out })
    (hX : Exits env c rb s0 f0 Q (fastLoop c.tt c.nb (fuel + 1) .oneLeft r)) :
    Ends env 45 st s Q := by
  have hav := G.av; have hroom := hI.room
  refine e45 hF hP (by omega) (fun h0 st' hF' hP' => ?_) (fun h0 st' hF' hP' => ?_)
  · rw [fl_one0 h0] at hX
    exact hX.ok rfl st' s hF' hP' ⟨hI.tp, hI.used, by show 1 < 2 ^ 31; omega, hI.room⟩ hM
  · refine e46 hc hF' hP' hM (by omega) (by omega) (by omega) (fun st'' s'' hF'' hP'' hM'' => ?_)
    rw [fl_one h0] at hX
    exact IH .newRun
      { r with
        out := r.out.push r.ch
        crc := Crc.updateByte r.crc r.ch
        avail := r.avail - 1 } st'' s'' (by simp only [erank]; omega)
      ⟨hI.tp, hI.used, hI.len, by simp only [ByteArray.size_push]; omega⟩ hF'' hP'' hM'' hX

@[simp] theorem next_used (tt : Array UInt32) (w : Walk) : (w.next tt false).2.used = w.used + 1 :=
  rfl

/-- `fastLoop`'s `.newRun` pass (`bzlib.c:632-660`): the end of the block, then up to five reads
of the walk. -/
theorem step_newRun (hc : c.Ok) (G : c.Good) {fuel : Nat}
    (IH : ∀ (e : Entry) (r : Regs) (st : St) (s : GlobalState),
      erank e + 3 * (c.nb + 2 - r.walk.used) < fuel → Inv c r → FK c st → PE c e st r →
      M c rb s0 s { f0 with out := r.out } → Exits env c rb s0 f0 Q (fastLoop c.tt c.nb fuel e r) →
      Ends env (enode e) st s Q)
    {r : Regs} {st : St} {s : GlobalState}
    (hfuel : 3 * (c.nb + 2 - r.walk.used) < fuel + 1) (hI : Inv c r) (hF : FK c st)
    (hP : P47 c st r) (hM : M c rb s0 s { f0 with out := r.out })
    (hX : Exits env c rb s0 f0 Q (fastLoop c.tt c.nb (fuel + 1) .newRun r)) :
    Ends env 47 st s Q := by
  have hnb := G.nb; have hu0 := hI.used; have ht0 := hI.tp; have hl0 := hI.len
  have hroom := hI.room
  refine e47 hF hP.us (by omega) (by omega) (fun hgt st1 h35 _ => ?_) (fun h1 st1 hk1 => ?_)
  · rw [fl_gt hgt] at hX
    exact hX.bad rfl st1 s h35 hM
  refine e48 (hF.keep hk1 (by decide)) (hP.keep hk1 (by decide)) (by omega) (by omega)
    (fun heq st2 hF2 hP2 => ?_) (fun h2 st2 hk2 => ?_)
  · rw [fl_end heq] at hX
    exact hX.ok rfl st2 s hF2 hP2 ⟨hI.tp, hI.used, by show 0 < 2 ^ 31; omega, hI.room⟩ hM
  have hK2 := hk1.trans hk2
  refine e49 G (hF.keep hK2 (by decide)) (hP.keep hK2 (by decide)).k0
    (hP.keep hK2 (by decide)).tp ht0 (fun st3 h60 hk3 => ?_)
  have hK3 := hK2.trans hk3
  have ht1 : (r.walk.next c.tt false).2.tPos < c.tt.size := G.links _ ht0
  refine e50 hc hM G (hF.keep hK3 (by decide)) (hP.keep hK3 (by decide)).tp
    (hP.keep hK3 (by decide)).us (hP.keep hK3 (by decide)).k0 ht0 (by omega)
    (fun hne1 st4 h47 h49 h48 hk4 => ?_) (fun heq1 st4 h47 h49 h48 hk4 => ?_)
  · -- `k1 != c_k0`: on to `s_state_out_len_eq_one` with `c_k0 = k1`
    have hK4 := hK3.trans hk4
    have hP4 := hP.keep hK4 (by decide)
    refine e51 (r' := { r with ch := r.k0, walk := (r.walk.next c.tt false).2, k0 := (r.walk.next c.tt false).1 })
      (hF.keep hK4 (by decide)) h47 h49 hP4.nx h48 ((hk4.get (by decide)).trans h60) hP4.cr hP4.av
      (fun st5 hF5 hP5 => ?_)
    rw [fl_c (tt := c.tt) h1 h2 hne1] at hX
    refine IH .oneLeft _ st5 s ?_ ?_ hF5 hP5 hM hX
    · simp only [erank, next_used]; omega
    · exact ⟨ht1, by simp only [next_used]; omega, hI.len, hI.room⟩
  have hK4 := hK3.trans hk4
  have hP4 := hP.keep hK4 (by decide)
  have h60' := (hk4.get (by decide)).trans h60
  refine e52 (r' := { r with ch := r.k0, walk := (r.walk.next c.tt false).2 }) (hF.keep hK4 (by decide))
    (by simp only [next_used]; omega) (by omega) h48 h49 hP4.nx hP4.k0 h60' hP4.cr hP4.av
    (fun heq2 st5 hF5 hP5 => ?_) (fun hne2 st5 hk5 => ?_)
  · -- the block ends after one byte
    rw [fl_d (tt := c.tt) h1 h2 heq1 heq2] at hX
    refine IH .oneLeft _ st5 s ?_ ?_ hF5 hP5 hM hX
    · simp only [erank, next_used]; omega
    · exact ⟨ht1, by simp only [next_used]; omega, hI.len, hI.room⟩
  have hne2' : r.walk.used + 1 ≠ c.nb + 1 := hne2
  have hK5 := hK4.trans hk5
  refine e53 G (hF.keep hK5 (by decide)) ((hk5.get (by decide)).trans h49) ht1
    (fun st6 hk6 => ?_)
  have hK6 := hK5.trans hk6
  have hk46 := hk5.trans hk6
  have hP6 := hP.keep hK6 (by decide)
  have h60'' := (hk46.get (by decide)).trans h60'
  have ht2 : ((r.walk.next c.tt false).2.next c.tt false).2.tPos < c.tt.size := G.links _ ht1
  refine e54 (r' := { r with ch := r.k0, walk := ((r.walk.next c.tt false).2.next c.tt false).2, len := 2 }) hc hM G
    (hF.keep hK6 (by decide)) ((hk46.get (by decide)).trans h49)
    ((hk46.get (by decide)).trans h48) ht1 (by omega) (by omega) hP6.nx hP6.k0 h60'' hP6.cr
    hP6.av rfl rfl rfl (fun heq3 st7 hF7 hP7 => ?_) (fun hne3 st7 h51 h52 h50 hk7 => ?_)
  · -- the block ends after two bytes
    rw [fl_e (tt := c.tt) h1 h2 heq1 hne2 heq3] at hX
    refine IH .top _ st7 s ?_ ?_ hF7 hP7 hM hX
    · simp only [erank, next_used]; omega
    · exact ⟨ht2, by simp only [next_used]; omega, by show 2 < 2 ^ 31; omega, hI.room⟩
  have hK7 := hK6.trans hk7
  have hP7 := hP.keep hK7 (by decide)
  have h60₇ := (hk7.get (by decide)).trans h60''
  refine e55 (b := ((r.walk.next c.tt false).2.next c.tt false).1) (k := r.k0) h51 hP7.k0 (fun hne4 => ?_) (fun heq4 => ?_)
  · -- `k1 != c_k0` at the second byte
    refine e56 (r' := { r with ch := r.k0, walk := ((r.walk.next c.tt false).2.next c.tt false).2, len := 2, k0 := ((r.walk.next c.tt false).2.next c.tt false).1 })
      (hF.keep hK7 (by decide)) h51 h52 hP7.nx h50 h60₇ hP7.cr hP7.av rfl
      (fun st8 hF8 hP8 => ?_)
    rw [fl_f (tt := c.tt) h1 h2 heq1 hne2 hne3 hne4] at hX
    refine IH .top _ st8 s ?_ ?_ hF8 hP8 hM hX
    · simp only [erank, next_used]; omega
    · exact ⟨ht2, by simp only [next_used]; omega, by show 2 < 2 ^ 31; omega, hI.room⟩
  have hne3' : r.walk.used + 1 + 1 ≠ c.nb + 1 := hne3
  refine e57 G (hF.keep hK7 (by decide)) h52 ht2 (fun st8 hk8 => ?_)
  have hK8 := hK7.trans hk8
  have hP8 := hP.keep hK8 (by decide)
  have h60₈ := (hk8.get (by decide)).trans h60₇
  have ht3 : (((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.tPos < c.tt.size := G.links _ ht2
  refine e58 (r' := { r with ch := r.k0, walk := (((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2, len := 3 }) hc hM G
    (hF.keep hK8 (by decide)) ((hk8.get (by decide)).trans h52) ((hk8.get (by decide)).trans h50)
    ht2 (by omega) (by omega) hP8.nx hP8.k0 h60₈ hP8.cr hP8.av rfl rfl rfl
    (fun heq5 st9 hF9 hP9 => ?_) (fun hne5 st9 h54 h55 h53 hk9 => ?_)
  · -- the block ends after three bytes
    rw [fl_g (tt := c.tt) h1 h2 heq1 hne2 hne3 heq4 heq5] at hX
    refine IH .top _ st9 s ?_ ?_ hF9 hP9 hM hX
    · simp only [erank, next_used]; omega
    · exact ⟨ht3, by simp only [next_used]; omega, by show 3 < 2 ^ 31; omega, hI.room⟩
  have hK9 := hK8.trans hk9
  have hP9 := hP.keep hK9 (by decide)
  have h60₉ := (hk9.get (by decide)).trans h60₈
  refine e59 (b := (((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).1) (k := r.k0) h54 hP9.k0 (fun hne6 => ?_) (fun heq6 => ?_)
  · -- `k1 != c_k0` at the third byte
    refine e60 (r' := { r with ch := r.k0, walk := (((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2, len := 3, k0 := (((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).1 })
      (hF.keep hK9 (by decide)) h54 h55 hP9.nx h53 h60₉ hP9.cr hP9.av rfl
      (fun st10 hF10 hP10 => ?_)
    rw [fl_h (tt := c.tt) h1 h2 heq1 hne2 hne3 heq4 hne5 hne6] at hX
    refine IH .top _ st10 s ?_ ?_ hF10 hP10 hM hX
    · simp only [erank, next_used]; omega
    · exact ⟨ht3, by simp only [next_used]; omega, by show 3 < 2 ^ 31; omega, hI.room⟩
  have hne5' : r.walk.used + 1 + 1 + 1 ≠ c.nb + 1 := hne5
  refine e61 G (hF.keep hK9 (by decide)) h55 ht3 (fun st10 hk10 => ?_)
  have hK10 := hK9.trans hk10
  have ht4 : ((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).2.tPos < c.tt.size := G.links _ ht3
  refine e62 hc hM G (hF.keep hK10 (by decide)) ((hk10.get (by decide)).trans h55)
    ((hk10.get (by decide)).trans h53) ht3 (by omega) (fun st11 h56 h57 h59 hk11 => ?_)
  have hK11 := hK10.trans hk11
  have hP11 := hP.keep hK11 (by decide)
  have h60₁₁ := ((hk10.trans hk11).get (by decide)).trans h60₉
  have ht5 : (((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).2.tPos < c.tt.size := G.links _ ht4
  refine e63 (r' := { r with ch := r.k0, walk := (((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).2, len := ((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).1.toNat + 4, k0 := (((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).1 }) hc hM G
    (hF.keep hK11 (by decide)) h56 h57 ht4 (by omega) hP11.nx h59 h60₁₁ hP11.cr hP11.av rfl rfl
    rfl (fun st12 hF12 hP12 => ?_)
  -- a run of four and its count
  rw [fl_i (tt := c.tt) h1 h2 heq1 hne2 hne3 heq4 hne5 heq6] at hX
  refine IH .top _ st12 s ?_ ?_ hF12 hP12 hM hX
  · simp only [erank, next_used]; omega
  · have := ((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).1.toNat_lt
    exact ⟨ht5, by simp only [next_used]; omega, by show ((((r.walk.next c.tt false).2.next c.tt false).2.next c.tt false).2.next c.tt false).1.toNat + 4 < 2 ^ 31; omega, hI.room⟩

/-- The plain loop is `fastLoop`: from an entry `e` with the registers `r`, the C code goes
where `fastLoop c.tt c.nb fuel e r` ends (`Exits`), given enough fuel. -/
theorem loop (hc : c.Ok) (G : c.Good) : ∀ (fuel : Nat) (e : Entry) (r : Regs) (st : St)
    (s : GlobalState),
    erank e + 3 * (c.nb + 2 - r.walk.used) < fuel → Inv c r → FK c st → PE c e st r →
    M c rb s0 s { f0 with out := r.out } → Exits env c rb s0 f0 Q (fastLoop c.tt c.nb fuel e r) →
    Ends env (enode e) st s Q
  | 0, _, _, _, _, hfuel, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, .top, _, _, _, hfuel, hI, hF, hP, hM, hX =>
    step_top hc G (loop hc G fuel) hfuel hI hF hP hM hX
  | fuel + 1, .oneLeft, _, _, _, hfuel, hI, hF, hP, hM, hX =>
    step_oneLeft hc G (loop hc G fuel) hfuel hI hF hP hM hX
  | fuel + 1, .newRun, _, _, _, hfuel, hI, hF, hP, hM, hX =>
    step_newRun hc G (loop hc G fuel) (by simpa [erank] using hfuel) hI hF hP hM hX

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

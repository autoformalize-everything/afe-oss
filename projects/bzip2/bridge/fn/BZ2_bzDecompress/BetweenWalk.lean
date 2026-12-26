import fn.unRLE_obuf_to_output_FAST.RandWalk
import Bzip2.Oracle.Stream.Decompress.Output

/-!
# The bounds of the walk, over one output call

Both output functions assume bounds on the walk's state (`Hyps.tposLt`, `usedLe`, `lenLt`,
`rnLt`, `rtLt`). `run_bounds`: one call of the Oracle's output loop (`Output.run`,
`bzlib.c:536-804`) keeps them, on a table whose links are all below `nblock`, and changes neither
the table nor `nblock`, `randomised` and `storedCrc` (`run_fixed`). Nothing here is about memory.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-- Every link of the table is below `nb` (`bzlib_private.h:446`, `477`). -/
def LinksLt (tt : Array UInt32) (nb : Nat) : Prop := ∀ i < nb, (tt[i]! >>> 8).toNat < nb

/-- A walk inside the block, with the mask of a randomised block in range. -/
structure WalkOk (nb : Nat) (rnd : Bool) (w : Walk) : Prop where
  tpos : w.tPos < nb
  rn : rnd = true → w.rand.rNToGo < 2 ^ 31
  rt : rnd = true → w.rand.rTPos < 512

/-- What the loops keep of their registers. -/
structure RegsOk (nb : Nat) (rnd : Bool) (r : Regs) : Prop where
  walk : WalkOk nb rnd r.walk
  used : r.walk.used ≤ nb + 2
  len : r.len < 2 ^ 31

/-- One step of the walk (`bzlib_private.h:444-449`, `bzlib.c:565-566`). -/
theorem walk_step {tt nb rnd w} (hl : LinksLt tt nb) (h : WalkOk nb rnd w) :
    WalkOk nb rnd (w.next tt rnd).2 ∧ (w.next tt rnd).2.used = w.used + 1 := by
  have ht := hl w.tPos h.tpos
  cases rnd with
  | false =>
    refine ⟨⟨?_, nofun, nofun⟩, ?_⟩
    · simpa [Walk.next] using ht
    · simp [Walk.next]
  | true =>
    have f := Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.next_fields tt w
    have b := Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.next_bounds tt w (h.rn rfl) (h.rt rfl)
    exact ⟨⟨by rw [f.1]; exact ht, fun _ => b.1, fun _ => b.2⟩, f.2⟩

theorem RegsOk.write {nb rnd r} (h : RegsOk nb rnd r) (n : Nat) : RegsOk nb rnd (r.write n) :=
  ⟨h.walk, h.used, Nat.lt_of_le_of_lt (Nat.sub_le r.len n) h.len⟩

/-- Plain-small, randomised-small and randomised-fast (`bzlib.c:712-757`, `761-801`). -/
theorem smallLoop_ok {tt nb rnd} (hl : LinksLt tt nb) :
    ∀ fuel r, RegsOk nb rnd r → RegsOk nb rnd (smallLoop tt rnd nb fuel r).1 := by
  intro fuel
  induction fuel with
  | zero => exact fun r h => h
  | succ fuel ih =>
    intro r h
    unfold smallLoop
    have h1 := h.write (min r.len r.avail)
    generalize r.write (min r.len r.avail) = r1 at h1 ⊢
    dsimp only
    split
    · exact h1
    split
    · exact h1
    split
    · exact h1
    rename_i _ hne hgt
    have hu : r1.walk.used ≤ nb := by
      simp only [beq_iff_eq] at hne
      omega
    have s1 := walk_step hl h1.walk
    generalize r1.walk.next tt rnd = p1 at s1 ⊢
    obtain ⟨k1, w1⟩ := p1
    dsimp only at s1 ⊢
    split
    · exact ih _ ⟨s1.1, by dsimp only; omega, by dsimp only; omega⟩
    split
    · exact ih _ ⟨s1.1, by dsimp only; omega, by dsimp only; omega⟩
    rename_i e1 _
    have u1 : w1.used ≤ nb := by
      simp only [beq_iff_eq] at e1
      omega
    have s2 := walk_step hl s1.1
    generalize w1.next tt rnd = p2 at s2 ⊢
    obtain ⟨k2, w2⟩ := p2
    dsimp only at s2 ⊢
    split
    · exact ih _ ⟨s2.1, by dsimp only; omega, by dsimp only; omega⟩
    split
    · exact ih _ ⟨s2.1, by dsimp only; omega, by dsimp only; omega⟩
    rename_i e2 _
    have u2 : w2.used ≤ nb := by
      simp only [beq_iff_eq] at e2
      omega
    have s3 := walk_step hl s2.1
    generalize w2.next tt rnd = p3 at s3 ⊢
    obtain ⟨k3, w3⟩ := p3
    dsimp only at s3 ⊢
    split
    · exact ih _ ⟨s3.1, by dsimp only; omega, by dsimp only; omega⟩
    split
    · exact ih _ ⟨s3.1, by dsimp only; omega, by dsimp only; omega⟩
    rename_i e3 _
    have u3 : w3.used ≤ nb := by
      simp only [beq_iff_eq] at e3
      omega
    have s4 := walk_step hl s3.1
    generalize w3.next tt rnd = p4 at s4 ⊢
    obtain ⟨k4, w4⟩ := p4
    dsimp only at s4 ⊢
    have s5 := walk_step hl s4.1
    generalize w4.next tt rnd = p5 at s5 ⊢
    obtain ⟨k5, w5⟩ := p5
    dsimp only at s5 ⊢
    have := k4.toNat_lt
    exact ih _ ⟨s5.1, by dsimp only; omega, by dsimp only; omega⟩

/-- Plain-fast (`bzlib.c:589-680`). -/
theorem fastLoop_ok {tt nb} (hl : LinksLt tt nb) :
    ∀ fuel e r, RegsOk nb false r → RegsOk nb false (fastLoop tt nb fuel e r).1 := by
  intro fuel
  induction fuel with
  | zero => exact fun e r h => by unfold fastLoop; exact h
  | succ fuel ih =>
    intro e r h
    cases e with
    | top =>
      unfold fastLoop
      have h1 := h.write (min (r.len - 1) r.avail)
      generalize r.write (min (r.len - 1) r.avail) = r1 at h1 ⊢
      dsimp only
      split
      · split
        · exact h1
        · exact ih _ _ h1
      · exact ih _ _ h
    | oneLeft =>
      unfold fastLoop
      split
      · exact ⟨h.walk, h.used, by dsimp only; omega⟩
      · generalize emit r.out r.crc r.ch 1 = q
        obtain ⟨out, crc⟩ := q
        exact ih _ _ ⟨h.walk, h.used, h.len⟩
    | newRun =>
      unfold fastLoop
      split
      · exact h
      split
      · exact ⟨h.walk, h.used, by dsimp only; omega⟩
      rename_i hgt hne
      have hu : r.walk.used ≤ nb := by
        simp only [beq_iff_eq] at hne
        omega
      dsimp only
      have s1 := walk_step hl h.walk
      generalize r.walk.next tt false = p1 at s1 ⊢
      obtain ⟨k1, w1⟩ := p1
      dsimp only at s1 ⊢
      have hlen := h.len
      split
      · exact ih _ _ ⟨s1.1, by dsimp only; omega, by dsimp only; omega⟩
      split
      · exact ih _ _ ⟨s1.1, by dsimp only; omega, by dsimp only; omega⟩
      rename_i _ e1
      have u1 : w1.used ≤ nb := by
        simp only [beq_iff_eq] at e1
        omega
      have s2 := walk_step hl s1.1
      generalize w1.next tt false = p2 at s2 ⊢
      obtain ⟨k2, w2⟩ := p2
      dsimp only at s2 ⊢
      split
      · exact ih _ _ ⟨s2.1, by dsimp only; omega, by dsimp only; omega⟩
      split
      · exact ih _ _ ⟨s2.1, by dsimp only; omega, by dsimp only; omega⟩
      rename_i e2 _
      have u2 : w2.used ≤ nb := by
        simp only [beq_iff_eq] at e2
        omega
      have s3 := walk_step hl s2.1
      generalize w2.next tt false = p3 at s3 ⊢
      obtain ⟨k3, w3⟩ := p3
      dsimp only at s3 ⊢
      split
      · exact ih _ _ ⟨s3.1, by dsimp only; omega, by dsimp only; omega⟩
      split
      · exact ih _ _ ⟨s3.1, by dsimp only; omega, by dsimp only; omega⟩
      rename_i e3 _
      have u3 : w3.used ≤ nb := by
        simp only [beq_iff_eq] at e3
        omega
      have s4 := walk_step hl s3.1
      generalize w3.next tt false = p4 at s4 ⊢
      obtain ⟨k4, w4⟩ := p4
      dsimp only at s4 ⊢
      have s5 := walk_step hl s4.1
      generalize w4.next tt false = p5 at s5 ⊢
      obtain ⟨k5, w5⟩ := p5
      dsimp only at s5 ⊢
      have := k4.toNat_lt
      exact ih _ _ ⟨s5.1, by dsimp only; omega, by dsimp only; omega⟩

/-- An output call changes only the walk and the run being written. -/
theorem run_fixed (small : Bool) (o : State) (A : Nat) :
    (run small o A).state.tt = o.tt ∧ (run small o A).state.randomised = o.randomised ∧
      (run small o A).state.nblock = o.nblock ∧ (run small o A).state.storedCrc = o.storedCrc := by
  unfold run
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **An output call keeps the walk's bounds**, whatever the room. -/
theorem run_bounds (small : Bool) (o : State) (A : Nat) (hl : LinksLt o.tt o.nblock)
    (hw : WalkOk o.nblock o.randomised o.walk) (hu : o.walk.used ≤ o.nblock + 2)
    (hn : o.stateOutLen < 2 ^ 31) :
    WalkOk o.nblock o.randomised (run small o A).state.walk ∧
      (run small o A).state.walk.used ≤ o.nblock + 2 ∧
      (run small o A).state.stateOutLen < 2 ^ 31 := by
  unfold run
  dsimp only
  have h : RegsOk o.nblock o.randomised
      { len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
        avail := A, out := ByteArray.empty } := ⟨hw, hu, hn⟩
  split
  · have k := smallLoop_ok hl (o.nblock + 4) _ h
    exact ⟨k.walk, k.used, k.len⟩
  · rename_i hs
    have er : o.randomised = false := by
      cases e : o.randomised
      · rfl
      · simp [e] at hs
    rw [er] at h hw ⊢
    have k := fastLoop_ok hl (3 * o.nblock + 12) .top _ h
    split
    · exact ⟨hw, hu, hn⟩
    · exact ⟨k.walk, k.used, k.len⟩

end Bzip2.Bridge.Fn.BZ2_bzDecompress

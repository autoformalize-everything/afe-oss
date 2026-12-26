import fn.BZ2_bzDecompress.Count

/-!
# `BZ2_bzDecompress`: the Oracle's input and allocator over a call

No memory and no lifted code. Over the passes of one call (`Decompress.loop`):

* the input buffer stays the same;
* every allocation the Oracle counts is a block array that exists: `allocated p` is the number of
  block arrays of the parser state `p` (`decompress.c:211-220`), and the live allocations go up by
  as many as `allocated` does. If one of the two small-mode allocations fails, the array of the
  other one still exists and is counted.

`Later` says both, and `loop_later` is the theorem. The parser must have no block arrays while it
is at a label up to the level byte (`Fresh`), as the parser's invariant says (`Inv.noArrays`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Bridge.Fn.BZ2_decompress (idx kept kept_fields kept_of_arm late_of_arm)
open Bzip2.Proofs.StreamInvariance.Resume.Arms (nb cont)
open Bzip2.Proofs.StreamInvariance.Resume.Call (filled filled_eq filled_alloc arm_run)
open Bzip2.Proofs.StreamInvariance.Resume.Cont (cont_frame)
open Bzip2.Proofs.StreamInvariance.Resume.Run (go_zero go_succ run_iff)

/-- How many block arrays exist. -/
def allocated (p : Machine.State) : Nat := p.hasTt.toNat + p.hasLl16.toNat + p.hasLl4.toNat

/-- `p'` is `p` later in the same call: the same input, and the live allocations have gone up with
the block arrays. -/
structure Later (p p' : Machine.State) : Prop where
  inp : p'.inp = p.inp
  allocs : p'.alloc.live + allocated p = p.alloc.live + allocated p'

theorem Later.refl (p : Machine.State) : Later p p := ⟨rfl, rfl⟩

theorem Later.trans {a b c : Machine.State} (h : Later a b) (k : Later b c) : Later a c :=
  ⟨k.inp.trans h.inp, by have := h.allocs; have := k.allocs; omega⟩

theorem later_of_kept {p p' : Machine.State} (h : kept p' = kept p) : Later p p' := by
  obtain ⟨-, h1, h2, h3, -, h4, h5, -⟩ := kept_fields h
  exact ⟨h5, by unfold allocated; rw [h1, h2, h3, h4]⟩

/-- Before the level byte no block array exists. -/
def NoArrays (pc : Pc) (p : Machine.State) : Prop :=
  idx pc ≤ 3 → p.hasTt = false ∧ p.hasLl16 = false ∧ p.hasLl4 = false

theorem live_take (a a' : Alloc) (h : a.take = some a') : a'.live = a.live + 1 := by
  unfold Alloc.take at h
  split at h <;> cases h <;> rfl

/-- The level byte (`decompress.c:206-220`). -/
theorem magic4_later {p p' : Machine.State} {r : Except Ret Pc} (nil : NoArrays .magic4 p)
    (h : (Parser.arm .magic4).run.run p = (r, p')) : Later p p' := by
  obtain ⟨n1, n2, n3⟩ := nil (by decide)
  have e := filled_eq .magic4 p
  have f1 : (filled .magic4 p).hasTt = false := (congrArg Machine.State.hasTt e).trans n1
  have f2 : (filled .magic4 p).hasLl16 = false := (congrArg Machine.State.hasLl16 e).trans n2
  have f3 : (filled .magic4 p).hasLl4 = false := (congrArg Machine.State.hasLl4 e).trans n3
  have f4 : (filled .magic4 p).alloc = p.alloc := filled_alloc .magic4 p
  have f5 : (filled .magic4 p).inp = p.inp := by
    have := congrArg Machine.State.inp e
    exact this
  rw [arm_run] at h
  split at h
  · obtain ⟨i, -⟩ := cont_frame h
    refine ⟨i.trans f5, ?_⟩
    generalize filled .magic4 p = q at h f1 f2 f3 f4
    have l1 := live_take q.alloc
    have l2 : ∀ a a' : Alloc, a.take = some a' → a'.live = a.live + 1 := live_take
    have run : ∀ {α β : Type} (x : Machine.M α) (f : α → Machine.M β) (m : Machine.State),
        (x >>= f).run.run m = (match x.run.run m with
          | (.ok a, m1) => (f a).run.run m1
          | (.error e, m1) => (.error e, m1)) :=
      Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind
    have stopped : ∀ {α : Type} (r : Ret) (m : Machine.State),
        (Machine.stop r : Machine.M α).run.run m = (.error r, m) := fun _ _ => rfl
    have done : ∀ {α : Type} (a : α) (m : Machine.State),
        (pure a : Machine.M α).run.run m = (.ok a, m) := fun _ _ => rfl
    have set : ∀ {α : Type} (f : Machine.State → α × Machine.State) (m : Machine.State),
        (modifyGet f : Machine.M α).run.run m = (.ok (f m).1, (f m).2) := fun _ _ => rfl
    have set' : ∀ (f : Machine.State → Machine.State) (m : Machine.State),
        (modify f : Machine.M PUnit).run.run m = (.ok ⟨⟩, f m) := fun _ _ => rfl
    have read : ∀ {α : Type} (f : Machine.State → α) (m : Machine.State),
        (Machine.gets f : Machine.M α).run.run m = (.ok (f m), m) := fun _ _ => rfl
    unfold allocated
    rw [n1, n2, n3, ← f4]
    simp only [cont] at h
    split at h
    · simp only [run, stopped] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      rw [f1, f2, f3]
    · simp only [run, set', read] at h
      split at h
      · simp only [run, set] at h
        rcases t1 : q.alloc.take with _ | a1
        · rcases t2 : q.alloc.afterFailure.take with _ | a2 <;>
            simp only [t1, t2, Bool.false_and, Bool.not_false, ↓reduceIte, stopped, run] at h <;>
            obtain ⟨-, rfl⟩ := Prod.mk.inj h <;> simp only [f1]
          · rfl
          · have := l2 _ _ t2
            exact this
        · have := l1 _ t1
          rcases t2 : a1.take with _ | a2 <;>
            simp only [t1, t2, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, stopped, done, run] at h <;>
            obtain ⟨-, rfl⟩ := Prod.mk.inj h <;> simp only [f1]
          · exact this
          · have := l2 _ _ t2
            simp only [Bool.toNat_false, Bool.toNat_true]
            omega
      · simp only [run, set] at h
        rcases t1 : q.alloc.take with _ | a1 <;>
          simp only [t1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stopped,
            done, run] at h <;>
          obtain ⟨-, rfl⟩ := Prod.mk.inj h <;> simp only [f2, f3]
        · rfl
        · exact l1 _ t1
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact ⟨f5, by unfold allocated; rw [f1, f2, f3, f4, n1, n2, n3]⟩

theorem arm_later {pc : Pc} {p p' : Machine.State} {r : Except Ret Pc} (nil : NoArrays pc p)
    (h : (Parser.arm pc).run.run p = (r, p')) :
    Later p p' ∧ ∀ q, r = .ok q → NoArrays q p' := by
  by_cases c : pc = .magic4
  · subst c
    refine ⟨magic4_later nil h, fun q e => ?_⟩
    subst e
    have := (late_of_arm h).1 (by decide)
    exact fun c => absurd c (by omega)
  · have k := (kept_of_arm c h).1
    refine ⟨later_of_kept k, fun q e => ?_⟩
    subst e
    intro q3
    have late := (late_of_arm h).1
    obtain ⟨-, h1, h2, h3, -⟩ := kept_fields k
    rw [h1, h2, h3]
    exact nil (by omega)

theorem go_later : ∀ (f : Nat) (pc : Pc) (p p' : Machine.State) (r : Except Ret Unit),
    NoArrays pc p → (Parser.go f pc).run.run p = (r, p') → Later p p'
  | 0, pc, p, p', r, _, h => by
    rw [go_zero] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact Later.refl _
  | f + 1, pc, p, p', r, nil, h => by
    rw [go_succ] at h
    rcases ha : (Parser.arm pc).run.run p with ⟨e | q, p1⟩
    · rw [ha] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact (arm_later nil ha).1
    · rw [ha] at h
      obtain ⟨l, n⟩ := arm_later nil ha
      exact l.trans (go_later f q p1 p' r (n q rfl) h)

theorem parser_later {p p' : Machine.State} {ret : Ret} (nil : NoArrays p.pc p)
    (h : Parser.run p = (ret, p')) : Later p p' :=
  go_later _ _ _ _ _ nil (run_iff.1 h)

/-- What a pass needs: a parser that goes on in the header has no block arrays. -/
def Fresh (s : Decompress.State) : Prop := s.stage = .parsing → NoArrays s.parser.pc s.parser

theorem pass_later {s : Decompress.State} (fresh : Fresh s) (avail : Nat) (produced : ByteArray) :
    Later s.parser (after (pass s avail produced)).parser := by
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage
  case parsing =>
    rcases hr : Parser.run parser with ⟨ret, p⟩
    have l := parser_later (fresh rfl) hr
    have : (after (pass ⟨.parsing, parser, out, cc⟩ avail produced)).parser = p := by
      simp only [pass, hr]
      cases ret <;> try rfl
      simp only
      split <;> rfl
    exact this.symm ▸ l
  case output =>
    simp only [pass]
    split
    · exact Later.refl _
    split
    · split
      · exact Later.refl _
      · exact ⟨rfl, rfl⟩
    · exact Later.refl _
  case idle => exact Later.refl _
  case halted => exact Later.refl _

theorem pass_fresh {s : Decompress.State} {avail : Nat} {produced : ByteArray}
    {x : Decompress.State × Nat × ByteArray} (h : pass s avail produced = .inr x) : Fresh x.1 := by
  intro stage
  rcases pass_next h with ⟨-, -, e⟩ | ⟨-, e, -⟩
  · rw [e]
    exact fun c => absurd (show 4 ≤ 3 from c) (by decide)
  · rw [e] at stage
    cases stage

theorem loop_later : ∀ (fuel : Nat) (s : Decompress.State) (avail : Nat) (produced : ByteArray),
    Fresh s → Later s.parser (loop fuel s avail produced).2.1.parser
  | 0, _, _, _, _ => Later.refl _
  | fuel + 1, s, avail, produced, fresh => by
    have l := pass_later fresh avail produced
    rw [loop_succ]
    rcases hp : pass s avail produced with r | x
    · rw [hp] at l
      exact l
    · rw [hp] at l
      exact l.trans (loop_later fuel x.1 x.2.1 x.2.2 (pass_fresh hp))

end Bzip2.Bridge.Fn.BZ2_bzDecompress

import fn.BZ2_bzCompress.Blocks
import fn.BZ2_bzCompress.Mode
import fn.handle_compress.Spec
import Bzip2.Proofs.StreamInvariance.Roundtrip.Step

/-! A call either refuses the request before doing any work, or runs
handle_compress exactly once, possibly between stores to the state.
A sequence error at bzlib.c:457 belongs to the second case. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status Alloc)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep Inv Grown modeCode)
open handle_compress (Buffers Windows Setting Moved Own)
open handle_compress (Left Stage Trace fill_core)

abbrev Result := Status × Nat × ByteArray × State

def accepts (s : State) (a : Action) (input : ByteArray) : Prop :=
  match s.mode with
  | .idle => False
  | .running => a ≠ .invalid
  | .flushing => a = .flush ∧ s.availInExpect = input.size
  | .finishing => a = .finish ∧ s.availInExpect = input.size

/-- Precise effects on the compressor, retaining the callee's entire trace. -/
inductive Effect (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat)
    (a : Action) : State → Mem → Result → Mem → Prop
  | refused {s m st} (no : ¬ accepts s a input) :
      Effect E L B input A a s m (st, 0, .empty, s) m
  | work {s m p u out t m₁ st} {t' : State} {m'}
      (ok : accepts s a input) (run : s.mode = .running → a = .run)
      (oracle : s.handleCompress input A = (p, u, out, t))
      (left : Left E L B s input A (p, u, out, t) m m₁)
      (last : (t' = t ∧ m' = m₁) ∨
        ((t.mode = .flushing ∧ st = .runOk ∧ t'.mode = .running) ∨
         (t.mode = .finishing ∧ st = .streamEnd ∧ t'.mode = .idle)) ∧
          t' = { t with mode := t'.mode } ∧ Change L t'.mode t.availInExpect m₁ m') :
      Effect E L B input A a s m (st, u, out, t') m'
  | start {s : State} {m q m₁ r m'} (running : s.mode = .running)
      (request : (a = .flush ∧ q = .flushing) ∨ (a = .finish ∧ q = .finishing))
      (store : Change L q input.size m m₁)
      (rest : Effect E L B input A a { s with mode := q, availInExpect := input.size } m₁ r m') :
      Effect E L B input A a s m r m'

structure Post (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) (a : Action)
    (s : State) (m : Mem) (r : Result) (m' : Mem) : Prop where
  ready : Ready E (L.moved r.2.1 r.2.2.1.size) r.2.2.2 m'
  moved : Moved L B input A r.2.1 r.2.2.1 m m'
  grown : Grown m m'
  effect : Effect E L B input A a s m r m'

variable {E : Env} {L : Layout} {B : Buffers} {s : State} {input : ByteArray}
  {A : Nat} {m m' : Mem}
variable {a : Action} {st : Status} {r : Result} {q : Mode} {m₁ : Mem}

theorem Post.endFields (h : Post E L B input A a s m r m') :
    BZ2_compressBlock.EndFields (L.moved r.2.1 r.2.2.1.size) m' := by
  obtain ⟨_, _, rep⟩ := h.ready.rep
  exact rep.endFields

theorem Post.refused (h : Ready E L s m) (w : Windows E.glob L B input A m)
    (no : ¬ accepts s a input) : Post E L B input A a s m (st, 0, .empty, s) m := by
  refine ⟨?_, ?_, .refl _, .refused no⟩
  · change Ready E (L.moved 0 0) s m
    rwa [handle_compress.moved_zero]
  exact {
    used_le := Nat.zero_le _
    out_le := Nat.zero_le _
    fields := fun o₀ o h₀ h₁ => by
      obtain ⟨o', e, i, j, -⟩ := w.fields
      obtain rfl := Option.some.inj (e.symm.trans h₀)
      obtain rfl := Option.some.inj (e.symm.trans h₁)
      exact ⟨i, j, rfl, rfl⟩
    written := fun _ _ i hi => absurd hi (Nat.not_lt_zero i)
    shape := fun _ o e => ⟨o.bytes, e, rfl⟩
    other := fun _ _ _ _ e e' _ _ _ => by rw [Option.some.inj (e.symm.trans e')]
    same := Mem.Same.refl m }

theorem Post.start (h : Ready E L s m) (running : s.mode = .running)
    (request : (a = .flush ∧ q = .flushing) ∨ (a = .finish ∧ q = .finishing))
    (c : Change L q input.size m m₁)
    (p : Post E L B input A a { s with mode := q, availInExpect := input.size } m₁ r m') :
    Post E L B input A a s m r m' := by
  obtain ⟨_, _, rep⟩ := h.rep
  have ns := (rep.apart.other L.stream.block (by simp)).1
  refine ⟨p.ready, ?_, c.shape.grown.trans p.grown, .start running request c p.effect⟩
  exact {
    used_le := p.moved.used_le
    out_le := p.moved.out_le
    fields := fun o₀ o e e' => p.moved.fields o₀ o ((c.other _ ns).trans e) e'
    written := p.moved.written
    shape := (c.shape.grown.trans p.grown).old
    other := fun b o o' nb e e' =>
      p.moved.other b o o' nb ((c.other _ (fun eq => nb (.inl eq))).trans e) e'
    same := c.same.trans p.moved.same }

/-- Even the input-copy step of the callee's trace preserves mode. -/
theorem trace_mode {y : Stage} (tr : Trace E.glob L B input A ⟨s, 0, .empty, m⟩ y) :
    y.used ≤ input.size ∧ y.s.mode = s.mode := by
  induction tr with
  | refl => exact ⟨Nat.zero_le _, rfl⟩
  | tail _ step ih =>
    cases step with
    | takeIn _ ht =>
      have aux {z t : State} {i j : Nat} (e : z.copyInput input i = (j, t))
          (hi : i ≤ input.size) : handle_compress.Filled z input i j t := by
        have f := fill_core z hi
        rw [e] at f
        exact f
      have F := aux ht ih.1
      obtain ⟨rl, n, e⟩ := F.shape
      subst e
      exact ⟨F.used, ih.2⟩
    | _ => exact ⟨ih.1, ih.2⟩

/-- The premises shared by the three calls to handle_compress. -/
structure Work (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) (a : Action)
    (s : State) (m : Mem) (p : Bool) (u : Nat) (out : ByteArray) (t : State) (m₁ : Mem) :
    Prop where
  ok : accepts s a input
  run : s.mode = .running → a = .run
  oracle : s.handleCompress input A = (p, u, out, t)
  left : Left E L B s input A (p, u, out, t) m m₁

variable {p : Bool} {u : Nat} {out : ByteArray} {t : State}

theorem Work.mode (h : Work E L B input A a s m p u out t m₁) : t.mode = s.mode :=
  (trace_mode h.left.trace).2

theorem Work.ready (h : Work E L B input A a s m p u out t m₁) :
    Ready E (L.moved u out.size) t m₁ :=
  ⟨h.left.rep, h.left.inv, h.left.room, { h.left.setting with }⟩

theorem Work.post (h : Work E L B input A a s m p u out t m₁) :
    Post E L B input A a s m (st, u, out, t) m₁ :=
  ⟨h.ready, h.left.moved, h.left.grown, .work h.ok h.run h.oracle h.left (.inl ⟨rfl, rfl⟩)⟩

theorem Work.done (h : Work E L B input A a s m p u out t m₁)
    (w : Windows E.glob L B input A m)
    (why : (t.mode = .flushing ∧ st = .runOk ∧ q = .running) ∨
      (t.mode = .finishing ∧ st = .streamEnd ∧ q = .idle))
    (c : Change L q t.availInExpect m₁ m') :
    Post E L B input A a s m (st, u, out, { t with mode := q }) m' := by
  obtain ⟨_, _, rep⟩ := h.ready.rep
  have ns := handle_compress.stream_not_own (handle_compress.apart_of rep.apart)
  have c' : Change (L.moved u out.size) q t.availInExpect m₁ m' := c
  refine ⟨c'.ready h.ready h.ready.inv.expect ?_,
    h.left.moved.own w ns c.shape.2 (fun b _ nb => c.other b (fun e => nb (.inl e))) c.same,
    h.left.grown.trans c.shape.grown,
    .work h.ok h.run h.oracle h.left (.inr ⟨why, rfl, c⟩)⟩
  rcases why with ⟨hm, _, _⟩ | ⟨_, _, rfl⟩
  · rw [hm]
    exact fun _ => by decide
  · exact fun e => absurd rfl e

end Bzip2.Bridge.Fn.BZ2_bzCompress

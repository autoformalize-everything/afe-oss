import fn.BZ2_bzCompress.Edit
import fn.handle_compress.State

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status Alloc)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep Inv Grown modeCode)
open handle_compress (Buffers Windows Setting Moved Own)
open BZ2_compressBlock (Reshaped)

/-- The part of the precondition that persists between calls. -/
structure Ready (E : Env) (L : Layout) (s : State) (m : Mem) : Prop where
  rep : ∃ os ob, Rep E.glob L s m os ob
  inv : Inv s
  room : s.outputting = false → s.rl.block.size < Bzip2.Oracle.Compress.Blocks.nblockMax s.level
  setting : Setting E L m

variable {E : Env} {L : Layout} {B : Buffers} {s : State} {input : ByteArray}
  {A : Nat} {m m' : Mem}
variable {q : Mode} {n : Nat}

theorem Change.shape (c : Change L q n m m') : Reshaped m m' := by
  refine ⟨by obtain ⟨_, _, rfl⟩ := c; simp, fun b o ho => ?_⟩
  by_cases hb : b = L.state.block
  · subst b
    obtain ⟨o', h, rfl⟩ := c
    obtain rfl := Option.some.inj (h.symm.trans ho)
    exact ⟨_, copy_input_until_stop.get?_set!_eq h, edit_size _ _ _ _⟩
  · exact ⟨o.bytes, (c.other _ hb).trans ho, rfl⟩

theorem Change.same (c : Change L q n m m') : Mem.Same m m' :=
  handle_compress.Reshaped.same c.shape

theorem Change.windows (c : Change L q n m m') (h : Ready E L s m)
    (w : Windows E.glob L B input A m) : Windows E.glob L B input A m' := by
  obtain ⟨_, _, r⟩ := h.rep
  refine { w with fields := ?_, inp := ?_, out := ?_ }
  · rw [c.other _ (r.apart.other _ (by simp)).1]
    exact w.fields
  · intro hi
    rw [c.other _ (fun e => w.in_own hi (.inl e))]
    exact w.inp hi
  · intro ho
    rw [c.other _ (fun e => w.out_own ho (.inl e))]
    exact w.out ho

theorem Change.ready (c : Change L q n m m') (h : Ready E L s m)
    (hn : n < 2 ^ 32) (hm : q ≠ .idle → s.mode ≠ .idle ∧ s.mode ≠ .finishing) :
    Ready E L { s with mode := q, availInExpect := n } m' := by
  obtain ⟨os, ob, r⟩ := h.rep
  obtain ⟨os', rp⟩ := c.rep r hm
  have other := c.other
  have setting := h.setting.later c.shape.grown
    (fun o e => h.setting.clean o ((other _ (r.apart.other _ (by simp)).1).symm.trans e))
    (fun b _ _ nb _ _ => other b fun e => nb (.inl e))
  exact ⟨⟨os', ob, rp⟩, { h.inv with expect := hn }, h.room, setting⟩

end Bzip2.Bridge.Fn.BZ2_bzCompress

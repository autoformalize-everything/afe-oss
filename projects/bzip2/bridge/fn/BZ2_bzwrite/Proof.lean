import fn.BZ2_bzwrite.Prepare
import fn.BZ2_bzwrite.Run

/-! # `BZ2_bzwrite` refines the Oracle (bzlib.c:1495-1505)

The call at bzlib.c:1499 supplies the code in the local integer. Its contract
also accounts for all changes to the handle, input and file on both returns.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn)
open Bzip2.Oracle.Stdio (Code bzwrite)
open BZ2_bzCompressInit (field)
open BZ2_bzWriteOpen (region)

variable {E : Env} {Lb : Lib} {m t : Mem} {a : Args}

/-- `BZ_SETERR` writes the int (bzlib.c:888). It is still live and has its original size. -/
theorem load_code (hc : Callees E Lb) (p : Pre E Lb m a)
    (s : Lb.Step (a.inner m).writes (inside E m) t) {c : Code}
    (stored : field t ⟨m.size, 0⟩ 0 4 = some (encode 32 (BitVec.ofInt 32 c.value))) :
    (load 32 (.mem m.size 0) 4).run t = .ok (BitVec.ofInt 32 c.value, t) := by
  obtain ⟨x, hx, shape, -⟩ := s.keeps _ 0 _ inside_slot (fresh_apart hc p.ready 0)
  refine run_load hx shape.live (by decide) (by simp [shape.size, slot]) (by decide) ?_
  simp only [field, hx, Option.map_some, Option.some.injEq, Nat.zero_add] at stored
  change decode 32 (readBytes x.bytes 0 4) = _
  rw [stored, unRLE_obuf_to_output_SMALL.decode_encode32]

/-- No stdio byte occupies the slot, even if stdio allocated more objects. -/
theorem slot_apart (hc : Callees E Lb) (p : Pre E Lb m a)
    (s : Lb.Step (a.inner m).writes (inside E m) t) : ∀ i, ¬ Lb.Own t m.size i :=
  fun i => s.apart (by simp [inside]) (fresh_apart hc p.ready i)

/-- Remove the internal write to the slot from the changes visible to the caller. -/
theorem frame_effect (hc : Callees E Lb) (p : Pre E Lb m a)
    (q : BZ2_bzWrite.Post E Lb (a.inner m) (inside E m) (a.inner m).reply t) :
    Lb.Others a.f m (killStack m.size t) ∧ Lb.Step a.writes m (killStack m.size t) := by
  obtain ⟨-, own, holds, std⟩ := hc.frame p.ready (AgreeOn.push m (slot E m))
  have s := q.step
  obtain ⟨ready, own', holds', std'⟩ :=
    hc.frame s.ready (pop_agree s.stack (slot_apart hc p s))
  have same := pop_same s.stack
  refine ⟨fun d g F hn hF => holds' _ _ _ (q.others d g F hn (holds _ _ _ hF)),
    ready, same.1, ?_, ?_, same, fun d f h => std' _ _ (s.std d f (std _ _ h))⟩
  · intro b i o ho ha
    have hb := Stdio.lt_size ho
    obtain ⟨x, hx, sh, eq⟩ := s.keeps b i o ((inside_old hb).trans ho) (by rwa [inside, own])
    refine ⟨x, (pop_other s.stack hb.ne).trans hx, sh, fun hn => eq ?_⟩
    rintro (⟨e, he, heq, -⟩ | hw)
    · cases Option.some.inj he
      exact hb.ne heq
    · exact hn hw
  · intro b i hi
    rw [own'] at hi
    rcases s.own b i hi with h | h
    · exact .inl (by rwa [inside, own] at h)
    · exact .inr (by simp only [inside, Array.size_push] at h; omega)

/-- On either return, restore the representation and the readiness for a later write. -/
theorem finish (hc : Callees E Lb) (p : Pre E Lb m a)
    (q : BZ2_bzWrite.Post E Lb (a.inner m) (inside E m) (a.inner m).reply t)
    {c : Code} (code : (a.inner m).reply.code = some c)
    (value : (bzwrite a.handle a.buf a.len.toInt a.alloc).value =
      if c = .ok then a.len.toInt else -1) :
    Post E Lb a m (bzwrite a.handle a.buf a.len.toInt a.alloc) (killStack m.size t) := by
  obtain ⟨others, step⟩ := frame_effect hc p q
  refine ⟨rfl, q.alloc, ⟨c, code, value⟩, ⟨t, q, rfl⟩, ?_, others, step⟩
  intro h w hh hw
  have old := p.write h w hh hw
  obtain ⟨h', w', n, k, hnd, file, rep, pl, able⟩ := q.write h w hh hw
  have ha : AgreeOn (region Lb (a.L.moved n k) t) t (killStack m.size t) := by
    apply pop_agree q.step.stack
    intro i hi
    exact hi.elim (fun hb => (Nat.lt_irrefl _) (old_object old hb)) (slot_apart hc p q.step i)
  refine ⟨h', w', n, k, hnd, file, rep.frame hc.toCallees.toFramed ha, ?_, ?_⟩
  · obtain ⟨x, ad, hx, rest⟩ := pl
    have hb := old_object old (BZ2_bzWrite.block_object (BZ2_bzWrite.stream_mem a.L))
    exact ⟨x, ad, (pop_other q.step.stack hb.ne).trans hx, rest⟩
  · intro ab
    obtain ⟨ab', apart⟩ := prepare_able old ab
    have hf := old_object old (BZ2_bzWrite.block_object (BZ2_bzWrite.ftab_mem a.L))
    refine (able ab' apart).keep (pop_other q.step.stack hf.ne) fun kg hg _ _ => ?_
    apply pop_other q.step.stack
    intro eq
    exact apart ⟨m.size, 0⟩ 0 rfl (by rw [hg, eq])

/-- One block of fuel suffices. The only hypothesis about library code is the callee's Spec. -/
theorem refines (hc : Callees E Lb) (hw : BZ2_bzWrite.Spec E (E.call "BZ2_bzWrite"))
    (hs : StackRoom E m 5328) (p : Pre E Lb m a) :
    ∃ m', (∀ fuel, (lifted E (fuel + 1) a.handlePtr a.ptr a.len).run m =
        .ok (BitVec.ofInt 32 (bzwrite a.handle a.buf a.len.toInt a.alloc).value, m')) ∧
      Post E Lb a m (bzwrite a.handle a.buf a.len.toInt a.alloc) m' := by
  obtain ⟨t, call, q⟩ := hw Lb hc.toCallees _ _ (inside_room hs) (prepare hc p)
  obtain ⟨c, code, stored⟩ := q.code
  have value : (bzwrite a.handle a.buf a.len.toInt a.alloc).value =
      if c = .ok then a.len.toInt else -1 := by
    change (if (a.inner m).reply.code == some .ok then a.len.toInt else -1) = _
    have eq : (a.inner m).reply.code = some c := code
    simp only [eq, (code_tests c).2, decide_eq_true_eq]
  refine ⟨killStack m.size t, fun fuel => ?_, finish hc p q code value⟩
  rw [value]
  exact run_block hs call (load_code hc p q.step (stored _ rfl)) fuel

/-- **L3.** The lifted wrapper terminates and returns the Oracle's value, leaving
the Oracle's handle and file for both success and failure. -/
theorem BZ2_bzwrite_refines (E : Env) (Lb : Lib) (hc : Contract E Lb)
    (hw : BZ2_bzWrite.Spec E (E.call "BZ2_bzWrite")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5328) (p : Pre E Lb m a) :
    ∃ m', (∀ fuel, (lifted E (fuel + 1) a.handlePtr a.ptr a.len).run m =
        .ok (BitVec.ofInt 32 (bzwrite a.handle a.buf a.len.toInt a.alloc).value, m')) ∧
      Post E Lb a m (bzwrite a.handle a.buf a.len.toInt a.alloc) m' :=
  refines (.of_contract hc) hw hs p

theorem entry_spec (E : Env) (hw : BZ2_bzWrite.Spec E (E.call "BZ2_bzWrite"))
    (fuel : Nat) (hf : 1 ≤ fuel) : Spec E (entry E fuel) := by
  intro Lb hc m a hs p
  obtain ⟨m', run, post⟩ := refines hc hw hs p
  have eq := run (fuel - 1)
  rw [Nat.sub_add_cancel hf] at eq
  refine ⟨m', ?_, post⟩
  simp only [entry, Args.vals, Val.run_asPtr, Val.run_asInt, run_bind, eq, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzwrite

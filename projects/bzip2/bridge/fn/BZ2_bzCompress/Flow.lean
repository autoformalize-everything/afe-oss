import fn.BZ2_bzCompress.After

/-! Resume a flush or finish. Wrong action and changed avail_in are checked
before any call (bzlib.c:443-446, 453-456). Starting either operation records
the current count and goes through the same checks a second time. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status Alloc)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep Inv Grown modeCode)
open handle_compress (Buffers Windows Setting Moved Own)
open BZ2_compressBlock (field_gep field_load)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Step (action_bne callOf)

def resume (fin : Bool) (s : State) (a : Action) (input : ByteArray) (A : Nat) : Result :=
  if fin then s.finishing a input A else s.flushing a input A

def guardLabel (L : Layout) (fin : Bool) : Label :=
  if fin then .bb74 L.stream.ptr L.state.ptr else .bb45 L.stream.ptr L.state.ptr

variable {E : Env} {L : Layout} {B : Buffers} {s : State} {input : ByteArray}
  {A : Nat} {m m' : Mem}
variable {fin : Bool} {a : Action} {v : BitVec 32}

theorem resume_error (bad : ¬ (a = ask fin ∧ s.availInExpect = input.size)) :
    resume fin s a input A = (.sequenceError, 0, .empty, s) := by
  cases fin <;> simp only [resume, ask, Bool.false_eq_true, ↓reduceIte] at bad ⊢
  · unfold State.flushing
    rw [ite_eq_left (by simp only [Bool.or_eq_true, action_bne, bne_iff_ne]; tauto)]
  · unfold State.finishing
    rw [ite_eq_left (by simp only [Bool.or_eq_true, action_bne, bne_iff_ne]; tauto)]

theorem resume_ok (ok : a = ask fin ∧ s.availInExpect = input.size)
    {p u out t} (e : s.handleCompress input A = (p, u, out, t)) :
    resume fin s a input A = pendingResult fin p u out t := by
  rw [ok.1]
  cases fin <;>
    simp only [resume, ask, Bool.false_eq_true, ↓reduceIte, State.flushing, State.finishing,
      e, ok.2, bne_self_eq_false, pendingResult, Bool.true_and, Bool.false_and] <;> rfl

theorem Ready.avail (h : Ready E L s m) (w : Windows E.glob L B input A m) :
    Avail L m input.size := by
  obtain ⟨_, _, r⟩ := h.rep
  obtain ⟨o, e, f⟩ := r.others.stream
  obtain ⟨o', e', hv, -⟩ := w.fields
  obtain rfl := Option.some.inj (e.symm.trans e')
  have ha := f.room.aligned
  have hs := f.room.fits
  exact ⟨copy_input_until_stop.gep_field e f.room.live 8 (by omega),
    copy_input_until_stop.load_field e f.room.live (by omega) (by omega) hv⟩

theorem check_action (E : Env) (L : Layout) (m : Mem) (fin : Bool) (v : BitVec 32) :
    (step E (dispatch L v (phase fin))).run m =
      .ok (.jump (if action v = ask fin then guardLabel L fin else .bb104 (code .sequenceError)),
        m) := by
  cases fin <;>
    simp only [dispatch, phase, ask, guardLabel, Bool.false_eq_true, ↓reduceIte, step, bb42, bb71,
      run_bind, bits_simp, Bits.run_branch, bne_iff_ne, action] <;>
    split_ifs <;> first | rfl | contradiction | subst v; contradiction

theorem check_count (h : Ready E L s m) (w : Windows E.glob L B input A m)
    (md : s.mode = phase fin) :
    (step E (guardLabel L fin)).run m =
      .ok (.jump (if s.availInExpect = input.size then callLabel L fin
        else .bb104 (code .sequenceError)), m) := by
  obtain ⟨os, _, r⟩ := h.rep
  have g : (gep L.state.ptr [16]).run m = _ := field_gep r.state r.sroom 16 (by decide)
  have f := field_load r.state r.sroom 16 8 (by decide) (by decide) (by decide)
    (r.fixed.expect (by change s.mode = _ ∨ s.mode = _; rw [md]; cases fin <;> decide))
  have hs := r.sroom.fits
  have back : (gep L.state.ptr []).run m = .ok (L.state.ptr, m) ∧
      (loadPtr L.state.ptr 8).run m = .ok (L.stream.ptr, m) :=
    ⟨copy_input_until_stop.gep_nil r.state r.sroom.live (by omega),
      copy_input_until_stop.loadPtr_field r.state r.sroom.live (by omega)
        r.sroom.aligned r.fixed.back⟩
  have av := h.avail w
  have eq : BitVec.ofNat 32 s.availInExpect = BitVec.ofNat 32 input.size ↔
      s.availInExpect = input.size := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h.inv.expect, Nat.mod_eq_of_lt w.in_lt]
  cases fin <;>
    simp only [guardLabel, callLabel, Bool.false_eq_true, ↓reduceIte, step, bb45, bb74, run_bind,
      g, f, back.1, back.2, av.1, av.2, bits_simp, Bits.run_branch, bne_iff_ne, ne_eq, eq] <;>
    split_ifs <;> rfl

theorem resume_call (c : Callees E) (h : Ready E L s m) (w : Windows E.glob L B input A m)
    (hs : StackRoom E m 5312) (md : s.mode = phase fin)
    (hn : (resume fin s (action v) input A).2.2.2.blockNo < 2 ^ 31) :
    Solves E L B input A (action v) s m 8 (dispatch L v s.mode)
      (resume fin s (action v) input A) := by
  rw [md]
  have ac := check_action E L m fin v
  have accept : accepts s (action v) input ↔
      action v = ask fin ∧ s.availInExpect = input.size := by
    unfold accepts
    rw [md]
    cases fin <;> rfl
  by_cases ha : action v = ask fin
  · rw [ite_eq_left ha] at ac
    have count := check_count h w md
    refine Solves.prev ?_ ac
    by_cases he : s.availInExpect = input.size
    · rw [ite_eq_left he] at count
      obtain ⟨p, u, out, t, e⟩ : ∃ p u out t, s.handleCompress input A = (p, u, out, t) := by
        exact ⟨_, _, _, _, rfl⟩
      rw [resume_ok ⟨ha, he⟩ e] at hn ⊢
      have num : t.blockNo < 2 ^ 31 := by
        unfold pendingResult at hn
        split_ifs at hn <;> exact hn
      obtain ⟨m', work, call⟩ := handle c h w hs (accept.mpr ⟨ha, he⟩)
        (fun hr => by rw [md] at hr; cases fin <;> contradiction) e num
      exact (after_handle c work w hs fin md call).prev count
    · have bad : ¬ (action v = ask fin ∧ s.availInExpect = input.size) := fun e => he e.2
      rw [ite_eq_right he] at count
      rw [resume_error bad]
      exact ⟨m, Post.refused h w (mt accept.mp bad), (Returns.ret (k := 5)).prev count⟩
  · have bad : ¬ (action v = ask fin ∧ s.availInExpect = input.size) := fun e => ha e.1
    rw [ite_eq_right ha] at ac
    rw [resume_error bad]
    exact ⟨m, Post.refused h w (mt accept.mp bad), (Returns.ret (k := 6)).prev ac⟩

def started (s : State) (fin : Bool) (input : ByteArray) : State :=
  { s with mode := phase fin, availInExpect := input.size }

theorem start_call (c : Callees E) (h : Ready E L s m) (w : Windows E.glob L B input A m)
    (hs : StackRoom E m 5312) (md : s.mode = .running) (ha : action v = ask fin)
    (hn : (resume fin (started s fin input) (ask fin) input A).2.2.2.blockNo < 2 ^ 31) :
    Solves E L B input A (action v) s m 10 (request L v (ask fin))
      (resume fin (started s fin input) (ask fin) input A) := by
  obtain ⟨_, _, rep⟩ := h.rep
  obtain ⟨m₁, ch, e⟩ := begin_phase rep v fin (h.avail w)
  have h₁ : Ready E L (started s fin input) m₁ :=
    ch.ready h w.in_lt (by rw [md]; exact fun _ => by decide)
  obtain ⟨_, _, rep₁⟩ := h₁.rep
  rw [← ha] at hn
  have go := (resume_call c h₁ (ch.windows h w) (hs.of_same ch.same) rfl hn).prev
    (switch_mode rep₁ v)
  rw [ha] at go ⊢
  obtain ⟨m', post, run⟩ := go
  refine ⟨m', Post.start h md ?_ ch post, run.prev e⟩
  cases fin <;> decide

/-- All paths starting at preswitch, including the single possible back edge. -/
theorem switch_call (c : Callees E) (h : Ready E L s m) (w : Windows E.glob L B input A m)
    (hs : StackRoom E m 5312) (v : BitVec 32)
    (hn : (callOf s (action v) input A).2.2.2.blockNo < 2 ^ 31) :
    Solves E L B input A (action v) s m 12 (.bb15 L.stream.ptr v L.state.ptr)
      (callOf s (action v) input A) := by
  obtain ⟨_, _, rep⟩ := h.rep
  refine Solves.prev ?_ (switch_mode rep v)
  unfold callOf at hn ⊢
  cases md : s.mode with
  | idle =>
    exact ⟨m, Post.refused h w (by simp [accepts, md]), Returns.ret⟩
  | flushing =>
    simp only [md] at hn
    have go := resume_call (fin := false) c h w hs md hn (v := v)
    rw [md] at go
    exact go.pad (by decide)
  | finishing =>
    simp only [md] at hn
    have go := resume_call (fin := true) c h w hs md hn (v := v)
    rw [md] at go
    exact go.pad (by decide)
  | running =>
    refine Solves.prev ?_ (switch_action E L m v)
    simp only [md] at hn
    cases ha : action v with
    | invalid =>
      exact ⟨m, Post.refused h w (by simp [accepts, md]), Returns.ret⟩
    | flush =>
      rw [ha] at hn
      have go := start_call (fin := false) c h w hs md ha hn
      rw [ha] at go
      exact go
    | finish =>
      rw [ha] at hn
      have go := start_call (fin := true) c h w hs md ha hn
      rw [ha] at go
      exact go
    | run =>
      rw [ha] at hn
      obtain ⟨p, u, out, t, e⟩ : ∃ p u out t, s.handleCompress input A = (p, u, out, t) :=
        ⟨_, _, _, _, rfl⟩
      simp only [e] at hn ⊢
      obtain ⟨m', work, call⟩ := handle (a := .run) c h w hs (by simp [accepts, md])
        (fun _ => rfl) e hn
      refine ⟨m', work.post, Returns.prev (Returns.ret (k := 8)) ?_⟩
      unfold progress at call
      simp only [request, step, bb21, run_bind, call, Val.run_asInt]
      cases p <;> rfl

end Bzip2.Bridge.Fn.BZ2_bzCompress

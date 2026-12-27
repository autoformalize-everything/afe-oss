import fn.BZ2_bzCompress.Result

/-! The shared tests for pending input, a pending run and undelivered bytes
(bzlib.c:447-450 and bzlib.c:458-461). Only finishing checks progress. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status Alloc)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep Inv Grown modeCode)
open handle_compress (Buffers Windows Setting Moved Own)
open BZ2_compressBlock (field_gep field_load)

structure Callees (E : Env) : Prop where
  handle : handle_compress.Spec E (E.call "handle_compress")
  empty : isempty_RL.Spec E (E.call "isempty_RL")

def Solves (E : Env) (L : Layout) (B : Buffers) (input : ByteArray) (A : Nat) (a : Action)
    (s : State) (m : Mem) (k : Nat) (l : Label) (r : Result) :=
  ∃ m', Post E L B input A a s m r m' ∧ Returns E k l m r.1 m'

variable {E : Env} {L : Layout} {B : Buffers} {s : State} {input : ByteArray}
  {A : Nat} {m m' : Mem}
variable {a : Action} {p : Bool} {u : Nat} {out : ByteArray} {t : State}
  {r : Result} {k : Nat} {l l' : Label}

theorem Solves.prev (h : Solves E L B input A a s m k l' r)
    (e : (step E l).run m = .ok (.jump l', m)) :
    Solves E L B input A a s m (k + 1) l r := by
  obtain ⟨m', post, run⟩ := h
  exact ⟨m', post, run.prev e⟩

theorem Solves.pad {j : Nat} (h : Solves E L B input A a s m k l r) (le : k ≤ j) :
    Solves E L B input A a s m j l r := by
  obtain ⟨m', post, run⟩ := h
  exact ⟨m', post, run.pad le⟩

def progress (p : Bool) : Val := .int 8 (Bits.ofBitVec (if p then 1 else 0))

theorem handle (c : Callees E) (h : Ready E L s m) (w : Windows E.glob L B input A m)
    (hs : StackRoom E m 5312) (ok : accepts s a input) (running : s.mode = .running → a = .run)
    (e : s.handleCompress input A = (p, u, out, t)) (hn : t.blockNo < 2 ^ 31) :
    ∃ m', Work E L B input A a s m p u out t m' ∧
      (E.call "handle_compress" [.ptr L.stream.ptr]).run m = .ok (progress p, m') := by
  have hy : handle_compress.Hyps E L B s input A m :=
    ⟨h.rep, h.inv, fun hi => by simp [accepts, hi] at ok, h.room, w, h.setting, by rw [e]; exact hn⟩
  obtain ⟨v, m', call, post⟩ := c.handle _ _ hs ⟨_, _, _, _, _, rfl, hy⟩
  have hp := post _ _ _ _ _ rfl hy
  rw [e] at hp
  exact ⟨m', ⟨ok, running, e, hp.2⟩, by rw [hp.1] at call; exact call⟩

def pendingResult (fin : Bool) (p : Bool) (u : Nat) (out : ByteArray) (t : State) : Result :=
  if fin && !p then (.sequenceError, u, out, t)
  else if 0 < t.availInExpect || !t.rlEmpty || t.stateOutPos < t.zbits.size then
    (more fin, u, out, t)
  else (doneCode fin, u, out, { t with mode := nextMode fin })

def callLabel (L : Layout) (fin : Bool) : Label :=
  if fin then .bb83 L.stream.ptr L.state.ptr else .bb54 L.stream.ptr L.state.ptr

theorem count_pos {n : Nat} (h : n < 2 ^ 32) :
    (0 : BitVec 32).ult (BitVec.ofNat 32 n) = decide (0 < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rfl

theorem test_run (c : Callees E) (h : Work E L B input A a s m p u out t m')
    (hs : StackRoom E m 5312) (fin : Bool) :
    (step E (if fin then .bb91 L.state.ptr else .bb59 L.state.ptr)).run m' =
      .ok (.jump (if t.rlEmpty then (if fin then .bb94 L.state.ptr else .bb62 L.state.ptr)
        else .bb104 (code (more fin))), m') := by
  obtain ⟨_, _, rep⟩ := h.left.rep
  have hy := handle_compress.empty_hyps rep h.left.inv
  have room := hs.of_same h.left.moved.same
  have hz : StackRoom E m' 0 := by unfold StackRoom at *; omega
  obtain ⟨v, m₂, e, e₁, e₂⟩ := c.empty [.ptr L.state.ptr] m' hz ⟨_, _, _, _, rfl, hy⟩
  rw [e₁, e₂ _ _ _ _ rfl hy] at e
  change (E.call _ _).run m' = .ok (.int 8 (if t.rlEmpty then 1 else 0), m') at e
  cases fin <;> cases hr : t.rlEmpty <;>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at e ⊢ <;>
    simp only [step, bb91, bb59, run_bind, e, Val.run_asInt] <;> rfl

theorem test_bytes (h : Work E L B input A a s m p u out t m') (fin : Bool) :
    (step E (if fin then .bb94 L.state.ptr else .bb62 L.state.ptr)).run m' =
      .ok (.jump (if t.stateOutPos < t.zbits.size then .bb104 (code (more fin))
        else if fin then .bb101 L.state.ptr else .bb69 L.state.ptr), m') := by
  obtain ⟨os, ob, r⟩ := h.ready.rep
  have hz : readBytes os.bytes (L.state.offset + 116) 4 =
      encode 32 (BitVec.ofNat 32 t.zbits.size) ∧ t.zbits.size < 2 ^ 31 := by
    cases ho : t.outputting with
    | true => exact ⟨(r.output ho).numZ, (r.output ho).count⟩
    | false =>
      rw [h.ready.inv.input ho]
      exact ⟨(r.input ho).numZ, by decide⟩
  have g : (gep L.state.ptr [120]).run m' = _ := field_gep r.state r.sroom 120 (by decide)
  have f := field_load r.state r.sroom 120 8 (by decide) (by decide) (by decide) r.fixed.pos
  have g' : (gep L.state.ptr [116]).run m' = _ := field_gep r.state r.sroom 116 (by decide)
  have f' := field_load r.state r.sroom 116 4 (by decide) (by decide) (by decide) hz.1
  have slt := handle_compress.slt_small (h.ready.inv.pos.trans_lt hz.2) hz.2
  cases fin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, step, bb94, bb62, run_bind, g, f, g', f',
      bits_simp, Bits.run_branch, slt, decide_eq_true_eq] <;> split <;> rfl

/-- The first test shares a block with the call on flush, and follows
the progress test on finish. -/
theorem test_expect (h : Work E L B input A a s m p u out t m') (fin : Bool)
    (hm : t.mode = phase fin)
    (call : (E.call "handle_compress" [.ptr L.stream.ptr]).run m = .ok (progress p, m')) :
    (step E (if fin then .bb87 L.state.ptr else .bb54 L.stream.ptr L.state.ptr)).run
        (if fin then m' else m) =
      .ok (.jump (if 0 < t.availInExpect then .bb104 (code (more fin))
        else if fin then .bb91 L.state.ptr else .bb59 L.state.ptr), m') := by
  obtain ⟨_, _, r⟩ := h.ready.rep
  have g : (gep L.state.ptr [16]).run m' = _ := field_gep r.state r.sroom 16 (by decide)
  have f := field_load r.state r.sroom 16 8 (by decide) (by decide) (by decide)
    (r.fixed.expect (by change t.mode = _ ∨ t.mode = _; rw [hm]; cases fin <;> decide))
  unfold progress at call
  cases fin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, step, bb87, bb54, run_bind, call, Val.run_asInt,
      g, f, bits_simp, Bits.run_branch, count_pos h.ready.inv.expect, decide_eq_true_eq] <;>
    split <;> rfl

theorem after_handle (c : Callees E) (h : Work E L B input A a s m p u out t m')
    (w : Windows E.glob L B input A m) (hs : StackRoom E m 5312)
    (fin : Bool) (hm : s.mode = phase fin)
    (call : (E.call "handle_compress" [.ptr L.stream.ptr]).run m = .ok (progress p, m')) :
    Solves E L B input A a s m 6 (callLabel L fin) (pendingResult fin p u out t) := by
  have md := h.mode.trans hm
  have prog : (step E (.bb83 L.stream.ptr L.state.ptr)).run m =
      .ok (.jump (if p then .bb87 L.state.ptr else .bb104 (code .sequenceError)), m') := by
    unfold progress at call
    simp only [step, bb83, run_bind, call, Val.run_asInt]
    cases p <;> rfl
  unfold pendingResult
  split
  · rename_i stop
    obtain ⟨rfl, hp⟩ := Bool.and_eq_true_iff.mp stop
    rw [Bool.not_eq_true'] at hp
    rw [hp] at prog
    exact ⟨m', h.post, (Returns.ret (k := 4)).prev prog⟩
  rename_i go
  have first (st : Status) (m₂ : Mem)
      (e : Returns E 5 (if fin then .bb87 L.state.ptr else .bb54 L.stream.ptr L.state.ptr)
        (if fin then m' else m) st m₂) :
      Returns E 6 (callLabel L fin) m st m₂ := by
    cases fin with
    | false => exact e.pad (by decide)
    | true =>
      have hp : p = true := by simpa using go
      rw [hp] at prog
      exact e.prev prog
  have x := test_expect h fin md call
  have y := test_run c h hs fin
  have z := test_bytes h fin
  by_cases hx : 0 < t.availInExpect
  · rw [ite_eq_left hx] at x
    rw [ite_eq_left (by simp [hx])]
    exact ⟨m', h.post, first _ _ ((Returns.ret (k := 3)).prev x)⟩
  rw [ite_eq_right hx] at x
  by_cases hy : t.rlEmpty = true
  · rw [ite_eq_left hy] at y
    by_cases hz : t.stateOutPos < t.zbits.size
    · rw [ite_eq_left hz] at z
      rw [ite_eq_left (by simp [hz])]
      exact ⟨m', h.post, first _ _ ((((Returns.ret (k := 1)).prev z).prev y).prev x)⟩
    rw [ite_eq_right hz] at z
    rw [ite_eq_right (by simp [hx, hy, hz])]
    obtain ⟨_, _, rep⟩ := h.ready.rep
    obtain ⟨m₂, ch, ret⟩ := end_phase rep fin
    refine ⟨m₂, h.done w ?_ ch, first _ _ (((ret.prev z).prev y).prev x)⟩
    rw [md]
    cases fin <;> decide
  · rw [ite_eq_right hy] at y
    rw [ite_eq_left (by simp [hy])]
    exact ⟨m', h.post, first _ _ (((Returns.ret (k := 2)).prev y).prev x)⟩

end Bzip2.Bridge.Fn.BZ2_bzCompress

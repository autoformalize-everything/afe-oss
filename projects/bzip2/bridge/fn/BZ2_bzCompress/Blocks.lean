import fn.BZ2_bzCompress.Checks
import fn.BZ2_bzCompress.Edit

/-! Mode and action dispatch (bzlib.c:417-440) and stores on completion
(bzlib.c:449 and bzlib.c:460). -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep modeCode)
open BZ2_compressBlock (field_gep field_store field_load Region)

def action (v : BitVec 32) : Action :=
  if v = 0 then .run else if v = 1 then .flush else if v = 2 then .finish else .invalid

def code (st : Status) : Bits 32 := Bits.ofBitVec (BitVec.ofInt 32 st.code)

def Returns (E : Env) (k : Nat) (l : Label) (m : Mem) (st : Status) (m' : Mem) :=
  ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok (code st, m')

variable {E : Env} {L : Layout} {s : State} {m m' m₁ : Mem} {os ob : Obj}
  {l l₁ : Label} {st : Status} {k : Nat}

theorem Returns.prev (h : Returns E k l₁ m₁ st m') (e : (step E l).run m = .ok (.jump l₁, m₁)) :
    Returns E (k + 1) l m st m' := by
  intro fuel
  rw [← Nat.add_assoc, run_step_succ, e]
  exact h fuel

theorem Returns.ret : Returns E (k + 1) (.bb104 (code st)) m st m := by
  intro fuel
  rw [← Nat.add_assoc, run_step_succ]
  simp only [step, bb104, run_pure]

theorem Returns.pad {j : Nat} (h : Returns E k l m st m') (hle : k ≤ j) :
    Returns E j l m st m' := by
  intro fuel
  have e := h (fuel + (j - k))
  rwa [Nat.add_assoc, Nat.sub_add_cancel hle] at e

def dispatch (L : Layout) (v : BitVec 32) : Mode → Label
  | .idle => .bb104 (code .sequenceError)
  | .running => .bb19 L.stream.ptr v L.state.ptr
  | .flushing => .bb42 L.stream.ptr v L.state.ptr
  | .finishing => .bb71 L.stream.ptr v L.state.ptr

theorem switch_mode (r : Rep E.glob L s m os ob) (v : BitVec 32) :
    (step E (.bb15 L.stream.ptr v L.state.ptr)).run m =
      .ok (.jump (dispatch L v s.mode), m) := by
  have g : (gep L.state.ptr [8]).run m = _ := field_gep r.state r.sroom 8 (by decide)
  have f := field_load r.state r.sroom 8 8 (by decide) (by decide) (by decide) r.fixed.mode
  simp only [step, bb15, run_bind, g, f, Bits.run_switch]
  cases s.mode <;> rfl

def request (L : Layout) (v : BitVec 32) : Action → Label
  | .run => .bb21 L.stream.ptr
  | .flush => .bb29 L.stream.ptr v L.state.ptr
  | .finish => .bb36 L.stream.ptr v L.state.ptr
  | .invalid => .bb104 (code .paramError)

theorem switch_action (E : Env) (L : Layout) (m : Mem) (v : BitVec 32) :
    (step E (.bb19 L.stream.ptr v L.state.ptr)).run m =
      .ok (.jump (request L v (action v)), m) := by
  simp only [step, bb19, Bits.run_switch, run_bind, action, beq_iff_eq]
  split_ifs <;> rfl

def phase (fin : Bool) : Mode := if fin then .finishing else .flushing
def ask (fin : Bool) : Action := if fin then .finish else .flush
def nextMode (fin : Bool) : Mode := if fin then .idle else .running
def more (fin : Bool) : Status := if fin then .finishOk else .flushOk
def doneCode (fin : Bool) : Status := if fin then .streamEnd else .runOk

def Avail (L : Layout) (m : Mem) (n : Nat) :=
  (gep L.stream.ptr [8]).run m = .ok (.mem L.stream.block (L.stream.offset + 8 : Nat), m) ∧
  (load 32 (.mem L.stream.block (L.stream.offset + 8 : Nat)) 8).run m =
    .ok (Bits.ofBitVec (BitVec.ofNat 32 n), m)

theorem begin_phase (r : Rep E.glob L s m os ob) (v : BitVec 32) (fin : Bool)
    {n : Nat} (av : Avail L m n) :
    ∃ m', Change L (phase fin) n m m' ∧
      (step E (request L v (ask fin))).run m =
        .ok (.jump (.bb15 L.stream.ptr v L.state.ptr), m') := by
  let a := put L os.bytes 16 n
  let o := { os with bytes := a }
  let u := m.set! L.state.block o
  have e : u[L.state.block]? = some o := copy_input_until_stop.get?_set!_eq r.state
  have hr : Region L.state 8 55768 o :=
    ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by
      change _ ≤ a.size
      rw [show a.size = os.bytes.size from bsW.writeBytes_size _ _ _]
      exact r.sroom.fits⟩
  have g : (gep L.state.ptr [16]).run m = _ := field_gep r.state r.sroom 16 (by decide)
  have f : (store (Bits.ofBitVec (BitVec.ofNat 32 n))
      (.mem L.state.block (L.state.offset + 16 : Nat)) 8).run m = .ok ((), u) :=
    field_store r.state r.sroom 16 8 (by decide) (by decide) (by decide) _
  have g' : (gep L.state.ptr [8]).run u = _ := field_gep e hr 8 (by decide)
  have f' := field_store e hr 8 8 (by decide) (by decide) (by decide)
  refine ⟨_, ⟨os, r.state, rfl⟩, ?_⟩
  cases fin <;>
    simp only [ask, request, Bool.false_eq_true, ↓reduceIte, step, bb29, bb36, run_bind,
      av.1, av.2, g, f, g', f', run_pure] <;>
    simp [u, o, a, phase, edit, modeCode, put, Array.set!]

theorem end_phase (r : Rep E.glob L s m os ob) (fin : Bool) :
    ∃ m', Change L (nextMode fin) s.availInExpect m m' ∧
      Returns E 2 (if fin then .bb101 L.state.ptr else .bb69 L.state.ptr) m (doneCode fin) m' := by
  have g : (gep L.state.ptr [8]).run m = _ := field_gep r.state r.sroom 8 (by decide)
  have f := field_store r.state r.sroom 8 8 (by decide) (by decide) (by decide)
  refine ⟨_, ⟨os, r.state, rfl⟩, Returns.prev (Returns.ret (k := 0)) ?_⟩
  cases fin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, step, bb101, bb69, run_bind, g, f, run_pure] <;> rfl

end Bzip2.Bridge.Fn.BZ2_bzCompress

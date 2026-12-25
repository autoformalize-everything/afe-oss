import X86Demo.ProofInfra.Proofs.Program
import X86Demo.ProofInfra.Proofs.Adequate

/-!
# Stopping after one integer instruction

The process logic runs until exit. Here the first commit of a fair Linux run is the
stopping point. Before it, the only kernel programs needed read the state and choose
the hidden bits to clobber on resumption. Keeping that invariant explicit lets us
exclude signal faults and leave the caller's next instruction entirely open.
-/

namespace Bzip2Amd64.Execution
open X86 X86.User X86.User.Linux

/-- Fixed settings and address space during the call. -/
structure Context where
  h : UserConfig
  f : Footprint
  i : Nat
  k : State

/-- Kernel and memory conditions for running user code with paging. -/
structure Sound (c : Context) : Prop where
  valid : c.f.Valid
  stable : ∀ a, c.f.stable a
  current : linux.viewOf c.i c.k = c.k
  calm : linux.signalPending c.k c.i = false
  alive : c.k.groupExit = none
  noSequences : (c.k.task c.i).rseq = 0#64

/-- Register information that survives interrupt handling. -/
structure Matches (u : UserRegs) (a : IntRegs) (v : UserRegs) : Prop where
  plain : Plain v
  regs : intRegs v = a
  mxcsr : v.mxcsr = u.mxcsr
  control : v.x87.control = u.x87.control

/-- Restrict new stores, without restricting the caller's buffered stores. -/
def guarded (f : Footprint) (F : Contents → Prop) : Footprint :=
  { f with writable := fun a => f.writable a ∧ ∀ m b, F m → F (m.set a b) }

private theorem writing {f F m} {bytes : Bytes} (frame : F m)
    (writes : (guarded f F).Writes bytes.loc) : F (m.write bytes) := by
  induction bytes generalizing m with
  | nil => exact frame
  | cons b bs ih =>
    have pair := List.forall_mem_cons.1 writes
    exact ih (pair.1.2 _ _ frame) pair.2

/-- Preserve the frame at each request, even within a multi-store instruction. -/
private theorem guard_request {h space f F} {x : InstrState} {q : Req}
    {Q : q.Ans → InstrState → Prop} (frame : F x.mem)
    (wp : ReqWp h space (guarded f F) x q Q) :
    ReqWp h space f x q (fun a y => F y.mem ∧ Q a y) := by
  cases q
  case store =>
    exact ⟨fun a mem => (wp.1 a mem).1, writing frame wp.1, wp.2⟩
  case rmw =>
    refine ⟨fun a mem => (wp.1 a mem).1, fun m same =>
      ⟨writing (f := f) frame ?_, wp.2 m same⟩⟩
    rw [Loc.place_loc]
    exact wp.1
  case translate =>
    exact ⟨⟨frame, wp.1⟩, fun cause => ⟨frame, wp.2.1 cause⟩,
      fun a e => ⟨frame, wp.2.2 a e⟩⟩
  case load =>
    exact wp.imp (.imp_right fun k m same => ⟨frame, k m same⟩) fun k v => ⟨frame, k v⟩
  case any | choice => exact fun a b => ⟨frame, wp a b⟩
  case fetch => exact ⟨wp.1, frame, wp.2⟩
  case fence | persist => exact ⟨frame, wp⟩
  case platform => exact PlatformWp.mono wp fun _ ok => ⟨frame, ok⟩
  all_goals exact fun a => ⟨frame, wp a⟩

/-- Obligations inside a single instruction, including any retries. -/
structure Job extends Context where
  u : UserRegs
  a : IntRegs
  m : Contents
  F : Contents → Prop
  Q : IntRegs → Contents → Prop

namespace Job
variable (p : Job)

/-- The kernel only reads its state, chooses clobbers and resumes. -/
inductive Resume : M UserRegs → Prop
  | done {v} (ok : Matches p.u p.a v) : Resume (.ret v)
  | read {g : State → M UserRegs} (rest : Resume (g p.k)) : Resume (.ask (.getModify id) g)
  | choose {x : interface.Choice} {g : interface.Answer x → M UserRegs}
      (rest : ∀ b, Resume (g b)) : Resume (.ask (.choose x) g)

variable {p} {v : UserRegs}

theorem resume (good : Sound p.toContext) (ok : Matches p.u p.a v) :
    p.Resume (linux.enter p.i v .interrupt) := by
  refine .read ?_
  change p.Resume (growingStack [] _)
  simp only [good.alive, KernelProg.bind, pure, returnLive, refreshRseq, good.noSequences]
  exact .choose fun _ => .done { ok with plain := { ok.plain with } }

theorem retry (good : Sound p.toContext) (ok : Matches p.u p.a v) {la acc cause}
    (mapped : (p.k.space.lookup acc.kind la.toNat).isSome) :
    p.Resume (linux.enter p.i v (.fault (.pageFault la acc cause))) := by
  refine .read ?_
  change p.Resume (growingStack [] _)
  simp only [KernelProg.bind, mapped, ↓reduceIte]
  exact resume good ok

/-- The commit is in user mode and meets the continuation. -/
def Done (b : Regs) (y : InstrState) : Prop :=
  b.inUserMode = true ∧ PrivilegedUnchanged y.saved b ∧
  Matches p.u (intRegs b.user) b.user ∧ p.Q (intRegs b.user) y.mem

/-- Only a delayed page fault on a mapped address, with the original state. -/
def Retry (e : Exception) (y : InstrState) : Prop :=
  y.delayed ∧ Matches p.u p.a y.saved.user ∧ y.mem = p.m ∧
    ∃ la acc cause, e = .pageFault la acc cause ∧ (p.k.space.lookup acc.kind la.toNat).isSome

/-- What remains of this instruction. -/
def Active (m : Contents) : Thread interface State → Prop
  | .absent => False
  | .ready u => m = p.m ∧ Matches p.u p.a u
  | .running r d t => Wp p.h p.k.space (guarded p.f p.F) p.Done p.Retry t ⟨r, m, d⟩
  | .inKernel pins t => m = p.m ∧ pins = .empty ∧ p.Resume t

/-- An instruction cycle meets its obligations on every core. -/
def One (p : Job) : Prop :=
  ∀ j r, Ordinary p.h r → Matches p.u p.a r.user →
    Wp p.h p.k.space (guarded p.f p.F) p.Done p.Retry (x86Isa (p.h.cfg.cpu j) r .instruction)
      ⟨r, p.m, false⟩

end Job

/-- The lone thread's memory view, also at instruction boundaries. -/
structure Here (c : Context) (s : UserMachine interface State) (m : Contents) : Prop where
  others : ∀ j, j ≠ c.i → s.threads.get j = .absent
  kernel : s.kernel = c.k
  running : s.status = none
  mem : Sees c.f s.mem (.thread c.i) m

theorem Here.view_eq {c s m} (here : Here c s m) (good : Sound c) : s.memView c.i = m :=
  Table.ext _ _ fun a => here.mem.same a (good.stable a)

namespace Job
variable (p : Job) (s : UserMachine interface State)

/-- The invariant before commit. -/
structure Holds (m : Contents) : Prop extends Here p.toContext s m where
  frame : p.F m
  active : p.Active m (s.threads.get p.i)

/-- End of this cycle, at a ready state. -/
def Finished : Prop :=
  ∃ m u, Here p.toContext s m ∧ s.threads.get p.i = .ready u ∧
    Matches p.u (intRegs u) u ∧ p.Q (intRegs u) m

/-- The commit must come from a successful instruction. -/
def Result (l : Activity) (t : UserMachine interface State) : Prop :=
  match l with
  | .commit j => j = p.i ∧ p.Finished t
  | _ => ∃ m, p.Holds t m

variable {s p} {m : Contents} {t : UserMachine interface State} {e : Option (Event interface)}
namespace Holds
variable (inv : p.Holds s m)
include inv

theorem at_thread {a} (eq : s.threads.get p.i = a) : p.Active m a := eq ▸ inv.active

theorem empty (i) :
    (s.threads.get i).pinned = [] ∧ (s.threads.get i).contested = [] := by
  by_cases own : i = p.i
  · subst i
    cases h : s.threads.get p.i <;> try exact ⟨rfl, rfl⟩
    rw [(inv.at_thread h).2.1]
    exact ⟨rfl, rfl⟩
  · rw [inv.others i own]
    exact ⟨rfl, rfl⟩

theorem only {i a} (eq : s.threads.get i = a) (present : a ≠ .absent) : i = p.i :=
  Decidable.byContradiction fun other => present (eq ▸ inv.others i other)

theorem change {a mem seen} (sees : Sees p.f mem (.thread p.i) seen) :
    Here p.toContext { s.setThread p.i a with mem } seen :=
  ⟨fun j other => by
    rw [UserMachine.setThread, Threads.get_set', ite_eq_right other, inv.others j other],
    inv.kernel, inv.running, sees⟩

theorem set {a mem seen} (frame : p.F seen) (sees : Sees p.f mem (.thread p.i) seen)
    (active : p.Active seen a) :
    ∃ n, p.Holds { s.setThread p.i a with mem } n :=
  ⟨_, inv.change sees, frame, by
    rw [UserMachine.setThread, Threads.get_set', ite_eq_left rfl]
    exact active⟩

theorem current (good : Sound p.toContext) : s.seenBy linux p.i = s :=
  UserMachine.seenBy_eq (by rw [inv.kernel]; exact good.current)

theorem kernel_step {pins rest} (inside : s.threads.get p.i = .inKernel pins rest)
    (work : KernelStep p.h linux s p.i pins rest e t) :
    e = none ∧ ∃ n, p.Holds t n := by
  obtain ⟨same, rfl, res⟩ := inv.at_thread inside
  cases res with
  | done ok =>
    cases work
    exact ⟨rfl, inv.set inv.frame inv.mem ⟨same, ok⟩⟩
  | read rest =>
    cases work with
    | answer a =>
      cases a
      rw [← inv.kernel] at rest
      exact ⟨rfl, inv.set inv.frame inv.mem ⟨same, rfl, rest⟩⟩
  | choose rest =>
    cases work with
    | answer a =>
      cases a
      exact ⟨rfl, inv.set inv.frame inv.mem ⟨same, rfl, rest _⟩⟩

theorem user_step {old new l mem} (good : Sound p.toContext) (one : p.One)
    (now : s.threads.get p.i = old)
    (step : UserStep x86Isa p.h linux s p.i old (l, e) new mem) :
    e = none ∧ p.Result l { s.setThread p.i new with mem } := by
  have h := inv.at_thread now
  cases step with
  | start j mode hidden =>
    obtain ⟨rfl, ok⟩ := h
    exact ⟨rfl, inv.set inv.frame inv.mem (one j _ ⟨ok.plain, mode.1, hidden⟩ ok)⟩
  | answer answer =>
    obtain ⟨_, wp⟩ := h
    have space : s.space linux = p.k.space := congrArg State.space inv.kernel
    have wp := guard_request inv.frame wp
    rw [← space] at wp
    have ⟨_, sees, rest⟩ :=
      wp.answer good.valid inv.mem (fun j => (inv.empty j).1) answer
    rw [space] at rest
    exact ⟨rfl, inv.set rest.1 sees rest.2⟩
  | @sample _ _ x => cases x <;> exact h.2.elim
  | pageFault cause => exact ⟨rfl, inv.set inv.frame inv.mem (h.2.2.1 cause)⟩
  | commit user =>
    exact ⟨rfl, rfl, _, _, inv.change inv.mem, s.get_set .., h.2.2⟩
  | syscall entered => cases h.1.symm.trans entered
  | fault => cases h.1
  | delayedFault =>
    obtain ⟨_, ok, same, _, _, _, rfl, mapped⟩ := h
    exact ⟨rfl, inv.set inv.frame inv.mem ⟨same, rfl, retry good ok mapped⟩⟩
  | interrupt => exact ⟨rfl, inv.set inv.frame inv.mem ⟨h.1, rfl, resume good h.2⟩⟩
  | signal due =>
    rw [inv.kernel, good.calm] at due
    cases due

theorem step {ω} {W : World interface ω} {z z' : Closed interface State ω} {l}
    (state : z.machine = s) (good : Sound p.toContext) (one : p.One) (quiet : W.Passive)
    (move : z.Step x86Isa p.h linux W l z') : p.Result l.activity z'.machine := by
  subst s
  cases move with
  | ofWorld => exact ⟨m, inv⟩
  | sync step heard =>
    cases step with
    | user now step =>
      cases inv.only now (by intro e; subst e; cases step)
      rw [inv.current good] at step
      cases (inv.user_step good one now step).1
    | kernel inside work =>
      cases inv.only inside nofun
      rw [inv.current good] at work
      cases (inv.kernel_step inside work).1
    | act => cases heard with | act moves => exact absurd moves (quiet.still _ _ _ _)
    | reread i _ eq => cases (z.undisturbed (inv.empty i).2).symm.trans eq
  | ofMachine step =>
    cases step with
    | user now step =>
      cases inv.only now (by intro e; subst e; cases step)
      rw [inv.current good] at step
      exact (inv.user_step good one now step).2
    | kernel inside work =>
      cases inv.only inside nofun
      rw [inv.current good] at work
      exact (inv.kernel_step inside work).2
    | @contest i _ _ _ race => rw [(inv.empty i).1] at race; cases race
    | memory step => exact ⟨m, { inv with mem := inv.mem.internal step }⟩
    | prefetch => exact ⟨m, { inv with mem := inv.mem.addCopy good.valid }⟩
    | forget => exact ⟨m, { inv with mem := inv.mem.setPrefetched nofun }⟩
    | stutter => exact ⟨m, inv⟩

theorem modelled (good : Sound p.toContext) (i) :
    (s.threads.get i).Modelled linux (s.seenBy linux i).kernel i := by
  by_cases own : i = p.i
  · subst i
    rw [inv.current good, inv.kernel]
    cases eq : s.threads.get p.i with
    | absent | ready => trivial
    | running _ _ t =>
      have h := inv.at_thread eq
      cases t with
      | ask => exact .inl h.1
      | ret =>
        rw [Thread.Modelled, h.1]
        exact h.2.1
      | exit e => cases e <;> first | trivial | exact h.elim
    | inKernel =>
      obtain ⟨_, rfl, res⟩ := inv.at_thread eq
      cases res with
      | done | read => rfl
      | choose => exact ⟨answerExists _, rfl⟩
  · rw [inv.others i own]
    trivial

theorem eager {ω} {W : World interface ω} {z : Closed interface State ω}
    (state : z.machine = s) : ¬ z.blocked linux W p.i := by
  subst s
  rw [Closed.blocked]
  cases eq : z.threads.get p.i with
  | absent => exact (inv.at_thread eq).elim
  | inKernel => cases (inv.at_thread eq).2.2 <;> nofun
  | _ => nofun

end Holds
end Job

/-- All exceptions before commit are page-ins, never Linux signal faults. -/
def Safe {ω} (W : World interface ω) (c : Context) (z : Closed interface State ω) : Prop :=
  z.Modelled linux W ∧ z.status = none ∧
    ∀ r d e, z.threads.get c.i = .running r d (.exit (.raise e)) →
      d ∧ ∃ la acc cause, e = .pageFault la acc cause ∧
        (c.k.space.lookup acc.kind la.toNat).isSome

variable {ω : Type} {W : World interface ω} {z start : Closed interface State ω}
  {p : Job} {m : Contents}

theorem Job.Holds.safe (inv : p.Holds z.machine m) (good : Sound p.toContext)
    (quiet : W.Passive) : Safe W p.toContext z := by
  refine ⟨?_, inv.running, fun _ _ _ eq => ⟨(inv.at_thread eq).1, (inv.at_thread eq).2.2.2⟩⟩
  have inside {i pins rest} (eq : z.threads.get i = .inKernel pins rest) : p.Resume rest := by
    cases inv.only eq nofun
    exact (inv.at_thread eq).2.2
  exact {
    machine.threads := inv.modelled good
    machine.raceFree := fun i _ _ _ => by rw [(inv.empty i).1]; rfl
    describes := fun _ _ _ _ _ _ eq => by cases inside eq
    describesChange := fun i _ _ eq => nomatch (z.undisturbed (inv.empty i).2).symm.trans eq
    promises.replies := fun _ _ _ _ _ _ eq => by cases inside eq
    promises.samples := by
      intro i _ _ x _ eq
      cases inv.only eq nofun
      cases x <;> exact (inv.at_thread eq).2.elim
    promises.acts := fun _ _ owes =>
      ⟨none, (quiet.able _ _ owes).imp fun _ moves => ⟨moves, rfl⟩⟩
    defined := fun _ _ _ _ moves => absurd moves (quiet.still _ _ _ _)
    worldRaceFree := fun _ _ _ _ moves => absurd moves (quiet.still _ _ _ _) }

theorem Job.advance {r : Run x86Isa p.h linux W start}
    (good : Sound p.toContext) (quiet : W.Passive) (one : p.One) (fair : r.Fair)
    {t} (now : p.Holds (r.state t).machine m) :
    ∃ u, t ≤ u ∧ (r.label u).activity = .commit p.i ∧
      (∀ j, t ≤ j → j ≤ u → Safe W p.toContext (r.state j) ∧
        p.F ((r.state j).memView p.i)) ∧
      (∀ j, t ≤ j → j < u → (r.label j).activity ≠ .commit p.i) ∧
      p.Finished (r.state (u + 1)).machine := by
  obtain ⟨v, later, turn⟩ := fair.runs p.i t
  induction d : v - t generalizing t m
  all_goals
    have step := now.step rfl good one quiet (r.step t)
    by_cases eq : (r.label t).activity = .commit p.i
    · rw [eq] at step
      refine ⟨t, Nat.le_refl _, eq, ?_, by intros; omega, step.2⟩
      intro j a b
      rw [Nat.le_antisymm b a]
      exact ⟨now.safe good quiet, (now.toHere.view_eq good) ▸ now.frame⟩
    have next : ∃ n, p.Holds (r.state (t + 1)).machine n := by
      cases label : (r.label t).activity <;> rw [label] at step <;> try exact step
      exact absurd (label.trans (congrArg _ step.1)) eq
    have lt : t < v := by
      apply Decidable.byContradiction
      intro h
      have e : v = t := by omega
      subst v
      exact eq (turn.resolve_right (now.eager rfl))
    try omega
  rename_i n ih
  obtain ⟨_, holds⟩ := next
  obtain ⟨u, le, commit, safe, idle, done⟩ := ih holds lt (by omega)
  refine ⟨u, by omega, commit, ?_, ?_, done⟩
  · intro j a b
    rcases Nat.eq_or_lt_of_le a with rfl | h
    · exact ⟨now.safe good quiet, (now.toHere.view_eq good) ▸ now.frame⟩
    · exact safe j h b
  · intro j a b
    rcases Nat.eq_or_lt_of_le a with rfl | h
    · exact eq
    · exact idle j h b

end Bzip2Amd64.Execution

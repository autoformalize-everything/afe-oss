import Bzip2Amd64.Execution
import Bzip2Amd64.Listing

/-!
# A System V integer call

A bounded weakest precondition counts user instructions, including RET. The bound
may depend on the initial state. Memory means the calling thread's view including
its buffered stores. Frame permissions name linear addresses and cover every alias.
-/

namespace Bzip2Amd64
open X86 X86.User X86.User.Linux Execution

/-- Inputs to the function specification. -/
structure Entry where
  regs : IntRegs
  space : AddressSpace
  mem : Contents

/-- The virtual bytes the result is allowed to change and its value relation. -/
structure Post where
  writes : Entry → Nat → Prop
  result : Entry → U64 → Contents → Prop

/-- The ABI frame at each instruction boundary. Depth includes the red zone used. -/
def Frame (e : Entry) (depth : Nat) (post : Post) (m : Contents) : Prop :=
  ∀ kind la a, e.space.lookup kind la = some a →
    ¬post.writes e la →
    ¬(la < (e.regs.gpr.get .rsp).toNat ∧ (e.regs.gpr.get .rsp).toNat ≤ la + depth) →
    m.get a = e.mem.get a

/-- The integer part of a normal return. -/
structure Returned (e : Entry) (ret : U64) (post : Post) (b : IntRegs) (m : Contents) :
    Prop where
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = e.regs.gpr.get .rsp + 8#64
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.gpr.get g = e.regs.gpr.get g
  direction : b.flags.df = e.regs.flags.df
  result : post.result e (b.gpr.get .rax) m

/-- The listing at the entry RIP on this machine. -/
structure Loaded (c : Context) (lines : List Line) (base : Nat) (m : Contents) : Prop where
  features : ∀ j, baseFeatures.all (c.h.cfg.cpu j).has = true
  code : ∀ l ∈ lines, PointsTo c.k.space c.f m .execute (base + l.offset) l.bytes
  low : ∀ l ∈ lines, base + l.offset + l.bytes.length ≤ 2 ^ 47

/-- Entry conditions shared by integer functions, in addition to their own preconditions. -/
structure Called (c : Context) (lines : List Line) (a : IntRegs) (m : Contents) (ret : U64) :
    Prop where
  loaded : Loaded c lines a.rip.toNat m
  direction : a.flags.df = false
  aligned : (a.gpr.get .rsp).toNat % 16 = 8
  low : (a.gpr.get .rsp).toNat < 2 ^ 47
  slot : PointsTo c.k.space c.f m .read (a.gpr.get .rsp).toNat ret.toBytes
  target : ret.toNat < 2 ^ 47

/-- A cycle against the full ISA, with any non-integer user registers. -/
def Cycle (c : Context) (a : IntRegs) (m : Contents) (Q : IntRegs → Contents → Prop) : Prop :=
  ∀ u, @Job.One ⟨c, u, a, m, Q⟩

/-- Reach the postcondition within the budget, keeping the memory frame throughout. -/
def Path (c : Context) (F : Contents → Prop) (Q : IntRegs → Contents → Prop) :
    Nat → IntRegs → Contents → Prop
  | 0, a, m => F m ∧ Q a m
  | n + 1, a, m => F m ∧ (Q a m ∨ Cycle c a m (Path c F Q n))

/-- Total correctness of a function at any entry address with this listing. -/
def CallOk (lines : List Line) (depth : Nat) (pre : Entry → Prop) (post : Post) : Prop :=
  ∀ c a m ret, Called c lines a m ret →
    let e : Entry := ⟨a, c.k.space, m⟩
    pre e → ∃ n, Path c (Frame e depth post) (Returned e ret post) n a m

/-- A loaded, certified instruction reduces a cycle to the model's dispatch rule. -/
theorem Loaded.cycle {c : Context} {lines base a m Q} {l : Line}
    (held : Loaded c lines base m) (mem : l ∈ lines) (dec : l.Decodes)
    (pc : a.rip.toNat = base + l.offset)
    (run : ∀ (s : WpEnv) (x : InstrState), Plain x.saved.user → s.Restarts x →
      s.space = c.k.space → s.footprint = c.f → x.mem = m →
      s.Computes l.insn { a with rip := Bits.ofNat 64 (base + l.offset + l.bytes.length) } x Q) :
    Cycle c a m Q := by
  intro u j r o ok
  let p : Job := ⟨c, u, a, m, Q⟩
  let s : WpEnv := ⟨c.h, c.k.space, c.f, p.Retry, c.h.cfg.cpu j, r⟩
  have restart : s.Restarts ⟨r, m, false⟩ :=
    fun _ _ _ granted => ⟨rfl, ok, rfl, _, _, _, rfl, granted⟩
  have regs : intRegs r.user = a := ok.regs
  have ip : r.rip.toNat = base + l.offset := (congrArg (·.rip.toNat) regs).trans pc
  have next : intRegs (fetched r.user l.bytes.length) =
      { a with rip := Bits.ofNat 64 (base + l.offset + l.bytes.length) } := by
    rw [← regs, ← ip, Bits.ofNat, BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  rw [x86Isa, isaWithin_plain o.system.runsPlainly]
  refine WpEnv.Wp.cycle (s := s) (i := l.insn) (Q := p.Done) (bytes := l.bytes)
    rfl rfl o rfl (ip ▸ held.low l mem) (ip ▸ held.code l mem)
    (fun _ => dec _ rfl (held.features j)) restart ?_
  refine (run s _ o.user restart rfl rfl rfl _ (o.fetched _) next).mono ?_
  rintro _ _ ⟨_, _, _⟩ ⟨rfl, b, rfl, q⟩
  exact ⟨o.user.noStep, o.inUser,
    ⟨rfl, ⟨o.hidden, .same _⟩, ⟨rfl, rfl, o.user.data⟩,
      ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨{ o.user with }, rfl, ok.mxcsr, ok.control⟩, q⟩

variable {ω : Type} {W : World interface ω} {z : Closed interface State ω}
  {c : Context} {r : Run x86Isa c.h linux W z}

/-- The model's actual memory view at a boundary, including buffered stores. -/
theorem Execution.Here.view_eq {s m} (here : Here c s m) (good : Sound c) : s.memView c.i = m :=
  Table.ext _ _ fun a => here.mem.same a (good.stable a)

/-- A finite interval of a run. Each link consumes one commit, however many
microsteps and retries precede it. The frame holds at all instruction boundaries. -/
inductive Segment (c : Context) (r : Run x86Isa c.h linux W z) (F : Contents → Prop) :
    Nat → Nat → Nat → Prop
  | stop {n t} (frame : F ((r.state t).memView c.i)) : Segment c r F n t t
  | next {n t u v} (frame : F ((r.state t).memView c.i)) (le : t ≤ u)
      (commit : (r.label u).activity = .commit c.i)
      (safe : ∀ j, t ≤ j → j ≤ u → Safe W c (r.state j))
      (first : ∀ j, t ≤ j → j < u → (r.label j).activity ≠ .commit c.i)
      (rest : Segment c r F n (u + 1) v) : Segment c r F (n + 1) t v

theorem Path.sound {F Q n a m t u v}
    (path : Path c F Q n a m) (good : Sound c) (quiet : W.Passive) (fair : r.Fair)
    (here : Here c (r.state t).machine m) (ready : (r.state t).threads.get c.i = .ready v)
    (ok : Matches u a v) :
    ∃ j b, Segment c r F n t j ∧ (r.state j).threads.get c.i = .ready b ∧
      Matches u (intRegs b) b ∧ Here c (r.state j).machine ((r.state j).memView c.i) ∧
      Q (intRegs b) ((r.state j).memView c.i) := by
  induction n generalizing a m t v
  all_goals
    rw [Path] at path
    have frame : F ((r.state t).memView c.i) := (here.view_eq good) ▸ path.1
    have stop (q : Q a m) (budget : Nat) :
        ∃ j b, Segment c r F budget t j ∧ (r.state j).threads.get c.i = .ready b ∧
          Matches u (intRegs b) b ∧ Here c (r.state j).machine ((r.state j).memView c.i) ∧
          Q (intRegs b) ((r.state j).memView c.i) :=
      ⟨t, v, .stop frame, ready, ok.regs ▸ ok, (here.view_eq good) ▸ here,
        (here.view_eq good) ▸ ok.regs ▸ q⟩
  case zero => exact stop path.2 _
  case succ n ih =>
    obtain q | cycle := path.2
    · exact stop q _
    let p : Job := ⟨c, u, a, m, Path c F Q n⟩
    have holds : p.Holds (r.state t).machine m :=
      ⟨here, show p.Active m ((r.state t).threads.get c.i) by rw [ready]; exact ⟨rfl, ok⟩⟩
    obtain ⟨j, le, commit, safe, first, _, _, next, there, kept, tail⟩ :=
      Job.advance (p := p) good quiet (cycle u) fair holds
    obtain ⟨k, b, rest, endState⟩ := ih tail next there kept
    exact ⟨k, b, .next frame le commit safe first rest, endState⟩

/-- From the listing contract to every fair execution of the full x86 Linux model. -/
theorem CallOk.sound {lines depth pre post a m ret u}
    (call : CallOk lines depth pre post) (good : Sound c) (quiet : W.Passive)
    (here : Here c z.machine m) (ready : z.threads.get c.i = .ready u)
    (plain : Plain u) (regs : intRegs u = a) (called : Called c lines a m ret)
    (input : pre ⟨a, c.k.space, m⟩) (fair : r.Fair) :
    let e : Entry := ⟨a, c.k.space, m⟩
    ∃ n j b, Segment c r (Frame e depth post) n 0 j ∧
      (r.state j).threads.get c.i = .ready b ∧
      Matches u (intRegs b) b ∧ Here c (r.state j).machine ((r.state j).memView c.i) ∧
      Returned e ret post (intRegs b) ((r.state j).memView c.i) := by
  obtain ⟨n, path⟩ := call c a m ret called input
  exact ⟨n, path.sound (t := 0) (v := u) good quiet fair
    (by rw [r.first]; exact here) (by rw [r.first]; exact ready)
    ⟨plain, regs, rfl, rfl⟩⟩

end Bzip2Amd64

import fn.BZ2_bzBuffToBuffCompress.Lifted
import fn.BZ2_bzBuffToBuffDecompress.ParamError

/-! Allocation and argument checks at bzlib.c:1259-1269. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzBuffToBuffDecompress (stream or_ofBool killStack_push)

def bad (d len src : Ptr) (level v wf : BitVec 32) : Bool :=
  d == .null || len == .null || src == .null ||
    level.slt 1 || (9 : BitVec 32).slt level || v.slt 0 || (4 : BitVec 32).slt v ||
    wf.slt 0 || (250 : BitVec 32).slt wf

theorem check (E : Env) (m : Mem) (d len src : Ptr) (n : Bits 32) (level v wf : BitVec 32)
    (hs : StackRoom E m 5408) (ud : Usable m d) (ul : Usable m len) (us : Usable m src)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb d len src n level v wf)).run m =
      (Step.run (step E) fuel (if bad d len src level v wf then
        .bb58 (BitVec.ofInt 32 (-2)) else .bb26 d len src n level v wf (.mem m.size 0))).run
          (m.push (stream E m)) := by
  have room : Mem.stackUse m + Mem.reserve 80 ≤ E.stack := by
    have : Mem.reserve 80 = 96 := rfl
    unfold StackRoom at hs
    omega
  have up : ∀ {p}, Usable m p → Usable (m.push (stream E m)) p := by
    intro p h
    cases p with
    | mem b o =>
      obtain ⟨x, hx, hl⟩ := h
      have := (Array.getElem?_eq_some_iff.mp hx).1
      exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hx], hl⟩
    | null | fn => trivial
    | noprov | invalid => exact h
  have al : (alloca E 80).run m = .ok (.mem m.size 0, m.push (stream E m)) := run_alloca E 80 m room
  rw [run_step_succ]
  by_cases h : bad d len src level v wf = true <;> unfold bad at h ⊢ <;>
    simp only [step, bb, run_bind, al, run_ptrEq (up ud) (usable_null _),
    run_ptrEq (up ul) (usable_null _), run_ptrEq (up us) (usable_null _), bits_simp,
    or_ofBool, Bits.run_branch, h, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem BZ2_bzBuffToBuffCompress_param_error (E : Env) (m : Mem) (d len src : Ptr)
    (n : Bits 32) (level v wf : BitVec 32) (hs : StackRoom E m 5408)
    (ud : Usable m d) (ul : Usable m len) (us : Usable m src)
    (h : bad d len src level v wf = true) (fuel : Nat) :
    (lifted E (fuel + 2) d len src n level v wf).run m =
      .ok (BitVec.ofInt 32 (-2), m.push { stream E m with live := false }) := by
  rw [← killStack_push m (stream E m) rfl]
  refine run_frame _ _ _ _ ?_
  rw [check E m d len src n level v wf hs ud ul us (fuel + 1), ite_eq_left h, run_step_succ]
  rfl

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

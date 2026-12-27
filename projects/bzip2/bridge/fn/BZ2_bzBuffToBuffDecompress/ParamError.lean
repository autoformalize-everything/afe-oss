import fn.BZ2_bzBuffToBuffDecompress.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzBuffToBuffDecompress`: the parameter error (`bzlib.c:1313-1317`)

A null `dest`, `destLen` or `source`, a `small` other than 0 and 1, or a `verbosity` outside 0
to 4: the function returns `BZ_PARAM_ERROR` (-2), makes no call and writes nothing. The memory it
leaves is the caller's with one more object, its own `bz_stream`, dead.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge

theorem or_ofBool (a b : Bool) : Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- The condition of `bzlib.c:1313-1316`. -/
def BadParameter (dest destLen source : Ptr) (small verbosity : BitVec 32) : Prop :=
  dest = .null ∨ destLen = .null ∨ source = .null ∨ (small ≠ 0 ∧ small ≠ 1) ∨
    verbosity.slt 0 = true ∨ (4 : BitVec 32).slt verbosity = true

/-- The function's `bz_stream` (`bzlib.c:1310`) as the `alloca` leaves it. -/
def stream (E : Env) (m : Mem) : Obj :=
  { bytes := Array.replicate 80 .undef, kind := .stack, addr := some (E.stackPlace m 80) }

theorem killStack_push (m : Mem) (o : Obj) (h : o.kind = .stack) :
    killStack m.size (m.push o) = m.push { o with live := false } := by
  refine Array.ext_getElem? fun i => ?_
  simp only [killStack, Array.getElem?_mapIdx, Array.getElem?_push]
  by_cases e : i = m.size
  · simp [e, h]
  · rw [ite_eq_right e, ite_eq_right e]
    cases c : m[i]? with
    | none => rfl
    | some x =>
      have := (Array.getElem?_eq_some_iff.mp c).1
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (by omega)]

/-- **`BZ_PARAM_ERROR`**: at most four blocks, and nothing of the caller's is written. The three
pointers must be usable, since each is compared with `NULL`. `sourceLen` is not looked at. -/
theorem BZ2_bzBuffToBuffDecompress_param_error (E : Env) (m : Mem) (dest destLen source : Ptr)
    (sourceLen : Bits 32) (small verbosity : BitVec 32) (hs : StackRoom E m 112)
    (ud : Usable m dest) (ul : Usable m destLen) (us : Usable m source)
    (bad : BadParameter dest destLen source small verbosity) (fuel : Nat) :
    (lifted E (fuel + 4) dest destLen source sourceLen small verbosity).run m =
      .ok (BitVec.ofInt 32 (-2), m.push { stream E m with live := false }) := by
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
  rw [← killStack_push m (stream E m) rfl]
  unfold lifted
  refine run_frame _ _ _ _ ?_
  have al : (alloca E 80).run m = .ok (.mem m.size 0, m.push (stream E m)) := run_alloca E 80 m room
  by_cases null : dest = .null ∨ destLen = .null ∨ source = .null
  · have c : (dest == Ptr.null || destLen == Ptr.null || source == Ptr.null) = true := by
      simpa [or_assoc] using null
    simp only [run_step_succ, step, bb, run_bind, al, run_ptrEq (up ud) (usable_null _),
      run_ptrEq (up ul) (usable_null _), run_ptrEq (up us) (usable_null _), bits_simp, or_ofBool,
      Bits.run_branch, c, ↓reduceIte, run_pure, bb55]
  · have c : (dest == Ptr.null || destLen == Ptr.null || source == Ptr.null) = false := by
      simpa [and_assoc] using null
    have rest : (small ≠ 0 ∧ small ≠ 1) ∨
        (verbosity.slt 0 || (4 : BitVec 32).slt verbosity) = true := by
      unfold BadParameter at bad
      rw [Bool.or_eq_true]
      tauto
    by_cases sm : small ≠ 0 ∧ small ≠ 1
    · have s0 : (small == (0 : BitVec 32)) = false := by simpa using sm.1
      have s1 : (small == (1 : BitVec 32)) = false := by simpa using sm.2
      simp only [run_step_succ, step, bb, run_bind, al, run_ptrEq (up ud) (usable_null _),
        run_ptrEq (up ul) (usable_null _), run_ptrEq (up us) (usable_null _), bits_simp, or_ofBool,
        Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure, bb11, Bits.run_switch, s0,
        s1, bb55]
    · have v := rest.resolve_left sm
      have : small = 0 ∨ small = 1 := by tauto
      rcases this with rfl | rfl <;>
        simp only [run_step_succ, step, bb, run_bind, al, run_ptrEq (up ud) (usable_null _),
          run_ptrEq (up ul) (usable_null _), run_ptrEq (up us) (usable_null _), bits_simp, or_ofBool,
          Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure, bb11, Bits.run_switch,
          bb15, v, bb55, BEq.rfl, show ((1 : BitVec 32) == 0) = false from rfl]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

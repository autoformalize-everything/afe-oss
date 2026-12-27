import fn.BZ2_bzBuffToBuffDecompress.ParamError

/-!
# The valid-argument path to initialization

The first three blocks of the lifted wrapper allocate its local `bz_stream` and
check the public API parameters (`bzlib.c:1310-1317`).  This lemma leaves the
subsequent proof at the block that initializes the callbacks.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge

/-- Usable caller pointers remain usable when the local stream is allocated. -/
private theorem usable_stream {E : Env} {m : Mem} {p : Ptr} (h : Usable m p) :
    Usable (m.push (stream E m)) p := by
  cases p with
  | mem b o =>
    obtain ⟨x, hx, hl⟩ := h
    have lt := (Array.getElem?_eq_some_iff.mp hx).1
    exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hx], hl⟩
  | null | fn => trivial
  | noprov | invalid => exact h

/-- Valid public parameters reach the callback initialization block after the
three entry blocks. The caller's objects are unchanged; the only new object is
the uninitialized stack stream (`bzlib.c:1310-1319`). -/
theorem valid_prefix (E : Env) (m : Mem) (dest destLen source : Ptr)
    (sourceLen : Bits 32) (small verbosity : BitVec 32)
    (hs : StackRoom E m 112)
    (ud : Usable m dest) (ul : Usable m destLen) (us : Usable m source)
    (dn : dest ≠ .null) (ln : destLen ≠ .null) (sn : source ≠ .null)
    (mode : small = 0 ∨ small = 1)
    (verb : (verbosity.slt 0 || (4 : BitVec 32).slt verbosity) = false)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 3)
      (.bb dest destLen source sourceLen small verbosity)).run m =
      (Step.run (step E) fuel
        (.bb20 dest destLen source sourceLen small verbosity (.mem m.size 0))).run
          (m.push (stream E m)) := by
  have room : Mem.stackUse m + Mem.reserve 80 ≤ E.stack := by
    have : Mem.reserve 80 = 96 := rfl
    unfold StackRoom at hs
    omega
  have al : (alloca E 80).run m = .ok (.mem m.size 0, m.push (stream E m)) :=
    run_alloca E 80 m room
  have c : (dest == Ptr.null || destLen == Ptr.null || source == Ptr.null) = false := by
    simp [dn, ln, sn]
  rcases mode with rfl | rfl
  · simp only [show fuel + 3 = fuel + 1 + 1 + 1 by omega,
      run_step_succ, step, bb, run_bind, al,
      run_ptrEq (usable_stream ud) (usable_null _),
      run_ptrEq (usable_stream ul) (usable_null _),
      run_ptrEq (usable_stream us) (usable_null _), bits_simp, or_ofBool,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure,
      bb11, Bits.run_switch, BEq.rfl, bb15, verb]
  · simp only [show fuel + 3 = fuel + 1 + 1 + 1 by omega,
      run_step_succ, step, bb, run_bind, al,
      run_ptrEq (usable_stream ud) (usable_null _),
      run_ptrEq (usable_stream ul) (usable_null _),
      run_ptrEq (usable_stream us) (usable_null _), bits_simp, or_ofBool,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure,
      bb11, Bits.run_switch, BEq.rfl, show ((1 : BitVec 32) == 0) = false from rfl,
      bb15, verb]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

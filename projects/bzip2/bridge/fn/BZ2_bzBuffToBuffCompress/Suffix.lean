import fn.BZ2_bzBuffToBuffCompress.End

/-! Update destLen only on BZ_STREAM_END. Every branch calls End. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address write)
open BZ2_bzBuffToBuffDecompress (same_write)
open BZ2_bzCompressInit (get?_write_ne)

variable {E : Env} {m t u : Mem} {a : Args}

def finalLen (a : Args) (u : Mem) : Mem :=
  if a.answer.status = .streamEnd then
    write u a.len 0 (encode 32 (BitVec.ofNat 32 a.answer.produced.size))
  else u

def after (m : Mem) (a : Args) (u : Mem) := killStack m.size (closed m (finalLen a u))

theorem Length.store {n : Nat} {p : Address} (h : Length u p n) (v : BitVec 32) :
    (Bridge.store (Bits.ofBitVec v) p.ptr 4).run u =
      .ok ((), write u p 0 (encode 32 v)) := by
  obtain ⟨al, x, e, l, wr, z, _⟩ := h
  unfold Address.ptr
  rw [run_store e l wr (by omega) (by omega) (by omega), Int.toNat_natCast]
  have modif (f : Obj → Obj) : u.modify p.block f = u.set! p.block (f x) := by
    obtain ⟨hb, ho⟩ := Array.getElem?_eq_some_iff.mp e
    apply Array.toList_inj.mp
    simp [Array.set!, Array.setIfInBounds, hb, List.modify_eq_set, ho]
  unfold write
  rw [modif, Nat.add_zero]

theorem finalLen_kept (h : Api E m a) (u : Mem) : Kept m u (finalLen a u) := by
  intro b hb
  unfold finalLen
  split
  · exact get?_write_ne (Nat.ne_of_lt (lt_of_lt_of_le h.len_lt hb)) _ _
  · rfl

theorem suffix (h : Api E m a) (hs : StackRoom E m 5408)
    (heap : Heap E m) (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (d : Done E m a t u) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (branch a.len.ptr (base m.size).ptr a.answer.status)).run u =
      .ok (result a.answer.status, closed m (finalLen a u)) := by
  have room : StackRoom E u 0 := by
    have := (d.made.room hs).of_same d.moved.same
    unfold StackRoom at *
    omega
  have room' : StackRoom E (finalLen a u) 0 := by
    unfold finalLen
    split
    · exact room.of_same (same_write ..)
    · exact room
  have call := close_call heap df he d (finalLen_kept h u) room'
  by_cases ok : a.answer.status = .streamEnd
  · have le := d.moved.out_le
    have subeq : BitVec.ofNat 32 a.cap - BitVec.ofNat 32 (a.cap - a.answer.produced.size) =
        BitVec.ofNat 32 a.answer.produced.size := by
      rw [bsW.ofNat_sub32 _ _ (by omega) h.out_lt, Nat.sub_sub_self le]
    simp only [finalLen, ok, ↓reduceIte] at call ⊢
    simp only [branch, result, run_step_succ, step, bb48, run_bind, d.avail.1, d.avail.2,
      (d.len h).load, run_sub (nsw := false) (nuw := false) (by simp) (by simp), subeq,
      (d.len h).store, call, Val.run_asInt, run_pure, bb58, reduceCtorEq, ↓reduceIte]

  · by_cases full : a.answer.status = .finishOk
    · simp only [finalLen, ok, ↓reduceIte] at call ⊢
      simp only [branch, result, full, reduceCtorEq, ↓reduceIte, run_step_succ, step, bb54,
        run_bind, call, Val.run_asInt, run_pure, bb58]
    · simp only [finalLen, ok, ↓reduceIte] at call ⊢
      simp only [branch, result, ok, full, ↓reduceIte, run_step_succ, step, bb56,
        run_bind, call, Val.run_asInt, run_pure, bb58, Bits.phi, BZ2_bzCompress.code]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

import fn.BZ2_bzclose.Lifted
import fn.BZ2_bzclose.Ending
import fn.BZ2_bzwrite.Run

/-!
# `BZ2_bzclose`: its blocks

`Goes E n l m l' m'`: from the block `l` in the memory `m` the function comes to the block `l'` in
`m'` within `n` blocks.

* `goes_enter`: `bzerr`, the null test, and the two loads from the handle (`bzlib.c:1522-1524`).
  They are all the function's own loads from it.
* `goes_first`, `goes_second`, `goes_read`: the inner closes (`bzlib.c:1525-1530`).
* `goes_fclose`: the comparisons with `stdin` and `stdout`, and `fclose` (`bzlib.c:1532-1534`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code)
open BZ2_bzCompressInit (field)
open BZ2_bzDecompressInit (Region)
open BZ2_bzWriteOpen (gep_handle gep_handle_nil)
open BZ2_bzWrite (load_field loadPtr_field)
open BZ2_bzwrite (slot inside code_tests)
open unRLE_obuf_to_output_SMALL (decode_encode32)

/-- Within `n` blocks, from `l` in `m` to `l'` in `m'`. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, le_rfl, fun fuel => by rw [run_step_succ, h]⟩

end Goes

variable {E : Env} {Lb : Lib} {m t t' : Mem} {n : Nat} {f : Ptr}

/-- The block that returns ends the run, and the end of the frame ends `bzerr`. -/
theorem returns {arg : Ptr} (h : Goes E n (.bb arg) m .bb25 t) :
    ∃ k ≤ n + 1, ∀ fuel, (lifted E (fuel + k) arg).run m = .ok ((), killStack m.size t) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => run_frame _ _ _ _ ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb25, run_pure]

theorem run_slot (hs : StackRoom E m 5328) :
    (alloca E 4).run m = .ok (.mem m.size 0, inside E m) :=
  run_alloca E 4 m (by unfold StackRoom at hs; simp only [Mem.reserve]; omega)

/-- A null handle (`bzlib.c:1522`). -/
theorem goes_null (hs : StackRoom E m 5328) : Goes E 1 (.bb .null) m .bb25 (inside E m) := by
  refine Goes.one ?_
  simp only [step, bb, run_bind, run_slot hs, run_ptrEq (usable_null _) (usable_null _),
    BEq.rfl, Bits.run_branch, ↓reduceIte, run_pure]

/-- **The two loads from the handle** (`bzlib.c:1523-1524`): `handle`, and `writing`. -/
theorem goes_enter (hs : StackRoom E m 5328) (r : Region (inside E m) ⟨n, 0⟩ 5104)
    (hf : field (inside E m) ⟨n, 0⟩ 0 8 = some (encodePtr f)) {v : BitVec 8}
    (hw : field (inside E m) ⟨n, 0⟩ 5012 1 = some (encode 8 v)) :
    Goes E 2 (.bb (.mem n 0)) m
      (if v = 0 then .bb16 (.mem n 0) (.mem m.size 0) f
        else .bb11 (.mem n 0) (.mem m.size 0) f) (inside E m) := by
  have ne : ((Ptr.mem n 0) == Ptr.null) = false := by rfl
  refine Goes.trans (n := 1) (n' := 1) (l' := .bb3 (.mem n 0) (.mem m.size 0))
    (m' := inside E m) (Goes.one ?_) (Goes.one ?_)
  · have us : Usable (inside E m) (.mem n 0) := r.usable
    simp only [step, bb, run_bind, run_slot hs, run_ptrEq us (usable_null _), ne,
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  · have l1 := loadPtr_field r hf (by decide) (by decide)
    have g := gep_handle r (o := 0) (i := 5012) (by decide) (by decide) (by decide)
    have l2 := load_field (w := 8) (align := 4) (by decide) r hw
      (BZ2_bzWrite.decode_encode8 v) (by decide) (by decide) (by decide)
    simp only [step, bb3]
    rw [run_bind, gep_handle_nil r]
    dsimp only
    rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl, l1]
    dsimp only
    rw [run_bind, show ((0 : Nat) : Int) = 0 from rfl, g]
    dsimp only
    rw [run_bind, show (0 + 5012 : Int) = ((5012 : Nat) : Int) from rfl, l2]
    simp only [bits_simp, run_bind, Bits.run_branch]
    by_cases h0 : v = 0
    · subst h0; rfl
    · have : (v != 0) = true := bne_iff_ne.mpr h0
      simp only [this, h0, ↓reduceIte, run_pure]

/-- `BZ2_bzWriteClose(&bzerr, b, 0, NULL, NULL)` and the test of `bzerr` (`bzlib.c:1525-1526`). -/
theorem goes_first {b i : Ptr} {c : Code}
    (call : (E.call "BZ2_bzWriteClose" [.ptr i, .ptr b, .int 32 (0 : BitVec 32), .ptr .null,
      .ptr .null]).run m = .ok (.void, t))
    (read : (load 32 i 4).run t = .ok (BitVec.ofInt 32 c.value, t)) :
    Goes E 1 (.bb11 b i f) m (if c = .ok then .bb17 f else .bb14 b f) t := by
  refine Goes.one ?_
  simp only [step, bb11]
  rw [run_bind, call]
  dsimp only
  rw [run_bind, read]
  simp only [bits_simp, run_bind, Bits.run_branch, bne, (code_tests c).1]
  by_cases h : c = .ok <;> simp [h] <;> rfl

/-- `BZ2_bzWriteClose(NULL, b, 1, NULL, NULL)` (`bzlib.c:1527`). -/
theorem goes_second {b : Ptr}
    (call : (E.call "BZ2_bzWriteClose" [.ptr .null, .ptr b, .int 32 (1 : BitVec 32), .ptr .null,
      .ptr .null]).run m = .ok (.void, t)) :
    Goes E 1 (.bb14 b f) m (.bb17 f) t := by
  refine Goes.one ?_
  simp only [step, bb14]
  rw [run_bind, call]
  rfl

/-- `BZ2_bzReadClose(&bzerr, b)` (`bzlib.c:1530`). -/
theorem goes_read {b i : Ptr}
    (call : (E.call "BZ2_bzReadClose" [.ptr i, .ptr b]).run m = .ok (.void, t)) :
    Goes E 1 (.bb16 b i f) m (.bb17 f) t := by
  refine Goes.one ?_
  simp only [step, bb16]
  rw [run_bind, call]
  rfl

/-- One variable holds one pointer. -/
theorem std_unique (hc : Callees E Lb) {d : Stdio.Dir} {p q : Ptr} (hp : Lb.Std d p t)
    (hq : Lb.Std d q t) : p = q := by
  have h := (hc.std_load hp).1.symm.trans (hc.std_load hq).1
  injection h with h
  exact (Prod.mk.inj h).1

/-- **`if (fp != stdin && fp != stdout) fclose(fp)`** (`bzlib.c:1532-1534`): one call, unless the
file is one of them. -/
theorem goes_fclose (hc : Callees E Lb) {d : Stdio.Dir} {F : File} {i o : Ptr}
    (hold : Lb.Holds d f F t) (op : F.closed = false) (hi : Lb.Std .read i t)
    (ho : Lb.Std .write o t) :
    ∃ t', Goes E 2 (.bb17 f) t .bb25 t' ∧ FileClosed E f F n t (killStack n t') ∧
      Lb.Holds d f (if F.std then F else F.fclose) t' ∧ (t' = t ∨ Lb.Step .none t t') ∧
      Lb.Others f t t' := by
  have us := (hc.holds_usable hold op).1
  obtain ⟨li, ui⟩ := hc.std_load hi
  obtain ⟨lo, uo⟩ := hc.std_load ho
  have test : (f != i && f != o) = !F.std := by
    have key : F.std = true ↔ f = i ∨ f = o := by
      rw [hc.std_iff hold op]
      constructor
      · rintro ⟨_ | _, h⟩
        · exact .inl (std_unique hc h hi)
        · exact .inr (std_unique hc h ho)
      · rintro (rfl | rfl)
        · exact ⟨_, hi⟩
        · exact ⟨_, ho⟩
    rw [Bool.eq_iff_iff, Bool.and_eq_true, bne_iff_ne, bne_iff_ne, Bool.not_eq_true',
      ← Bool.not_eq_true, key, not_or]
  have first : Goes E 1 (.bb17 f) t (if F.std then .bb25 else .bb23 f) t := by
    refine Goes.one ?_
    have li : (loadPtr (E.glob "stdin") 8).run t = .ok (i, t) := li
    have lo : (loadPtr (E.glob "stdout") 8).run t = .ok (o, t) := lo
    have sel : (if (f != i) = true then Bits.ofBool (f != o) else Bits.ofBool false) =
        Bits.ofBool (!F.std) := by
      rw [← test]
      cases f != i <;> rfl
    simp only [step, bb17, run_bind, li, lo, run_ptrNe us ui, run_ptrNe us uo,
      Bits.run_select_bits, sel, Bits.run_branch]
    cases F.std <;> rfl
  unfold FileClosed
  cases hs : F.std with
  | true =>
    rw [hs] at first
    exact ⟨t, first.mono (by omega), rfl, hold, .inl rfl, fun _ _ _ _ h => h⟩
  | false =>
    rw [hs] at first
    obtain ⟨v, t', call, hold', s, oth⟩ := hc.fclose d f F t hold op hs
    have call : (callExt E "fclose" [.ptr f]).run t = .ok (.int 32 v, t') := call
    have last : Goes E 1 (.bb23 f) t .bb25 t' := by
      refine Goes.one ?_
      simp only [step, bb23, run_bind, call, Val.run_asInt, run_pure]
    exact ⟨t', first.trans last, ⟨v, t', call, rfl⟩, hold', .inr s, oth⟩

end Bzip2.Bridge.Fn.BZ2_bzclose

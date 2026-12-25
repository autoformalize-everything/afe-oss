import Bzip2Amd64.Instructions
import Bzip2.Oracle.Compress.MainSort
import fn.mmed3.Code

/-!
# The median of three unsigned bytes

`mmed3` (`blocksort.c:581-592`) takes and returns UChar. Only the low bytes
enter the Oracle equation, even on the short path through the conditional jump.
-/

namespace Bzip2Amd64.Fn.mmed3
open X86 X86.User X86.Insn Execution Instructions

open Lean Elab Term in
/-- Refer directly to the Oracle's private declaration. -/
elab "oracle_med3%" : term => do
  let name := mkPrivateNameCore `Bzip2.Oracle.Compress.MainSort
    `Bzip2.Oracle.Compress.MainSort.med3
  return mkConst name

private theorem median (x y z : Nat) :
    oracle_med3% x y z = max (min x y) (min (max x y) z) := rfl

private theorem larger (x y : Nat) : (if y < x then x else y) = max x y := by
  split <;> omega

private theorem smaller (x y : Nat) : (if x < y then x else y) = min x y := by
  split <;> omega

variable {c : Context} {m : Contents} {a b : IntRegs} {target : U64}
  {F : Contents → Prop} {Q : IntRegs → Contents → Prop} {n : Nat}

private theorem step (i : Nat) (hi : i < lines.length)
    (insn : lines[i].insn ≠ .move .nop)
    (call : Called c lines a m target) (frame : F m)
    (ip : b.rip = Bits.ofNat 64 (a.rip.toNat + lines[i].offset))
    (run : ∀ (s : WpEnv) (saved : Regs) (d : Bool), Plain saved.user →
      s.Restarts ⟨saved, m, d⟩ → s.space = c.k.space → s.footprint = c.f →
      s.Computes lines[i].insn
        { b with rip := Bits.ofNat 64 (a.rip.toNat + lines[i].offset + lines[i].bytes.length) }
        ⟨saved, m, d⟩ (Path c F Q n)) :
    Path c F Q (n + 1) b m := by
  have mem := List.getElem_mem hi
  have dec := ok.decodes _ mem
  rw [Line.Certified] at dec
  have low := call.loaded.low _ mem
  refine ⟨frame, .inr (call.loaded.cycle mem (dec.resolve_right fun h => insn h.1) ?_ ?_)⟩
  · rw [ip]
    exact Nat.mod_eq_of_lt (by omega)
  · rintro s ⟨r, _, d⟩ plain restarts space foot rfl
    exact run s r d plain restarts space foot

private theorem finish (call : Called c lines a m target) (frame : F m)
    (ip : b.rip = Bits.ofNat 64 (a.rip.toNat + 27))
    (sp : b.gpr.get .rsp = a.gpr.get .rsp)
    (q : Q { b.set .rsp (a.gpr.get .rsp + 8#64) with rip := target } m) :
    Path c F Q (n + 1) b m := by
  refine step 10 (by decide) (by decide) call frame ip ?_
  intro s saved d plain restarts space foot
  have aligned := call.aligned
  refine ret (target := target) plain restarts ?_ ?_ ?_ call.target ?_
  · change (b.gpr.get .rsp).toNat % 8 = 0
    rw [sp]
    omega
  · exact sp ▸ call.low
  · rw [space, foot]
    exact sp ▸ call.slot
  · have done : Q { b.set .rsp (b.gpr.get .rsp + 8#64) with rip := target } m := sp ▸ q
    cases n
    · exact ⟨frame, done⟩
    · exact ⟨frame, .inl done⟩

private theorem small (call : Called c lines a m target) :
    (Bits.ofNat 64 (a.rip.toNat + 15) + 12#64).toNat < 2 ^ 47 := by
  have h : a.rip.toNat + 27 + 1 ≤ 2 ^ 47 :=
    call.loaded.low _ (List.getElem_mem (l := lines) (n := 10) (by decide))
  simp only [Bits.ofNat, Bits.toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

private theorem execute (call : Called c lines a m target) (frame : F m)
    (returns : ∀ b : IntRegs, b.rip = target →
      b.gpr.get .rsp = a.gpr.get .rsp + 8#64 →
      (∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.gpr.get g = a.gpr.get g) →
      b.flags.df = a.flags.df →
      (byte (b.gpr.get .rax)).toNat = oracle_med3% (byte (a.gpr.get .rdi)).toNat
        (byte (a.gpr.get .rsi)).toNat (byte (a.gpr.get .rdx)).toNat → Q b m) :
    Path c F Q 11 a m := by
  refine step 0 (by decide) (by decide) call frame
    (by change a.rip = BitVec.ofNat 64 a.rip.toNat; simp) ?_
  intro s r d _ _ _ _
  refine cmp8 ?_
  refine step 1 (by decide) (by decide) call frame rfl ?_
  intro s r d _ _ _ _
  refine mov32 ?_
  refine step 2 (by decide) (by decide) call frame rfl ?_
  intro s r d _ _ _ _
  refine cmov32 ?_
  refine step 3 (by decide) (by decide) call frame rfl ?_
  intro s r d _ _ _ _
  refine cmov32 ?_
  refine step 4 (by decide) (by decide) call frame rfl ?_
  intro s r d _ _ _ _
  refine cmp8 ?_
  refine step 5 (by decide) (by decide) call frame rfl ?_
  intro s r d _ _ _ _
  refine .jcc (small call) (fun taken => ?_) (fun skipped => ?_)
  · refine finish call frame ?_ rfl (returns _ rfl rfl ?_ rfl ?_)
    · exact (BitVec.ofNat_add _ _).symm
    · intro g mem
      simp only [List.mem_cons, List.not_mem_nil] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | rfl | contradiction
    · simp [IntRegs.set, Table.get_set', above, belowOrEqual, byte_word,
        apply_ite byte, apply_ite (Bits.toNat (n := 8)),
        median, larger] at taken ⊢
      omega
  · refine step 6 (by decide) (by decide) call frame rfl ?_
    intro s r d _ _ _ _
    refine movzx ?_
    refine step 7 (by decide) (by decide) call frame rfl ?_
    intro s r d _ _ _ _
    refine movzx ?_
    refine step 8 (by decide) (by decide) call frame rfl ?_
    intro s r d _ _ _ _
    refine cmp8 ?_
    refine step 9 (by decide) (by decide) call frame rfl ?_
    intro s r d _ _ _ _
    refine cmov32 ?_
    refine finish call frame rfl rfl (returns _ rfl rfl ?_ rfl ?_)
    · intro g mem
      simp only [List.mem_cons, List.not_mem_nil] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | rfl | contradiction
    · simp [IntRegs.set, Table.get_set', above, below, belowOrEqual, byte_word,
        byte_extend, apply_ite byte, apply_ite (Bits.toNat (n := 8)), median, larger,
        smaller] at skipped ⊢
      omega

/-- The Oracle equality holds for all entry registers. No memory or red zone is used
for output or scratch space. -/
theorem correct : CallOk lines 0 (fun _ => True)
    ⟨fun _ _ => False, fun e result _ =>
      (byte result).toNat = oracle_med3% (byte (e.regs.gpr.get .rdi)).toNat
        (byte (e.regs.gpr.get .rsi)).toNat (byte (e.regs.gpr.get .rdx)).toNat⟩ := by
  intro c a m target call _ _
  exact ⟨11, execute call (fun _ _ _ _ _ _ => rfl)
    (fun _ ip sp saved df value => ⟨ip, sp, saved, df, value⟩)⟩

end Bzip2Amd64.Fn.mmed3

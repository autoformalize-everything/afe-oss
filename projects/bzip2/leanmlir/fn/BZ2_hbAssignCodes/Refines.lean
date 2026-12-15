import BZ2_hbAssignCodes.Loops

/-!
# `BZ2_hbAssignCodes` refines the Oracle's `assignCodes` (L2)

`hbAssignCodes_refines` is about `sem X`, the imported program `fn` (`Program.lean`) run by the
track's CFG semantics, on any memory where `code` and `length` point at live, disjoint regions:
the run has no UB and returns (`sem` is UB on a run that never returns), changes nothing outside
the `alphaSize` words at `code`, and leaves there the Oracle's
`Bzip2.Oracle.Compress.Huffman.assignCodes` of the `alphaSize` bytes at `length`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes

open LeanMLIR Bzip2LeanMLIR.CFG

/-- The `n` bytes from byte `o` of a block whose bits are `B`, as numbers: what `UChar length[]`
holds at `length[0..n)` when `length` points at byte `o`. -/
def bytes {nb : Nat} (B : BitVec (8 * nb)) (o n : Nat) : Array Nat :=
  Array.ofFn fun i : Fin n => (B.extractLsb' (8 * (o + i)) 8).toNat

/-- The `n` little-endian 32-bit words from byte `o` of a block whose bits are `B`, as unsigned
numbers: what `Int32 code[]` holds at `code[0..n)` when `code` points at byte `o`. -/
def words {nb : Nat} (B : BitVec (8 * nb)) (o n : Nat) : Array Nat :=
  Array.ofFn fun i : Fin n => (B.extractLsb' (8 * (o + 4 * i)) 32).toNat

/-- The arguments `(code, length, minLen, maxLen, alphaSize)`: two pointers and three `Int32`s. -/
def args (code len : Pointer) (mn mx a : Nat) : HVector TyDenote.toType fn.argTys :=
  (show SLLVM.Ptr from .value code) ::ₕ (show SLLVM.Ptr from .value len) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 mn)) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 mx)) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 a)) ::ₕ .nil

theorem outerFold_size (L : Array Nat) (a : Nat) :
    ∀ t n (b : Array Nat × Nat), (outerFold L a n t b).1.size = b.1.size := by
  intro t
  induction t with
  | zero => intro n b; rfl
  | succ t ih =>
    intro n b
    rw [outerFold_succ, ih]
    exact innerFold_size L n a 0 b

theorem assignCodes_size (L : Array Nat) (mn mx : Nat) :
    (Bzip2.Oracle.Compress.Huffman.assignCodes L mn mx).size = L.size := by
  rw [assignCodes_eq_loop]
  have : assignLoop L mn mx =
      outerFold L L.size mn (mx + 1 - mn) (Array.replicate L.size 0, 0) := by
    unfold assignLoop outerFold innerFold
    rfl
  rw [this, outerFold_size]
  simp

/-- **`BZ2_hbAssignCodes` computes the Oracle's `assignCodes`.**

Run on memory `s` with `code` pointing at byte `code.offset` of a live block (its bits `C`) and
`length` at byte `len.offset` of a live block (its bits `Lb`), possibly the same block (the
`alphaSize` words and the `alphaSize` bytes must not overlap), `minLen` a non-negative `Int32`,
`maxLen ≤ 20`,
`alphaSize ≤ 258`, and each of the `alphaSize` lengths in `[minLen, maxLen]`, the imported
function returns, without UB, a memory `s'` in which:
* the allocator and every block other than `code`'s are unchanged;
* `code[0..alphaSize)` is `assignCodes length[0..alphaSize) minLen maxLen`;
* every other bit of `code`'s block is unchanged. -/
theorem hbAssignCodes_refines (X : Env) (s : GlobalState) (code len : Pointer) (mn mx a : Nat)
    {ncb nlb : Nat} {C : BitVec (8 * ncb)} {Lb : BitVec (8 * nlb)}
    (hc : s.mem.mem[code.id]? = some (.live ⟨ncb, C⟩))
    (hl : s.mem.mem[len.id]? = some (.live ⟨nlb, Lb⟩))
    (hcb : code.offset.toNat + 4 * a ≤ ncb) (hc64 : code.offset.toNat + 4 * a ≤ 2 ^ 64)
    (hlb : len.offset.toNat + a ≤ nlb) (hl64 : len.offset.toNat + a ≤ 2 ^ 64)
    (hdisj : len.id ≠ code.id ∨ len.offset.toNat + a ≤ code.offset.toNat ∨
      code.offset.toNat + 4 * a ≤ len.offset.toNat)
    (ha : a ≤ 258) (hmn : mn < 2 ^ 31) (hmx : mx ≤ 20)
    (hrange : ∀ i < a, mn ≤ (bytes Lb len.offset.toNat a)[i]! ∧
      (bytes Lb len.offset.toNat a)[i]! ≤ mx) :
    ∃ s', (sem X (args code len mn mx a) : StateT GlobalState PoisonOr _) s =
        .value (.nil, s') ∧
      s'.alloc = s.alloc ∧ (∀ id, id ≠ code.id → s'.mem.mem[id]? = s.mem.mem[id]?) ∧
      ∃ B : BitVec (8 * ncb), s'.mem.mem[code.id]? = some (.live ⟨ncb, B⟩) ∧
        words B code.offset.toNat a =
          Bzip2.Oracle.Compress.Huffman.assignCodes (bytes Lb len.offset.toNat a) mn mx ∧
        ∀ k, (k < 8 * code.offset.toNat ∨ 8 * (code.offset.toNat + 4 * a) ≤ k) →
          B.getLsbD k = C.getLsbD k := by
  set L := bytes Lb len.offset.toNat a with hL
  have hLs : L.size = a := by simp [L, bytes]
  have K : Call s code len ncb nlb C Lb a L :=
    ⟨hc, hl, hcb, hc64, hlb, hl64, hdisj, fun i hi => by simp [L, bytes, hi], ha⟩
  set c0 := words C code.offset.toNat a with hc0
  have hc0s : c0.size = a := by simp [c0, words]
  have hI0 : Inv s s code ncb C a c0 :=
    ⟨rfl, fun _ _ => rfl, C, hc, fun i hi => by simp [c0, words, hi], fun _ _ => rfl⟩
  -- `bb`: `n = minLen`, `vec = 0`
  have hR0 := Reach.step X (step0 X (fn.init X (args code len mn mx a)) s)
  have hF1 : Frame (Function.update (Function.update (fn.init X (args code len mn mx a)) 5
      (fn.init X (args code len mn mx a) 2)) 6 (PoisonOr.value 0#32 : LLVM.IntW 32))
      code len mx a :=
    (Frame.update (Frame.update ⟨rfl, rfl, rfl, rfl⟩ (by omega) _) (by omega) _)
  have h51 : (Function.update (Function.update (fn.init X (args code len mn mx a)) 5
      (fn.init X (args code len mn mx a) 2)) 6 (PoisonOr.value 0#32 : LLVM.IntW 32)) 5 =
      (PoisonOr.value (BitVec.ofNat 32 mn) : LLVM.IntW 32) := by
    rw [Function.update_of_ne (by omega), Function.update_self]
    rfl
  have h61 : (Function.update (Function.update (fn.init X (args code len mn mx a)) 5
      (fn.init X (args code len mn mx a) 2)) 6 (PoisonOr.value 0#32 : LLVM.IntW 32)) 6 =
      (PoisonOr.value (BitVec.ofNat 32 0) : LLVM.IntW 32) := by
    rw [Function.update_self]
  -- the outer loop, `minLen ..= maxLen` (none when `minLen > maxLen`)
  obtain ⟨st2, s2, hR2, hI2, hF2, h52⟩ : ∃ st2 s2, Reach X 1
      (Function.update (Function.update (fn.init X (args code len mn mx a)) 5
        (fn.init X (args code len mn mx a) 2)) 6 (PoisonOr.value 0#32 : LLVM.IntW 32)) s
      1 st2 s2 ∧ Inv s s2 code ncb C a (outerFold L a mn (mx + 1 - mn) (c0, 0)).1 ∧
      Frame st2 code len mx a ∧
      st2 5 = (PoisonOr.value (BitVec.ofNat 32 (max mn (mx + 1))) : LLVM.IntW 32) := by
    by_cases hle : mn ≤ mx
    · obtain ⟨st2, s2, hR2, hI2, hF2, h52⟩ := outer_loop X K hmx (mx + 1 - mn) mn c0 0 s _
        (by omega) (by omega) (by
          have : 2 ^ (mx + 1 - mn) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith) hI0 hF1 h51 h61
      exact ⟨st2, s2, hR2, hI2, hF2, by rw [max_eq_right (by omega)]; exact h52⟩
    · refine ⟨_, s, Reach.refl X 1 _ s, ?_, hF1, by rw [max_eq_left (by omega)]; exact h51⟩
      rw [show mx + 1 - mn = 0 by omega, outerFold_zero]
      exact hI0
  -- `bb7` with `n > maxLen`, then `bb28`: return
  have hR3 := Reach.step X (step1_gt X st2 s2 mx (max mn (mx + 1)) (by omega) (by omega) hF2.mx
    h52 (by omega))
  have hR4 := Reach.step X (step7 X (Function.update (Function.update st2 7 (st2 7)) 8 (st2 8)) s2)
  obtain ⟨k, hk⟩ := hR0.trans X (hR2.trans X (hR3.trans X hR4))
  obtain ⟨B, hB, hw, hh⟩ := hI2.block
  refine ⟨s2, ?_, hI2.alloc, hI2.other, B, hB, ?_, hh⟩
  · apply Fn.run_of_runFuel X fn _ s s2 (k + 1) .nil
    rw [hk 1]
    exact runFuel_ret X 0 _ s2
  · have hc0a : a ≤ c0.size := by omega
    have hfold := outerFold_eq_assignCodes L c0 a mn mx hc0a (by omega) hrange
    rw [show L.extract 0 a = L by rw [← hLs]; exact Array.extract_size] at hfold
    apply Array.ext
    · simp [words, assignCodes_size, hLs]
    · intro i hi1 hi2
      have hia : i < a := by simpa [words] using hi1
      simp only [words, Array.getElem_ofFn]
      rw [hw i hia, hfold i hia, getElem!_pos _ i hi2]

end Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes

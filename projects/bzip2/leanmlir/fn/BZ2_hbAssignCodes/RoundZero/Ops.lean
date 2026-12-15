import BZ2_hbAssignCodes.RoundZero.Denote
import Bzip2LeanMLIR.Bits

/-!
# Running SLLVM operations on a concrete memory
-/

namespace Bzip2LeanMLIR.HbAssignCodes

open LeanMLIR

theorem ofInt_natCast32 (j : Nat) : BitVec.ofInt 32 (j : Int) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq; simp

theorem toNat_sext64 (j : Nat) (h : j < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofInt 32 (j : Int))).toNat = j := by
  rw [ofInt_natCast32, BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem toNat_sext64' (j : Nat) (h : j < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 j)).toNat = j := by
  rw [← ofInt_natCast32]; exact toNat_sext64 j h

theorem run_liftM {α : Type} (x : MemorySSAM α) (s : GlobalState) :
    (liftM x : EffectM α).run s =
      match x.run s.mem with
      | .poison => .poison
      | .value ⟨y, m⟩ => .value ⟨y, { s with mem := m }⟩ := by
  rcases s with ⟨alloc, mem⟩
  rfl

theorem run_load_idx {s : GlobalState} {lb : BlockId} {nlb : Nat} {Lb : BitVec (8 * nlb)}
    (h : s.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩)) (j : Nat) (hj : j < nlb) (h31 : j < 2 ^ 31) :
    (liftM (SLLVM.load (SLLVM.ptradd (.value ⟨lb, 0⟩) (idx64 j)) 8) : EffectM (LLVM.IntW 8)).run s
      = .value (.value (Lb.extractLsb' (8 * j) 8), s) := by
  rw [run_liftM]
  simp only [SLLVM.load, SLLVM.ptradd, idx64, SLLVM.getLiveBlockOrUB]
  have hb : ∀ {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β) (m : MemoryState),
      StateT.run (x >>= f) m = (StateT.run x m >>= fun p => StateT.run (f p.1) p.2) := fun _ _ _ => rfl
  have hp : ∀ {α : Type} (a : α) (m : MemoryState), StateT.run (pure a : MemorySSAM α) m = .value (a, m) :=
    fun _ _ => rfl
  have hg : ∀ (m : MemoryState), StateT.run (getThe MemoryState : MemorySSAM _) m = .value (m, m) :=
    fun _ => rfl
  have hm : s.mem[lb]? = some (.live ⟨nlb, Lb⟩) := h
  have hu : ∀ (q : Prop) [Decidable q] (m : MemoryState), ¬ q →
      StateT.run (throwUBIf q : MemorySSAM Unit) m = .value ((), m) := by
    intro q _ m hq; simp [throwUBIf, hq]
  have hoff : ({ id := lb, offset := 0 + BitVec.signExtend 64 (BitVec.ofInt 32 (j : Int)) } :
      Pointer).offsetInBits = 8 * j := by
    simp [Pointer.offsetInBits, toNat_sext64' j h31]
  simp only [hb, hp, hg, PoisonOr.pure_def, PoisonOr.value_bind, PoisonOr.getOrUB, hm, hoff]
  rw [hu _ _ (by simp [LiveBlock.lengthInBits]; omega)]
  all_goals rfl

theorem run_store_idx {s : GlobalState} {cb : BlockId} {ncb : Nat} {B : BitVec (8 * ncb)}
    (h : s.mem.mem[cb]? = some (.live ⟨ncb, B⟩)) (j v : Nat) (hj : 4 * j + 4 ≤ ncb)
    (h31 : j < 2 ^ 31) :
    (liftM (SLLVM.store (SLLVM.ptradd (.value ⟨cb, 0⟩)
        (do let x' ← idx64 j; PoisonOr.value (x' * BitVec.ofInt 64 4)))
        (PoisonOr.value (BitVec.ofNat 32 v))) : EffectM Unit).run s =
      .value ((), { s with mem := { mem := (s.mem.mem.insert cb
        (.live ⟨ncb, storeBits B (32 * j) (BitVec.ofNat 32 v)⟩)) } }) := by
  rw [run_liftM]
  simp only [SLLVM.store, SLLVM.ptradd, idx64, SLLVM.getLiveBlockOrUB]
  have hb : ∀ {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β) (m : MemoryState),
      StateT.run (x >>= f) m = (StateT.run x m >>= fun p => StateT.run (f p.1) p.2) :=
    fun _ _ _ => rfl
  have hp : ∀ {α : Type} (a : α) (m : MemoryState), StateT.run (pure a : MemorySSAM α) m = .value (a, m) :=
    fun _ _ => rfl
  have hg : ∀ (m : MemoryState), StateT.run (getThe MemoryState : MemorySSAM _) m = .value (m, m) :=
    fun _ => rfl
  have hmod : ∀ (f : MemoryState → MemoryState) (m : MemoryState),
      StateT.run (modifyThe MemoryState f : MemorySSAM Unit) m = .value ((), f m) := fun _ _ => rfl
  have hm : s.mem[cb]? = some (.live ⟨ncb, B⟩) := h
  have hu : ∀ (q : Prop) [Decidable q] (m : MemoryState), ¬ q →
      StateT.run (throwUBIf q : MemorySSAM Unit) m = .value ((), m) := by
    intro q _ m hq; simp [throwUBIf, hq]
  have hoff : ({ id := cb, offset := 0 + BitVec.signExtend 64 (BitVec.ofInt 32 (j : Int)) *
      BitVec.ofInt 64 4 } : Pointer).offsetInBits = 32 * j := by
    simp only [Pointer.offsetInBits, BitVec.toNat_add, BitVec.toNat_mul, toNat_sext64 j h31]
    have : (BitVec.ofInt 64 4).toNat = 4 := by decide
    simp; omega
  simp only [hb, hp, hg, PoisonOr.pure_def, PoisonOr.value_bind, PoisonOr.getOrUB, hm, hoff, hmod]
  rw [hu _ _ (by simp [LiveBlock.lengthInBits]; omega)]
  rfl

end Bzip2LeanMLIR.HbAssignCodes

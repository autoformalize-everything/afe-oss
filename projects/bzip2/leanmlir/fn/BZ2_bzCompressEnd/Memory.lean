import BZ2_bzCompressEnd.Program
import Bzip2LeanMLIR.Bits

/-!
# Memory for `BZ2_bzCompressEnd` (`bzlib.c:468-484`)

Fields are 64-bit pointer encodings at byte offsets from a possibly embedded stream
(`bzlib.c:1084`) or from its state. A free through the callback (`bzlib_private.h:103`)
retires a single live heap block and can update allocator bookkeeping. The last store
changes just the state field.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

open LeanMLIR Bzip2LeanMLIR.CFG

/-- A defined pointer in SLLVM. -/
abbrev ptr (p : Pointer) : SLLVM.Ptr := PoisonOr.value p

/-- The address encoded by the all-zero word. -/
abbrev nullPtr : Pointer := ⟨⟨0⟩, 0⟩

/-- A pointer field at byte offset `d` from `p`, in bounds without address wrap. -/
def Field (s : GlobalState) (p : Pointer) (d : Nat) (q : Pointer) : Prop :=
  ∃ b : LiveBlock, s.mem.mem[p.id]? = some (.live b) ∧
    p.offset.toNat + d + 8 ≤ b.length ∧ p.offset.toNat + d + 8 ≤ 2 ^ 64 ∧
    SLLVM.intToPtr (.value (b.bytes.extractLsb' (8 * (p.offset.toNat + d)) 64)) = ptr q

/-- The whole memory after clearing `strm->state` at `bzlib.c:481`. -/
def Cleared (s : GlobalState) (p : Pointer) (t : GlobalState) : Prop :=
  ∃ b : LiveBlock, s.mem.mem[p.id]? = some (.live b) ∧
    t = { s with mem := ⟨s.mem.mem.insert p.id (.live
      { b with bytes := storeBits b.bytes (8 * (p.offset.toNat + 48)) (0#64) })⟩ }

/-- A live heap allocation at its base, among the caller's allocator's block ids. -/
structure Allocation (s : GlobalState) (pool : List BlockId) (p : Pointer) : Prop where
  member : p.id ∈ pool
  nonzero : p.id ≠ ⟨0⟩
  base : p.offset = 0
  live : ∃ b, s.mem.mem[p.id]? = some (.live b)

/-- The effect of freeing one allocation, with no change to the fresh id counter. -/
def release (s : GlobalState) (p : Pointer) : GlobalState :=
  { s with mem := ⟨s.mem.mem.insert p.id .dead⟩ }

/-- Bit locations owned by the allocator and writable by its free callback. -/
abbrev FreeWrites := BlockId → Nat → Prop

/-- The eight bytes of a pointer field lie outside the callback's write footprint. -/
def ReadOnly (writes : FreeWrites) (p : Pointer) (d : Nat) : Prop :=
  ∀ i, 8 * (p.offset.toNat + d) ≤ i → i < 8 * (p.offset.toNat + d) + 64 → ¬ writes p.id i

/-- One retirement. Other allocations keep their size and all bits outside the allocator's
write footprint, which can include bookkeeping in the same block as the stream. -/
structure FreeEffect (writes : FreeWrites) (s : GlobalState) (p : Pointer)
    (t : GlobalState) : Prop where
  retired : t.mem.mem[p.id]? = some .dead
  fresh : t.alloc = s.alloc
  frame : ∀ id, id ≠ p.id →
    match s.mem.mem[id]? with
    | some (.live b) => ∃ b', t.mem.mem[id]? = some (.live b') ∧ b'.length = b.length ∧
        ∀ i, i < 8 * b.length → ¬ writes id i → b'.bytes.getLsbD i = b.bytes.getLsbD i
    | _ => t.mem.mem[id]? = s.mem.mem[id]?

/-- The external `bzfree` terminates on a live allocation of a valid allocator, reestablishes
the allocator invariant and has the specified retirement and frame effects. -/
structure FreeSpec (X : Env) (pool : List BlockId) (fp ctx : Pointer)
    (Valid : GlobalState → Prop) (writes : FreeWrites) : Prop where
  nonnull : fp ≠ nullPtr
  call : ∀ (s : GlobalState) (p : Pointer), Valid s → Allocation s pool p →
    ∃ t, (X.callPtr (ptr fp) [.ptr, .ptr] [] (.cons (ptr ctx) (.cons (ptr p) .nil)) :
      StateT GlobalState PoisonOr _) s = .value (.nil, t) ∧ Valid t ∧ FreeEffect writes s p t

variable {s t : GlobalState} {p q r : Pointer} {d : Nat} {pool : List BlockId}
  {writes : FreeWrites}

theorem release_other (s : GlobalState) (p : Pointer) (id : BlockId) (h : id ≠ p.id) :
    (release s p).mem.mem[id]? = s.mem.mem[id]? := by
  simp only [release, Std.HashMap.getElem?_insert, beq_iff_eq, Ne.symm h, ite_false]

theorem FreeEffect.field (h : FreeEffect writes s r t) (hne : p.id ≠ r.id)
    (hr : ReadOnly writes p d) (hf : Field s p d q) : Field t p d q := by
  obtain ⟨b, hb, hin, h64, hv⟩ := hf
  have frame := h.frame p.id hne
  rw [hb] at frame
  obtain ⟨b', hb', hlen, hbits⟩ := frame
  refine ⟨b', hb', by omega, h64, ?_⟩
  have word : b'.bytes.extractLsb' (8 * (p.offset.toNat + d)) 64 =
      b.bytes.extractLsb' (8 * (p.offset.toNat + d)) 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi]
    exact hbits _ (by omega) (hr _ (by omega) (by omega))
  rwa [word]

theorem FreeEffect.allocation (h : FreeEffect writes s r t) (hne : p.id ≠ r.id)
    (ha : Allocation s pool p) : Allocation t pool p := by
  obtain ⟨b, hb⟩ := ha.live
  have frame := h.frame p.id hne
  rw [hb] at frame
  obtain ⟨b', hb', _, _⟩ := frame
  exact { ha with live := ⟨b', hb'⟩ }

theorem release_effect (s : GlobalState) (p : Pointer) :
    FreeEffect writes s p (release s p) := by
  refine ⟨by simp [release], rfl, ?_⟩
  intro id hne
  rw [release_other _ _ _ hne]
  cases hb : s.mem.mem[id]? with
  | none => rfl
  | some b =>
    cases b with
    | dead => rfl
    | live b => exact ⟨b, rfl, rfl, fun _ _ _ => rfl⟩

/-- The default callback just passes the non-null argument to libc `free`
(`bzlib.c:109-112`), so it needs no writable bookkeeping bits. -/
theorem default_free_spec {X : Env} {fp ctx : Pointer} (hfp : fp ≠ nullPtr)
    (hcall : ∀ s q, Allocation s pool q →
      (X.callPtr (ptr fp) [.ptr, .ptr] [] (.cons (ptr ctx) (.cons (ptr q) .nil)) :
        StateT GlobalState PoisonOr _) s = .value (.nil, release s q)) :
    FreeSpec X pool fp ctx (fun _ => True) (fun _ _ => False) :=
  ⟨hfp, fun s q _ ha => ⟨release s q, hcall s q ha, trivial, release_effect s q⟩⟩

theorem Allocation.ne_null (h : Allocation s pool p) : p ≠ nullPtr :=
  fun e => h.nonzero (congrArg Pointer.id e)

/-! ## SLLVM loads and stores -/

private theorem run_lift {α : Type} (x : MemorySSAM α) (s : GlobalState) :
    (liftM x : EffectM α) s =
      match x s.mem with
      | .poison => .poison
      | .value (y, m) => .value (y, { s with mem := m }) := by
  cases s
  rfl

private theorem run_bind {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β)
    (m : MemoryState) : (x >>= f) m = (x m >>= fun a => f a.1 a.2) := rfl

private theorem run_pure {α : Type} (a : α) (m : MemoryState) :
    (pure a : MemorySSAM α) m = .value (a, m) := rfl

private theorem run_get (m : MemoryState) :
    (getThe MemoryState : MemorySSAM _) m = .value (m, m) := rfl

private theorem run_check (a : Prop) [Decidable a] (m : MemoryState) (h : ¬ a) :
    (throwUBIf a : MemorySSAM Unit) m = .value ((), m) := by
  simp only [throwUBIf, h, ite_false]
  rfl

private theorem run_modify (f : MemoryState → MemoryState) (m : MemoryState) :
    (modifyThe MemoryState f : MemorySSAM Unit) m = .value ((), f m) := rfl

private theorem address (p : Pointer) (d : Nat) :
    SLLVM.ptradd (ptr p) (.value (BitVec.ofInt 64 d)) =
      ptr ⟨p.id, p.offset + BitVec.ofNat 64 d⟩ := by
  rw [BitVec.ofInt_natCast]
  rfl

private theorem offset_eq (h : p.offset.toNat + d + 8 ≤ 2 ^ 64) :
    (p.offset + BitVec.ofNat 64 d).toNat = p.offset.toNat + d := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem load_word {b : LiveBlock} (hb : s.mem.mem[p.id]? = some (.live b))
    (hin : p.offset.toNat + d + 8 ≤ b.length) (h64 : p.offset.toNat + d + 8 ≤ 2 ^ 64) :
    (liftM (SLLVM.load (SLLVM.ptradd (ptr p) (.value (BitVec.ofInt 64 d))) 64) :
      EffectM _) s = .value (.value (b.bytes.extractLsb' (8 * (p.offset.toNat + d)) 64), s) := by
  have hm : s.mem[p.id]? = some (.live b) := hb
  rw [address, run_lift]
  simp only [SLLVM.load, SLLVM.getLiveBlockOrUB, run_bind, run_pure, run_get,
    PoisonOr.value_bind, PoisonOr.getOrUB, hm, Pointer.offsetInBits, offset_eq h64]
  rw [run_check _ _ (by
    unfold LiveBlock.lengthInBits
    have := offset_eq h64
    omega)]
  rfl

theorem Field.load (h : Field s p d q) :
    ∃ w : BitVec 64,
      (liftM (SLLVM.load (SLLVM.ptradd (ptr p) (.value (BitVec.ofInt 64 d))) 64) :
        EffectM _) s = .value (.value w, s) ∧ SLLVM.intToPtr (.value w) = ptr q := by
  obtain ⟨b, hb, hin, h64, hv⟩ := h
  exact ⟨_, load_word hb hin h64, hv⟩

theorem Field.load_base (h : Field s p 0 q) :
    ∃ w : BitVec 64, (liftM (SLLVM.load (ptr p) 64) : EffectM _) s = .value (.value w, s) ∧
      SLLVM.intToPtr (.value w) = ptr q := by
  have hl := h.load
  rw [address, BitVec.add_zero] at hl
  exact hl

theorem store_word {b : LiveBlock} (hb : s.mem.mem[p.id]? = some (.live b))
    (hin : p.offset.toNat + d + 8 ≤ b.length) (h64 : p.offset.toNat + d + 8 ≤ 2 ^ 64)
    (w : BitVec 64) :
    (liftM (SLLVM.store (SLLVM.ptradd (ptr p) (.value (BitVec.ofInt 64 d))) (.value w)) :
      EffectM Unit) s = .value ((), { s with mem := ⟨s.mem.mem.insert p.id (.live
        { b with bytes := storeBits b.bytes (8 * (p.offset.toNat + d)) w })⟩ }) := by
  have hm : s.mem[p.id]? = some (.live b) := hb
  rw [address, run_lift]
  simp only [SLLVM.store, SLLVM.getLiveBlockOrUB, run_bind, run_pure, run_get,
    PoisonOr.value_bind, PoisonOr.getOrUB, hm, Pointer.offsetInBits, offset_eq h64]
  rw [run_check _ _ (by
    unfold LiveBlock.lengthInBits
    have := offset_eq h64
    omega)]
  simp only [PoisonOr.value_bind, run_modify]
  rfl

theorem Field.clear (h : Field s p 48 q) :
    ∃ t, (liftM (SLLVM.store (SLLVM.ptradd (ptr p) (.value (BitVec.ofInt 64 48)))
      (.value (0#64))) : EffectM Unit) s = .value ((), t) ∧ Cleared s p t ∧
        Field t p 48 nullPtr := by
  obtain ⟨b, hb, hin, h64, _⟩ := h
  let b' := { b with bytes := storeBits b.bytes (8 * (p.offset.toNat + 48)) (0#64) }
  refine ⟨{ s with mem := ⟨s.mem.mem.insert p.id (.live b')⟩ },
    store_word hb hin h64 _, ⟨b, hb, rfl⟩,
    b', by simp, hin, h64, ?_⟩
  dsimp only [b']
  rw [extract_storeBits_same _ _ _ (by omega)]
  rfl

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

import unRLE_obuf_to_output_FAST.Mem

/-!
# `unRLE_obuf_to_output_FAST`: the memory as functions

`Mem.lean`'s `Bits` says what some bits are; a store gives a new memory only up to `Stored`. The
randomised loop of this function (`bzlib.c:540-587`) stores a dozen fields of the `DState` and of
the `bz_stream` in every pass, so here a store is a function of the memory:

* `rdB s b off w`: bits `[off, off + w)` of block `b` (zero when the block is not live);
* `InB s b off w`: block `b` is live and has those bits;
* `wrB s b off v`: the memory after storing `v` there (unchanged when the block is not live).

A load or store inside a live block is `rdB` or `wrB` (`load_rd`, `store_wr`); `wrB` keeps every
block live with its length (`InB_wr`), the bits it writes are read back (`rd_wr_same`) and every
range disjoint from them is unchanged (`rd_wr_disj`); its `Frame` is the range written
(`Frame.wr`).
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

/-- Bits `[off, off + w)` of block `b` of `s`, or zero when `b` is not live. -/
def rdB (s : GlobalState) (b : BlockId) (off w : Nat) : BitVec w :=
  match s.mem.mem[b]? with
  | some (.live B) => B.bytes.extractLsb' off w
  | _ => 0#w

/-- Block `b` is live in `s` and has bits `[off, off + w)`. -/
def InB (s : GlobalState) (b : BlockId) (off w : Nat) : Prop :=
  ∃ n, ∃ B : BitVec (8 * n), s.mem.mem[b]? = some (.live ⟨n, B⟩) ∧ off + w ≤ 8 * n

/-- `s` after storing `v` at bit `off` of block `b`; `s` when `b` is not live. -/
def wrB (s : GlobalState) (b : BlockId) (off : Nat) {w : Nat} (v : BitVec w) : GlobalState :=
  match s.mem.mem[b]? with
  | some (.live B) =>
    { s with mem := { mem := s.mem.mem.insert b (.live ⟨B.length, storeBits B.bytes off v⟩) } }
  | _ => s

theorem rdB_of {s : GlobalState} {b : BlockId} {n : Nat} {B : BitVec (8 * n)}
    (h : s.mem.mem[b]? = some (.live ⟨n, B⟩)) (off w : Nat) :
    rdB s b off w = B.extractLsb' off w := by
  simp only [rdB, h]

theorem wrB_of {s : GlobalState} {b : BlockId} {n : Nat} {B : BitVec (8 * n)}
    (h : s.mem.mem[b]? = some (.live ⟨n, B⟩)) (off : Nat) {w : Nat} (v : BitVec w) :
    wrB s b off v = storeState s b n B off v := by
  simp only [wrB, h, storeState]

theorem Bits_iff (s : GlobalState) (b : BlockId) (off w : Nat) (v : BitVec w) :
    Bits s b off w v ↔ InB s b off w ∧ rdB s b off w = v := by
  constructor
  · rintro ⟨n, B, hb, hin, hv⟩
    exact ⟨⟨n, B, hb, hin⟩, by rw [rdB_of hb]; exact hv⟩
  · rintro ⟨⟨n, B, hb, hin⟩, hv⟩
    exact ⟨n, B, hb, hin, by rw [rdB_of hb] at hv; exact hv⟩

theorem Bits.of_InB {s : GlobalState} {b : BlockId} {off w : Nat} (h : InB s b off w) :
    Bits s b off w (rdB s b off w) :=
  (Bits_iff _ _ _ _ _).2 ⟨h, rfl⟩

theorem InB.mono {s : GlobalState} {b : BlockId} {off w off' w' : Nat} (h : InB s b off w)
    (h1 : off ≤ off') (h2 : off' + w' ≤ off + w) : InB s b off' w' := by
  obtain ⟨n, B, hb, hin⟩ := h
  exact ⟨n, B, hb, by omega⟩

/-! ### Loads and stores -/

/-- A load inside a live block reads `rdB`. -/
theorem load_rd {s : GlobalState} {b : BlockId} {o : BitVec 64} {w : Nat}
    (h : InB s b (8 * o.toNat) w) :
    (liftM (SLLVM.load (.value ⟨b, o⟩) w) : EffectM (LLVM.IntW w)) s =
      .value (.value (rdB s b (8 * o.toNat) w), s) := by
  obtain ⟨n, B, hb, hin⟩ := h
  rw [load_value s b o w _ ⟨n, B, hb, hin, rfl⟩, rdB_of hb]

/-- A store inside a live block gives `wrB`. -/
theorem store_wr {s : GlobalState} {b : BlockId} {o : BitVec 64} {w : Nat} (v : BitVec w)
    (h : InB s b (8 * o.toNat) w) :
    (liftM (SLLVM.store (.value ⟨b, o⟩) (.value v)) : EffectM Unit) s =
      .value ((), wrB s b (8 * o.toNat) v) := by
  obtain ⟨n, B, hb, hin⟩ := h
  rw [store_run s b o w v n B hb hin, wrB_of hb]

/-! ### Reading after a store -/

theorem wrB_get (s : GlobalState) (b b' : BlockId) (off : Nat) {w : Nat} (v : BitVec w) :
    (wrB s b off v).mem.mem[b']? =
      match s.mem.mem[b']? with
      | some (.live B) => if b' = b then some (.live ⟨B.length, storeBits B.bytes off v⟩)
        else some (.live B)
      | x => x := by
  unfold wrB
  rcases h : s.mem.mem[b]? with _ | ⟨_ | ⟨n, B⟩⟩
  · by_cases e : b' = b
    · subst e; simp [h]
    · rcases h' : s.mem.mem[b']? with _ | ⟨_ | ⟨n', B'⟩⟩ <;> simp [e]
  · by_cases e : b' = b
    · subst e; simp [h]
    · rcases h' : s.mem.mem[b']? with _ | ⟨_ | ⟨n', B'⟩⟩ <;> simp [e]
  · by_cases e : b' = b
    · subst e
      simp [Std.HashMap.getElem?_insert, h]
    · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, Ne.symm e, ite_false]
      rcases h' : s.mem.mem[b']? with _ | ⟨_ | ⟨n', B'⟩⟩ <;> simp [e]

@[simp] theorem wrB_alloc (s : GlobalState) (b : BlockId) (off : Nat) {w : Nat} (v : BitVec w) :
    (wrB s b off v).alloc = s.alloc := by
  unfold wrB
  split <;> rfl

/-- A store keeps every block live, with its length. -/
@[simp] theorem InB_wr (s : GlobalState) (b : BlockId) (off : Nat) {w : Nat} (v : BitVec w)
    (b' : BlockId) (off' w' : Nat) : InB (wrB s b off v) b' off' w' ↔ InB s b' off' w' := by
  unfold InB
  rw [wrB_get]
  rcases h : s.mem.mem[b']? with _ | ⟨_ | ⟨n, B⟩⟩
  · simp
  · simp
  · by_cases e : b' = b
    · simp only [e, ite_true]
      constructor
      · rintro ⟨n', B', h1, h2⟩
        simp only [Option.some.injEq, Block.live.injEq, LiveBlock.mk.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        exact ⟨n, B, rfl, h2⟩
      · rintro ⟨n', B', h1, h2⟩
        simp only [Option.some.injEq, Block.live.injEq, LiveBlock.mk.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        exact ⟨n, storeBits B off v, rfl, h2⟩
    · simp only [e, ite_false]

/-- The bits a store writes are read back. -/
theorem rd_wr_same {s : GlobalState} {b : BlockId} {off w : Nat} (v : BitVec w)
    (h : InB s b off w) : rdB (wrB s b off v) b off w = v := by
  obtain ⟨n, B, hb, hin⟩ := h
  rw [wrB_of hb, rdB_of (storeState_self s b n B off v)]
  exact extract_storeBits_same _ _ _ hin

/-- A store keeps every range disjoint from its own. -/
theorem rd_wr_disj (s : GlobalState) {b : BlockId} {off w : Nat} (v : BitVec w)
    {b' : BlockId} {off' w' : Nat} (hd : Disj b' off' (off' + w') b off (off + w)) :
    rdB (wrB s b off v) b' off' w' = rdB s b' off' w' := by
  unfold rdB
  rw [wrB_get]
  rcases h : s.mem.mem[b']? with _ | ⟨_ | ⟨n, B⟩⟩
  · rfl
  · rfl
  · by_cases e : b' = b
    · subst e
      simp only [ite_true]
      have hd' : off + w ≤ off' ∨ off' + w' ≤ off := by
        rcases hd with hd | hd | hd
        · exact absurd rfl hd
        · exact Or.inr hd
        · exact Or.inl hd
      exact extract_storeBits_other _ _ _ _ hd'
    · simp only [e, ite_false]

/-- A store at bits inside `W` keeps a `Frame` with `W`. -/
theorem Frame.wr {s0 s : GlobalState} {W : BlockId → Nat → Prop} (hF : Frame s0 s W)
    {b : BlockId} {off w : Nat} (v : BitVec w) (h : InB s b off w)
    (hsub : ∀ k, off ≤ k → k < off + w → W b k) : Frame s0 (wrB s b off v) W := by
  obtain ⟨n, B, hb, hin⟩ := h
  rw [wrB_of hb]
  exact hF.trans ((Frame.storeState s b n B hb off v).mono fun _ k ⟨hb', h1, h2⟩ =>
    hb' ▸ hsub k h1 h2)

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

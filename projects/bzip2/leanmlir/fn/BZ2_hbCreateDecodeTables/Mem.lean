import BZ2_hbCreateDecodeTables.Basic
import Bzip2.Proofs.Huffman.Loops

/-!
# Memory: loads, stores and what they leave unchanged

SLLVM's memory is a map from block ids to blocks; a live block is one bit vector of
`8 * length` bits, `load w` at byte offset `o` reads bits `[8 o, 8 o + w)` and `store` replaces
them (patch `0001`, `Bzip2LeanMLIR.storeBits`).

* `Bits s b off w v`: block `b` is live in `s`, bits `[off, off + w)` lie inside it, and they are
  `v`. A load of such bits returns `v` (`load_value`); a store there gives a state `Stored` in
  the new value, with every disjoint `Bits` fact kept (`store_value`).
* `Frame s s' W`: `s'` has the same allocator and the same blocks as `s`, live with the same
  lengths, and the same bits outside `W` (a set of block ids and bit indices). Bits outside `W`
  keep their `Bits` facts (`Frame.bits`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

open LeanMLIR Bzip2LeanMLIR.CFG

/-- Block `b` of `s` is live, bits `[off, off + w)` lie inside it, and they are `v`. -/
def Bits (s : GlobalState) (b : BlockId) (off w : Nat) (v : BitVec w) : Prop :=
  ∃ n, ∃ B : BitVec (8 * n), s.mem.mem[b]? = some (.live ⟨n, B⟩) ∧ off + w ≤ 8 * n ∧
    B.extractLsb' off w = v

/-- `s'` has `s`'s allocator and blocks, live ones with the same length and the same bits outside
`W`. -/
def Frame (s s' : GlobalState) (W : BlockId → Nat → Prop) : Prop :=
  s'.alloc = s.alloc ∧ ∀ b, s'.mem.mem[b]? = s.mem.mem[b]? ∨
    ∃ n, ∃ B B' : BitVec (8 * n), s.mem.mem[b]? = some (.live ⟨n, B⟩) ∧
      s'.mem.mem[b]? = some (.live ⟨n, B'⟩) ∧ ∀ k, ¬ W b k → B'.getLsbD k = B.getLsbD k

/-- `s'` is `s` after `w` bits `v` were stored at bit `off` of block `b`. -/
structure Stored (s s' : GlobalState) (b : BlockId) (off w : Nat) (v : BitVec w) : Prop where
  same : Bits s' b off w v
  other : ∀ (b' : BlockId) (off' w' : Nat) (u : BitVec w'), Bits s b' off' w' u →
    (b' ≠ b ∨ off' + w' ≤ off ∨ off + w ≤ off') → Bits s' b' off' w' u
  frame : Frame s s' (fun b' k => b' = b ∧ off ≤ k ∧ k < off + w)

/-! ### Loads and stores -/

theorem run_liftM {α : Type} (x : MemorySSAM α) (s : GlobalState) :
    (liftM x : EffectM α) s =
      match x s.mem with
      | .poison => .poison
      | .value ⟨y, m⟩ => .value ⟨y, { s with mem := m }⟩ := by
  rcases s with ⟨alloc, mem⟩
  rfl

theorem live_inj {n n' : Nat} {B : BitVec (8 * n)} {B' : BitVec (8 * n')}
    (h : (some (Block.live ⟨n, B⟩) : Option Block) = some (.live ⟨n', B'⟩)) :
    ∃ e : n = n', e ▸ B = B' := by
  simp only [Option.some.injEq, Block.live.injEq, LiveBlock.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, eq_of_heq h⟩

theorem run_bind_m {α β : Type} (x : MemorySSAM α) (f : α → MemorySSAM β) (m : MemoryState) :
    (x >>= f) m = (x m >>= fun p => f p.1 p.2) := rfl
theorem run_pure_m {α : Type} (a : α) (m : MemoryState) :
    (pure a : MemorySSAM α) m = .value (a, m) := rfl
theorem run_get_m (m : MemoryState) :
    (getThe MemoryState : MemorySSAM _) m = .value (m, m) := rfl
theorem run_modify_m (f : MemoryState → MemoryState) (m : MemoryState) :
    (modifyThe MemoryState f : MemorySSAM Unit) m = .value ((), f m) := rfl
theorem run_throwUBIf_m (q : Prop) [Decidable q] (m : MemoryState) (hq : ¬ q) :
    (throwUBIf q : MemorySSAM Unit) m = .value ((), m) := by
  simp only [throwUBIf, hq, ite_false]; rfl

/-- A load of `w` bits `v`. -/
theorem load_value (s : GlobalState) (b : BlockId) (o : BitVec 64) (w : Nat) (v : BitVec w)
    (h : Bits s b (8 * o.toNat) w v) :
    (liftM (SLLVM.load (.value ⟨b, o⟩) w) : EffectM (LLVM.IntW w)) s = .value (.value v, s) := by
  obtain ⟨n, B, hb, hin, hv⟩ := h
  rw [run_liftM]
  have hm : s.mem[b]? = some (.live ⟨n, B⟩) := hb
  simp only [SLLVM.load, SLLVM.getLiveBlockOrUB]
  simp only [run_bind_m, run_pure_m, run_get_m, PoisonOr.value_bind, PoisonOr.getOrUB, hm]
  rw [run_throwUBIf_m _ _ (by simp only [Pointer.offsetInBits, LiveBlock.lengthInBits]; omega)]
  simp only [PoisonOr.value_bind, Pointer.offsetInBits, hv]

/-- The memory after storing `v` at bit `off` of block `b`, which holds `B`. -/
def storeState (s : GlobalState) (b : BlockId) (n : Nat) (B : BitVec (8 * n)) (off : Nat)
    {w : Nat} (v : BitVec w) : GlobalState :=
  { s with mem := { mem := s.mem.mem.insert b (.live ⟨n, storeBits B off v⟩) } }

/-- A store of `w` bits `v` inside a live block. -/
theorem store_run (s : GlobalState) (b : BlockId) (o : BitVec 64) (w : Nat) (v : BitVec w)
    (n : Nat) (B : BitVec (8 * n)) (hb : s.mem.mem[b]? = some (.live ⟨n, B⟩))
    (hin : 8 * o.toNat + w ≤ 8 * n) :
    (liftM (SLLVM.store (.value ⟨b, o⟩) (.value v)) : EffectM Unit) s =
      .value ((), storeState s b n B (8 * o.toNat) v) := by
  rw [run_liftM]
  have hm : s.mem[b]? = some (.live ⟨n, B⟩) := hb
  simp only [SLLVM.store, SLLVM.getLiveBlockOrUB]
  simp only [run_bind_m, run_pure_m, run_get_m, PoisonOr.value_bind, PoisonOr.getOrUB, hm]
  rw [run_throwUBIf_m _ _ (by simp only [Pointer.offsetInBits, LiveBlock.lengthInBits]; omega)]
  simp only [PoisonOr.value_bind, run_modify_m, Pointer.offsetInBits]
  rfl

theorem storeState_self (s : GlobalState) (b : BlockId) (n : Nat) (B : BitVec (8 * n)) (off : Nat)
    {w : Nat} (v : BitVec w) :
    (storeState s b n B off v).mem.mem[b]? = some (.live ⟨n, storeBits B off v⟩) := by
  simp [storeState]

theorem storeState_ne (s : GlobalState) (b b' : BlockId) (n : Nat) (B : BitVec (8 * n))
    (off : Nat) {w : Nat} (v : BitVec w) (h : b' ≠ b) :
    (storeState s b n B off v).mem.mem[b']? = s.mem.mem[b']? := by
  simp only [storeState, Std.HashMap.getElem?_insert, beq_iff_eq, Ne.symm h, ite_false]

/-! ### `Frame` -/

theorem Frame.refl (s : GlobalState) (W : BlockId → Nat → Prop) : Frame s s W :=
  ⟨rfl, fun _ => Or.inl rfl⟩

theorem Frame.mono {s s' : GlobalState} {W W' : BlockId → Nat → Prop} (h : Frame s s' W)
    (hW : ∀ b k, W b k → W' b k) : Frame s s' W' := by
  refine ⟨h.1, fun b => ?_⟩
  rcases h.2 b with h1 | ⟨n, B, B', h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨n, B, B', h1, h2, fun k hk => h3 k (fun hw => hk (hW b k hw))⟩

theorem Frame.trans {s1 s2 s3 : GlobalState} {W : BlockId → Nat → Prop} (h12 : Frame s1 s2 W)
    (h23 : Frame s2 s3 W) : Frame s1 s3 W := by
  refine ⟨h23.1.trans h12.1, fun b => ?_⟩
  rcases h12.2 b with e12 | ⟨n, B1, B2, h1, h2, h3⟩ <;>
    rcases h23.2 b with e23 | ⟨n', C2, C3, g2, g3, g4⟩
  · exact Or.inl (e23.trans e12)
  · rw [e12] at g2
    exact Or.inr ⟨n', C2, C3, g2, g3, g4⟩
  · rw [← e23] at h2
    exact Or.inr ⟨n, B1, B2, h1, h2, h3⟩
  · rw [h2] at g2
    obtain ⟨rfl, hB⟩ := live_inj g2
    subst hB
    exact Or.inr ⟨n, B1, C3, h1, g3, fun k hk => (g4 k hk).trans (h3 k hk)⟩

/-- Bits outside `W` keep their contents. -/
theorem Frame.bits {s s' : GlobalState} {W : BlockId → Nat → Prop} (h : Frame s s' W)
    {b : BlockId} {off w : Nat} {v : BitVec w} (hv : Bits s b off w v)
    (hW : ∀ k, off ≤ k → k < off + w → ¬ W b k) : Bits s' b off w v := by
  obtain ⟨n, B, hb, hin, hx⟩ := hv
  rcases h.2 b with e | ⟨n', B1, B2, h1, h2, h3⟩
  · exact ⟨n, B, e.trans hb, hin, hx⟩
  · rw [hb] at h1
    obtain ⟨rfl, hB⟩ := live_inj h1
    subst hB
    refine ⟨n, B2, h2, hin, ?_⟩
    rw [← hx]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and]
    exact h3 _ (hW _ (by omega) (by omega))

theorem Frame.storeState (s : GlobalState) (b : BlockId) (n : Nat) (B : BitVec (8 * n))
    (hb : s.mem.mem[b]? = some (.live ⟨n, B⟩)) (off : Nat) {w : Nat} (v : BitVec w) :
    Frame s (storeState s b n B off v) (fun b' k => b' = b ∧ off ≤ k ∧ k < off + w) := by
  refine ⟨rfl, fun b' => ?_⟩
  by_cases hb' : b' = b
  · subst hb'
    refine Or.inr ⟨n, B, storeBits B off v, hb, storeState_self _ _ _ _ _ _, fun k hk => ?_⟩
    by_cases hkn : k < 8 * n
    · rw [getLsbD_storeBits _ _ _ _ hkn]
      have : ¬ (off ≤ k ∧ k < off + w) := fun h => hk ⟨rfl, h⟩
      simp only [this, ite_false]
    · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hkn)]
  · exact Or.inl (storeState_ne _ _ _ _ _ _ _ hb')

/-! ### Stores -/

theorem Stored.of_storeState (s : GlobalState) (b : BlockId) (n : Nat) (B : BitVec (8 * n))
    (hb : s.mem.mem[b]? = some (.live ⟨n, B⟩)) (off w : Nat) (v : BitVec w)
    (hin : off + w ≤ 8 * n) : Stored s (storeState s b n B off v) b off w v := by
  refine ⟨⟨n, storeBits B off v, storeState_self _ _ _ _ _ _, hin,
    extract_storeBits_same _ _ _ hin⟩, fun b' off' w' u hu hd => ?_, Frame.storeState s b n B hb off v⟩
  obtain ⟨n', B', hb', hin', hx⟩ := hu
  by_cases hbb : b' = b
  · subst hbb
    rw [hb] at hb'
    obtain ⟨rfl, hB⟩ := live_inj hb'
    subst hB
    refine ⟨n, storeBits B off v, storeState_self _ _ _ _ _ _, hin', ?_⟩
    have hd' : off + w ≤ off' ∨ off' + w' ≤ off := by
      rcases hd with hd | hd | hd
      · exact absurd rfl hd
      · exact Or.inr hd
      · exact Or.inl hd
    rw [extract_storeBits_other _ _ _ _ hd']
    exact hx
  · exact ⟨n', B', (storeState_ne _ _ _ _ _ _ _ hbb).trans hb', hin', hx⟩

/-- A store of `w` bits where `w` bits are known: it succeeds, and the memory is `Stored`. -/
theorem store_value (s : GlobalState) (b : BlockId) (o : BitVec 64) (w : Nat) (v u : BitVec w)
    (h : Bits s b (8 * o.toNat) w u) :
    ∃ s', (liftM (SLLVM.store (.value ⟨b, o⟩) (.value v)) : EffectM Unit) s = .value ((), s') ∧
      Stored s s' b (8 * o.toNat) w v := by
  obtain ⟨n, B, hb, hin, -⟩ := h
  exact ⟨_, store_run s b o w v n B hb hin, Stored.of_storeState s b n B hb _ w v hin⟩

/-- `load_value` at an offset given by its value. -/
theorem load_at (s : GlobalState) (b : BlockId) (o : BitVec 64) (k w : Nat) (v : BitVec w)
    (ho : o.toNat = k) (h : Bits s b (8 * k) w v) :
    (liftM (SLLVM.load (.value ⟨b, o⟩) w) : EffectM (LLVM.IntW w)) s = .value (.value v, s) :=
  load_value s b o w v (ho ▸ h)

/-- `store_value` at an offset given by its value. -/
theorem store_at (s : GlobalState) (b : BlockId) (o : BitVec 64) (k w : Nat) (v u : BitVec w)
    (ho : o.toNat = k) (h : Bits s b (8 * k) w u) :
    ∃ s', (liftM (SLLVM.store (.value ⟨b, o⟩) (.value v)) : EffectM Unit) s = .value ((), s') ∧
      Stored s s' b (8 * k) w v := by
  subst ho
  exact store_value s b o w v u h

/-! ### Regions: disjoint bit ranges, arrays of words and bytes -/

/-- Bits `[lo, hi)` of block `b` and bits `[lo', hi')` of block `b'` do not overlap. -/
def Disj (b : BlockId) (lo hi : Nat) (b' : BlockId) (lo' hi' : Nat) : Prop :=
  b ≠ b' ∨ hi ≤ lo' ∨ hi' ≤ lo

theorem Disj.symm {b b' : BlockId} {lo hi lo' hi' : Nat} (h : Disj b lo hi b' lo' hi') :
    Disj b' lo' hi' b lo hi := by
  rcases h with h | h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Sub-ranges of disjoint ranges are disjoint. -/
theorem Disj.mono {b b' : BlockId} {lo hi lo' hi' lo2 hi2 lo2' hi2' : Nat}
    (h : Disj b lo hi b' lo' hi') (h1 : lo ≤ lo2) (h2 : hi2 ≤ hi) (h3 : lo' ≤ lo2')
    (h4 : hi2' ≤ hi') (h5 : lo2 ≤ hi2) (h6 : lo2' ≤ hi2') : Disj b lo2 hi2 b' lo2' hi2' := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- A store keeps the bits of every range disjoint from its own. -/
theorem Stored.keep {s s' : GlobalState} {b : BlockId} {off w : Nat} {v : BitVec w}
    (hS : Stored s s' b off w v) {b' : BlockId} {off' w' : Nat} {u : BitVec w'}
    (hu : Bits s b' off' w' u) (hd : Disj b' off' (off' + w') b off (off + w)) :
    Bits s' b' off' w' u :=
  hS.other b' off' w' u hu hd

/-- A store inside `W` keeps a `Frame` with `W`. -/
theorem Frame.store {s0 s s' : GlobalState} {W : BlockId → Nat → Prop} (hF : Frame s0 s W)
    {b : BlockId} {off w : Nat} {v : BitVec w} (hS : Stored s s' b off w v)
    (hsub : ∀ k, off ≤ k → k < off + w → W b k) : Frame s0 s' W :=
  hF.trans (hS.frame.mono fun b' k ⟨hb, h1, h2⟩ => hb ▸ hsub k h1 h2)

/-- `p` points at `m` bytes inside a live block of `s`. -/
def Live (s : GlobalState) (p : Pointer) (m : Nat) : Prop :=
  ∃ n, ∃ B : BitVec (8 * n), s.mem.mem[p.id]? = some (.live ⟨n, B⟩) ∧ p.offset.toNat + m ≤ n

theorem Live.frame {s s' : GlobalState} {p : Pointer} {m : Nat} {W : BlockId → Nat → Prop}
    (h : Live s p m) (hF : Frame s s' W) : Live s' p m := by
  obtain ⟨n, B, hb, hm⟩ := h
  rcases hF.2 p.id with e | ⟨n', B1, B2, h1, h2, -⟩
  · exact ⟨n, B, e.trans hb, hm⟩
  · rw [hb] at h1
    obtain ⟨rfl, -⟩ := live_inj h1
    exact ⟨n, B2, h2, hm⟩

/-- Inside a live region, the bits hold something. -/
theorem Live.bits {s : GlobalState} {p : Pointer} {m : Nat} (h : Live s p m) {off w : Nat}
    (h2 : off + w ≤ 8 * (p.offset.toNat + m)) : ∃ u : BitVec w, Bits s p.id off w u := by
  obtain ⟨n, B, hb, hm⟩ := h
  exact ⟨B.extractLsb' off w, n, B, hb, by omega, rfl⟩

/-- The `n` 32-bit words from `p` hold `v[0..n)`, as `Int32`s (two's complement). -/
def Words (s : GlobalState) (p : Pointer) (n : Nat) (v : Array Int) : Prop :=
  ∀ k < n, Bits s p.id (8 * (p.offset.toNat + 4 * k)) 32 (BitVec.ofInt 32 v[k]!)

/-- The bytes from `p` hold `L`: `length[0..L.size)`. -/
def Bytes (s : GlobalState) (p : Pointer) (L : Array UInt8) : Prop :=
  ∀ j < L.size, Bits s p.id (8 * (p.offset.toNat + j)) 8 L[j]!.toBitVec

/-- The first `acc.length` 32-bit words from `p` hold the list `acc`. -/
def Syms (s : GlobalState) (p : Pointer) (acc : List Nat) : Prop :=
  ∀ k < acc.length, Bits s p.id (8 * (p.offset.toNat + 4 * k)) 32
    (BitVec.ofInt 32 (acc.getD k 0 : Int))

theorem Words.keep {s s' : GlobalState} {p : Pointer} {n : Nat} {v : Array Int} (h : Words s p n v)
    {b : BlockId} {off w : Nat} {x : BitVec w} (hS : Stored s s' b off w x)
    (hd : Disj p.id (8 * p.offset.toNat) (8 * (p.offset.toNat + 4 * n)) b off (off + w)) :
    Words s' p n v :=
  fun k hk => hS.keep (h k hk) (hd.mono (by omega) (by omega) le_rfl le_rfl (by omega) (by omega))

theorem Bytes.keep {s s' : GlobalState} {p : Pointer} {L : Array UInt8} (h : Bytes s p L)
    {b : BlockId} {off w : Nat} {x : BitVec w} (hS : Stored s s' b off w x)
    (hd : Disj p.id (8 * p.offset.toNat) (8 * (p.offset.toNat + L.size)) b off (off + w)) :
    Bytes s' p L :=
  fun j hj => hS.keep (h j hj) (hd.mono (by omega) (by omega) le_rfl le_rfl (by omega) (by omega))

theorem Syms.keep {s s' : GlobalState} {p : Pointer} {acc : List Nat} (h : Syms s p acc)
    {b : BlockId} {off w : Nat} {x : BitVec w} (hS : Stored s s' b off w x)
    (hd : Disj p.id (8 * p.offset.toNat) (8 * (p.offset.toNat + 4 * acc.length)) b off (off + w)) :
    Syms s' p acc :=
  fun k hk => hS.keep (h k hk) (hd.mono (by omega) (by omega) le_rfl le_rfl (by omega) (by omega))

/-- A store of word `k` sets entry `k`. -/
theorem Words.set {s s' : GlobalState} {p : Pointer} {n : Nat} {v : Array Int} (h : Words s p n v)
    (hn : n ≤ v.size) {k : Nat} (hk : k < n) {x : Int}
    (hS : Stored s s' p.id (8 * (p.offset.toNat + 4 * k)) 32 (BitVec.ofInt 32 x)) :
    Words s' p n (v.set! k x) := by
  intro k' hk'
  rw [Bzip2.Proofs.Huffman.Loops.getElem!_set!]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos ⟨rfl, by omega⟩]
    exact hS.same
  · rw [if_neg (fun h => hkk h.1)]
    exact hS.keep (h k' hk') (by right; by_cases hlt : k' < k <;> [left; right] <;> omega)

/-- A store of word `acc.length` appends to the list. -/
theorem Syms.push {s s' : GlobalState} {p : Pointer} {acc : List Nat} (h : Syms s p acc) (j : Nat)
    (hS : Stored s s' p.id (8 * (p.offset.toNat + 4 * acc.length)) 32
      (BitVec.ofInt 32 (j : Int))) : Syms s' p (acc ++ [j]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hkk : k = acc.length
  · subst hkk
    have : (acc ++ [j]).getD acc.length 0 = j := by
      simp [List.getD_eq_getElem?_getD]
    rw [this]
    exact hS.same
  · have hk' : k < acc.length := by omega
    have : (acc ++ [j]).getD k 0 = acc.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk']
    rw [this]
    exact hS.keep (h k hk') (by right; left; omega)

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

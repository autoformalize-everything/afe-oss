import BZ2_hbMakeCodeLengths.Mem

/-!
# `BZ2_hbMakeCodeLengths`: the three local arrays

`BZ2_hbMakeCodeLengths` keeps `heap[260]`, `weight[516]` and `parent[516]` on the stack
(`huffman.c:75-77`, `BZ_MAX_ALPHA_SIZE = 258`, `bzlib_private.h:115`). In the IR they are three
`alloca`s (`ir.ll:7-9`), which SLLVM's `alloca` (`SLLVM.alloca`) puts in fresh, zero-filled blocks
with the ids `a`, `a + 1`, `a + 2`, `a` the allocator's next free id; nothing frees them.

* `allocState`, `alloca_run`: what one `alloca` does to the memory.
* `Arr s b n f`: block `b`, from offset 0, holds the `n` 32-bit words `f 0, ..., f (n - 1)` as
  `Int32`s; `Arr.load`, `Arr.store`, `Arr.set`, `Arr.keep`: loads, stores and what they keep.
* `Mem3 s a H W P`: the three blocks hold `heap = H`, `weight = W`, `parent = P`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG

/-! ### `alloca` -/

/-- The memory after an `alloca` of `w` bits: a zero-filled block of `(w + 7) / 8` bytes at the
allocator's next id, and the allocator moved on by one. -/
def allocState (s : GlobalState) (w : Nat) : GlobalState :=
  { alloc := ⟨s.alloc.nextFreeBlock + 1⟩,
    mem := { mem := s.mem.mem.insert ⟨s.alloc.nextFreeBlock⟩ (.live ⟨(w + 7) / 8, 0#_⟩) } }

theorem alloca_run (w : Nat) (s : GlobalState) :
    (SLLVM.alloca w : EffectM SLLVM.Ptr) s =
      .value (PoisonOr.value ⟨⟨s.alloc.nextFreeBlock⟩, 0⟩, allocState s w) := by
  rcases s with ⟨⟨n⟩, ⟨m⟩⟩
  rfl

@[simp] theorem allocState_next (s : GlobalState) (w : Nat) :
    (allocState s w).alloc.nextFreeBlock = s.alloc.nextFreeBlock + 1 := rfl

theorem allocState_self (s : GlobalState) (w : Nat) :
    (allocState s w).mem.mem[(⟨s.alloc.nextFreeBlock⟩ : BlockId)]? =
      some (.live ⟨(w + 7) / 8, 0#_⟩) := by
  simp [allocState]

theorem allocState_ne (s : GlobalState) (w : Nat) (b : BlockId)
    (h : b ≠ ⟨s.alloc.nextFreeBlock⟩) :
    (allocState s w).mem.mem[b]? = s.mem.mem[b]? := by
  simp only [allocState, Std.HashMap.getElem?_insert, beq_iff_eq]
  rw [ite_eq_right (Ne.symm h)]

/-! ### Arrays of words in a block -/

/-- Block `b`, from offset 0, holds the `n` words `f 0, ..., f (n - 1)`, as `Int32`s. -/
def Arr (s : GlobalState) (b : BlockId) (n : Nat) (f : Nat → Int) : Prop :=
  ∀ j < n, Bits s b (8 * (4 * j)) 32 (BitVec.ofInt 32 (f j))

/-- A fresh `alloca` block of `4 n` bytes holds `n` zero words. -/
theorem Arr.alloc (s : GlobalState) (n : Nat) :
    Arr (allocState s (32 * n)) ⟨s.alloc.nextFreeBlock⟩ n (fun _ => 0) := by
  intro j hj
  refine ⟨(32 * n + 7) / 8, 0#_, allocState_self s _, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp

/-- A word of an `Arr` loads as its value. -/
theorem Arr.load {s : GlobalState} {b : BlockId} {n : Nat} {f : Nat → Int} (h : Arr s b n f)
    {j : Nat} (hj : j < n) (o : BitVec 64) (ho : o.toNat = 4 * j) :
    (liftM (SLLVM.load (.value ⟨b, o⟩) 32) : EffectM (LLVM.IntW 32)) s =
      .value (.value (BitVec.ofInt 32 (f j)), s) :=
  load_at s b o (4 * j) 32 _ ho (h j hj)

/-- A store into a word of an `Arr` succeeds. -/
theorem Arr.store {s : GlobalState} {b : BlockId} {n : Nat} {f : Nat → Int} (h : Arr s b n f)
    {k : Nat} (hk : k < n) (o : BitVec 64) (ho : o.toNat = 4 * k) (v : BitVec 32) :
    ∃ s', (liftM (SLLVM.store (.value ⟨b, o⟩) (.value v)) : EffectM Unit) s = .value ((), s') ∧
      Stored s s' b (8 * (4 * k)) 32 v :=
  store_at s b o (4 * k) 32 v _ ho (h k hk)

/-- After a store of `x` into word `k`, the array holds `f` updated at `k`. -/
theorem Arr.set {s s' : GlobalState} {b : BlockId} {n : Nat} {f : Nat → Int} (h : Arr s b n f)
    {k : Nat} {x : Int} (hS : Stored s s' b (8 * (4 * k)) 32 (BitVec.ofInt 32 x)) :
    Arr s' b n (Function.update f k x) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self]
    exact hS.same
  · rw [Function.update_of_ne hjk]
    exact hS.keep (h j hj) (by right; by_cases hlt : j < k <;> [left; right] <;> omega)

/-- A store into another block keeps an `Arr`. -/
theorem Arr.keep {s s' : GlobalState} {b b' : BlockId} {n : Nat} {f : Nat → Int}
    (h : Arr s b n f) {off w : Nat} {v : BitVec w} (hS : Stored s s' b' off w v) (hb : b ≠ b') :
    Arr s' b n f :=
  fun j hj => hS.keep (h j hj) (Or.inl hb)

theorem Arr.congr {s : GlobalState} {b : BlockId} {n : Nat} {f g : Nat → Int} (h : Arr s b n f)
    (e : ∀ j < n, f j = g j) : Arr s b n g :=
  fun j hj => by rw [← e j hj]; exact h j hj

/-! ### The three local arrays -/

/-- `heap` (block `a`, 260 words), `weight` (block `a + 1`, 516 words) and `parent` (block
`a + 2`, 516 words) hold `H`, `W` and `P`. -/
structure Mem3 (s : GlobalState) (a : Nat) (H W P : Nat → Int) : Prop where
  h : Arr s ⟨a⟩ 260 H
  w : Arr s ⟨a + 1⟩ 516 W
  p : Arr s ⟨a + 2⟩ 516 P

theorem blk_ne {a i j : Nat} (h : i ≠ j) : (⟨a + i⟩ : BlockId) ≠ ⟨a + j⟩ := by
  intro e
  simp only [BlockId.mk.injEq] at e
  omega

theorem blk_ne0 {a j : Nat} (h : j ≠ 0) : (⟨a⟩ : BlockId) ≠ ⟨a + j⟩ := by
  intro e
  simp only [BlockId.mk.injEq] at e
  omega

theorem blk_ne0' {a j : Nat} (h : j ≠ 0) : (⟨a + j⟩ : BlockId) ≠ ⟨a⟩ :=
  Ne.symm (blk_ne0 h)

theorem Mem3.setH {s s' : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {k : Nat} {x : Int} (hS : Stored s s' ⟨a⟩ (8 * (4 * k)) 32 (BitVec.ofInt 32 x)) :
    Mem3 s' a (Function.update H k x) W P :=
  ⟨m.h.set hS, m.w.keep hS (blk_ne0' (by omega)), m.p.keep hS (blk_ne0' (by omega))⟩

theorem Mem3.setW {s s' : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {k : Nat} {x : Int} (hS : Stored s s' ⟨a + 1⟩ (8 * (4 * k)) 32 (BitVec.ofInt 32 x)) :
    Mem3 s' a H (Function.update W k x) P :=
  ⟨m.h.keep hS (blk_ne0 (by omega)), m.w.set hS, m.p.keep hS (blk_ne (by omega))⟩

theorem Mem3.setP {s s' : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {k : Nat} {x : Int} (hS : Stored s s' ⟨a + 2⟩ (8 * (4 * k)) 32 (BitVec.ofInt 32 x)) :
    Mem3 s' a H W (Function.update P k x) :=
  ⟨m.h.keep hS (blk_ne0 (by omega)), m.w.keep hS (blk_ne (by omega)), m.p.set hS⟩

/-- A store outside the three blocks keeps them. -/
theorem Mem3.keep {s s' : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {b : BlockId} {off w : Nat} {v : BitVec w} (hS : Stored s s' b off w v) (hb : b.id < a) :
    Mem3 s' a H W P := by
  have ne : ∀ j, (⟨a + j⟩ : BlockId) ≠ b := fun j e => by subst e; simp at hb
  exact ⟨m.h.keep hS (by simpa using ne 0), m.w.keep hS (ne 1), m.p.keep hS (ne 2)⟩

/-! ### Word offsets in the local arrays -/

/-- The byte offset of `getelementptr [n x i32], p, 0, (sext j)` from an `alloca` (offset 0). -/
theorem off_word (j : Nat) (h : j < 2 ^ 31) :
    ((0 : BitVec 64) + BitVec.signExtend 64 (BitVec.ofInt 32 (j : Int)) *
      BitVec.ofInt 64 4).toNat = 4 * j := by
  have := offset_word 0 j h (by simp; omega)
  simpa using this

/-! ### Blocks other than the allocas' are untouched -/

/-- `s'` has `s`'s allocator and the same blocks as `s` at every id but `a`, `a + 1` and
`a + 2` (the three local arrays). -/
def Same (s s' : GlobalState) (a : Nat) : Prop :=
  s'.alloc = s.alloc ∧
    ∀ b : BlockId, (b.id < a ∨ a + 3 ≤ b.id) → s'.mem.mem[b]? = s.mem.mem[b]?

theorem Same.refl (s : GlobalState) (a : Nat) : Same s s a := ⟨rfl, fun _ _ => rfl⟩

theorem Same.trans {s1 s2 s3 : GlobalState} {a : Nat} (h12 : Same s1 s2 a) (h23 : Same s2 s3 a) :
    Same s1 s3 a :=
  ⟨h23.1.trans h12.1, fun b hb => (h23.2 b hb).trans (h12.2 b hb)⟩

theorem Same.bits {s s' : GlobalState} {a : Nat} (h : Same s s' a) {b : BlockId} {off w : Nat}
    {v : BitVec w} (hv : Bits s b off w v) (hb : b.id < a) : Bits s' b off w v := by
  obtain ⟨n, B, h1, h2, h3⟩ := hv
  exact ⟨n, B, (h.2 b (Or.inl hb)).trans h1, h2, h3⟩

theorem Same.live {s s' : GlobalState} {a : Nat} (h : Same s s' a) {p : Pointer} {m : Nat}
    (hp : Live s p m) (hb : p.id.id < a) : Live s' p m := by
  obtain ⟨n, B, h1, h2⟩ := hp
  exact ⟨n, B, (h.2 p.id (Or.inl hb)).trans h1, h2⟩

theorem Same.words {s s' : GlobalState} {a : Nat} (h : Same s s' a) {p : Pointer} {n : Nat}
    {v : Array Int} (hp : Words s p n v) (hb : p.id.id < a) : Words s' p n v :=
  fun k hk => h.bits (hp k hk) hb

/-- A store leaves every other block as it was. -/
theorem Stored.get_ne {s s' : GlobalState} {b : BlockId} {off w : Nat} {v : BitVec w}
    (hS : Stored s s' b off w v) {b' : BlockId} (hb : b' ≠ b) :
    s'.mem.mem[b']? = s.mem.mem[b']? := by
  rcases hS.frame.2 b' with e | ⟨n, B, B', h1, h2, h3⟩
  · exact e
  · rw [h1, h2]
    have : B' = B := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      exact h3 i (fun hw => hb hw.1)
    rw [this]

/-- A store into a block with id in `a .. a + 2` keeps the other blocks. -/
theorem Stored.sameBelow {s s' : GlobalState} {b : BlockId} {off w : Nat} {v : BitVec w}
    (hS : Stored s s' b off w v) {a : Nat} (hb : a ≤ b.id) (hb' : b.id < a + 3) : Same s s' a :=
  ⟨hS.frame.1, fun b' hb'' => hS.get_ne (fun e => by subst e; omega)⟩

theorem Mem3.storeH {s : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {k : Nat} (hk : k < 260) (o : BitVec 64) (ho : o.toNat = 4 * k) (x : Int) :
    ∃ s', (liftM (SLLVM.store (.value ⟨⟨a⟩, o⟩) (.value (BitVec.ofInt 32 x))) : EffectM Unit) s =
      .value ((), s') ∧ Mem3 s' a (Function.update H k x) W P ∧ Same s s' a := by
  obtain ⟨s', e, hS⟩ := m.h.store hk o ho (BitVec.ofInt 32 x)
  exact ⟨s', e, m.setH hS, hS.sameBelow (le_refl _) (by simp)⟩

theorem Mem3.storeW {s : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {k : Nat} (hk : k < 516) (o : BitVec 64) (ho : o.toNat = 4 * k) (x : Int) :
    ∃ s', (liftM (SLLVM.store (.value ⟨⟨a + 1⟩, o⟩) (.value (BitVec.ofInt 32 x))) :
      EffectM Unit) s = .value ((), s') ∧ Mem3 s' a H (Function.update W k x) P ∧
      Same s s' a := by
  obtain ⟨s', e, hS⟩ := m.w.store hk o ho (BitVec.ofInt 32 x)
  exact ⟨s', e, m.setW hS, hS.sameBelow (by simp) (by simp)⟩

theorem Mem3.storeP {s : GlobalState} {a : Nat} {H W P : Nat → Int} (m : Mem3 s a H W P)
    {k : Nat} (hk : k < 516) (o : BitVec 64) (ho : o.toNat = 4 * k) (x : Int) :
    ∃ s', (liftM (SLLVM.store (.value ⟨⟨a + 2⟩, o⟩) (.value (BitVec.ofInt 32 x))) :
      EffectM Unit) s = .value ((), s') ∧ Mem3 s' a H W (Function.update P k x) ∧
      Same s s' a := by
  obtain ⟨s', e, hS⟩ := m.p.store hk o ho (BitVec.ofInt 32 x)
  exact ⟨s', e, m.setP hS, hS.sameBelow (by simp) (by simp)⟩

/-! ### The three `alloca`s of the entry block -/

/-- The memory after the entry block's three `alloca`s (`ir.ll:7-9`). -/
def alloc3 (s : GlobalState) : GlobalState :=
  allocState (allocState (allocState s 8320) 16512) 16512

theorem Bits.allocState {s : GlobalState} {b : BlockId} {off w : Nat} {v : BitVec w}
    (h : Bits s b off w v) (w' : Nat) (hb : b ≠ ⟨s.alloc.nextFreeBlock⟩) :
    Bits (allocState s w') b off w v := by
  obtain ⟨n, B, h1, h2, h3⟩ := h
  exact ⟨n, B, (allocState_ne s w' b hb).trans h1, h2, h3⟩

theorem Arr.allocState {s : GlobalState} {b : BlockId} {n : Nat} {f : Nat → Int} (h : Arr s b n f)
    (w' : Nat) (hb : b ≠ ⟨s.alloc.nextFreeBlock⟩) : Arr (allocState s w') b n f :=
  fun j hj => (h j hj).allocState w' hb

@[simp] theorem alloc3_next (s : GlobalState) :
    (alloc3 s).alloc.nextFreeBlock = s.alloc.nextFreeBlock + 3 := rfl

/-- After the entry block, the three blocks are zero-filled arrays. -/
theorem mem3_alloc3 (s : GlobalState) :
    Mem3 (alloc3 s) s.alloc.nextFreeBlock (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  have h0 := Arr.alloc s 260
  have h1 := Arr.alloc (allocState s 8320) 516
  have h2 := Arr.alloc (allocState (allocState s 8320) 16512) 516
  simp only [allocState_next] at h1 h2
  refine ⟨((h0.allocState 16512 ?_).allocState 16512 ?_), (h1.allocState 16512 ?_), h2⟩ <;>
    simp only [allocState_next, ne_eq, BlockId.mk.injEq] <;> omega

/-- The entry block keeps the blocks below `a`. -/
theorem same_alloc3 (s : GlobalState) (b : BlockId)
    (hb : b.id < s.alloc.nextFreeBlock ∨ s.alloc.nextFreeBlock + 3 ≤ b.id) :
    (alloc3 s).mem.mem[b]? = s.mem.mem[b]? := by
  have ne : ∀ j, j < 3 → b ≠ ⟨s.alloc.nextFreeBlock + j⟩ := fun j hj e => by
    have := congrArg BlockId.id e
    simp only at this
    omega
  unfold alloc3
  rw [allocState_ne _ _ _ (by simpa using ne 2 (by omega)),
    allocState_ne _ _ _ (by simpa using ne 1 (by omega)),
    allocState_ne _ _ _ (by simpa using ne 0 (by omega))]

theorem Bits.alloc3 {s : GlobalState} {b : BlockId} {off w : Nat} {v : BitVec w}
    (h : Bits s b off w v) (hb : b.id < s.alloc.nextFreeBlock) : Bits (alloc3 s) b off w v := by
  obtain ⟨n, B, h1, h2, h3⟩ := h
  exact ⟨n, B, (same_alloc3 s b (Or.inl hb)).trans h1, h2, h3⟩

theorem Live.alloc3 {s : GlobalState} {p : Pointer} {m : Nat} (h : Live s p m)
    (hb : p.id.id < s.alloc.nextFreeBlock) : Live (alloc3 s) p m := by
  obtain ⟨n, B, h1, h2⟩ := h
  exact ⟨n, B, (same_alloc3 s p.id (Or.inl hb)).trans h1, h2⟩

theorem Words.alloc3 {s : GlobalState} {p : Pointer} {n : Nat} {v : Array Int}
    (h : Words s p n v) (hb : p.id.id < s.alloc.nextFreeBlock) : Words (alloc3 s) p n v :=
  fun k hk => (h k hk).alloc3 hb

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

import add_pair_to_block.Writes

/-!
# `add_pair_to_block`: runs of several nodes

* `Reach`: `runFuel` composed over several steps (as in `fn/BZ2_hbAssignCodes/Steps.lean`).
* `loop`: the CRC loop `for (i = 0; i < s->state_in_len; i++) BZ_UPDATE_CRC(s->blockCRC, ch)`
  (`bzlib.c:220-222`), nodes 1 and 2, by induction on the passes left: it ends at node 1 with
  `i = state_in_len`, `blockCRC` holding `crcN crc0 c len` (the Oracle's `Crc.updateByte` folded
  over `len` bytes `c`) and nothing else changed.
* `Appends`: several chunks `s->block[s->nblock] = v; s->nblock++` in a row, and what they leave
  (`Appends.spec`).
-/

namespace Bzip2LeanMLIR.Fn.add_pair_to_block

open LeanMLIR Bzip2LeanMLIR.CFG

section
variable (env : Env)

/-! ### `Reach` -/

/-- From node `pc` with slots `st` on memory `s`, `runFuel` gets to node `pc'` with slots `st'` and
memory `s'`, without UB and without returning, in some number `k` of steps: any fuel `k + m` from
`pc` does what fuel `m` does from `pc'`. -/
def Reach (pc : Nat) (st : St) (s : GlobalState) (pc' : Nat) (st' : St) (s' : GlobalState) :
    Prop :=
  ∃ k, ∀ m, (fn.runFuel env (k + m) pc st : StateT GlobalState PoisonOr _) s =
    (fn.runFuel env m pc' st' : StateT GlobalState PoisonOr _) s'

theorem Reach.refl (pc : Nat) (st : St) (s : GlobalState) : Reach env pc st s pc st s :=
  ⟨0, fun m => by rw [Nat.zero_add]⟩

theorem Reach.trans {pc pc' pc'' : Nat} {st st' st'' : St} {s s' s'' : GlobalState}
    (h1 : Reach env pc st s pc' st' s') (h2 : Reach env pc' st' s' pc'' st'' s'') :
    Reach env pc st s pc'' st'' s'' := by
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  exact ⟨k1 + k2, fun m => by rw [Nat.add_assoc, h1, h2]⟩

/-- One step that goes on to a node. -/
theorem Reach.step {pc pc' : Nat} {st st' : St} {s s' : GlobalState}
    (h : (fn.step env pc st : StateT GlobalState PoisonOr _) s = .value (.inl (pc', st'), s')) :
    Reach env pc st s pc' st' s' := by
  refine ⟨1, fun m => ?_⟩
  rw [Nat.add_comm, Fn.runFuel_succ]
  simp only [EffectM.bind_eq, h]
  rfl

/-- At node 10 (`ret`) the run returns, with no UB. -/
theorem runFuel_ret (m : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (m + 1) 10 st : StateT GlobalState PoisonOr _) s = .value (some .nil, s) := by
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq, step10]
  rfl

end

/-! ### The CRC loop -/

/-- The CRC after `i` passes of the loop: `i` bytes `c` folded into `crc0` with the Oracle's
`Crc.updateByte`, as `Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse` states the Oracle's. -/
def crcN (crc0 : UInt32) (c : UInt8) (i : Nat) : UInt32 :=
  (List.replicate i c).foldl Bzip2.Oracle.Crc.updateByte crc0

theorem crcN_succ (crc0 : UInt32) (c : UInt8) (i : Nat) :
    crcN crc0 c (i + 1) = Bzip2.Oracle.Crc.updateByte (crcN crc0 c i) c := by
  simp only [crcN, List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The bits of `s->blockCRC`, the only ones the loop writes. -/
def crcW (p : Pointer) (b : BlockId) (k : Nat) : Prop :=
  b = p.id ∧ 8 * (p.offset.toNat + 648) ≤ k ∧ k < 8 * (p.offset.toNat + 648) + 32

/-- At node 1 after `i` passes: the slots hold `s`, `i`, `ch` and the table's address, and the
memory is `s0`'s with `s->blockCRC` holding `crcN crc0 c i`. -/
structure LoopInv (s0 : GlobalState) (p tbl : Pointer) (c : UInt8) (crc0 : UInt32) (i : Nat)
    (st : St) (s : GlobalState) : Prop where
  h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)
  h1 : st 1 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32)
  h2 : st 2 = (PoisonOr.value c.toBitVec : LLVM.IntW 8)
  h4 : st 4 = (PoisonOr.value tbl : SLLVM.Ptr)
  frame : Frame s0 s (crcW p)
  crc : Bits s p.id (8 * (p.offset.toNat + 648)) 32 (crcN crc0 c i).toBitVec

/-- Bits of `s0` outside `s->blockCRC` are kept during the loop. -/
theorem LoopInv.keep {s0 s : GlobalState} {p tbl : Pointer} {c : UInt8} {crc0 : UInt32} {i : Nat}
    {st : St} (h : LoopInv s0 p tbl c crc0 i st s) {b : BlockId} {off w : Nat} {v : BitVec w}
    (hv : Bits s0 b off w v)
    (hd : b ≠ p.id ∨ off + w ≤ 8 * (p.offset.toNat + 648) ∨
      8 * (p.offset.toNat + 648) + 32 ≤ off) : Bits s b off w v :=
  h.frame.bits hv fun k h1 h2 ⟨hb, h3, h4⟩ => by
    rcases hd with hd | hd | hd
    · exact hd hb
    · omega
    · omega

/-- The loop, from `i` passes done to `len`: it reaches node 1 with `i = len`, no UB. -/
theorem loop (env : Env) (s0 : GlobalState) (p tbl : Pointer) (c : UInt8) (crc0 : UInt32)
    (len : Nat) (hl : len < 2 ^ 31) (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hT64 : tbl.offset.toNat + 1024 ≤ 2 ^ 64) (htne : tbl.id ≠ p.id)
    (hT : ∀ j < 256, Bits s0 tbl.id (8 * (tbl.offset.toNat + 4 * j)) 32
      (Bzip2.Oracle.Crc.table[j]!).toBitVec)
    (hlen : Bits s0 p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len)) :
    ∀ k i (st : St) (s : GlobalState), i + k = len → LoopInv s0 p tbl c crc0 i st s →
      ∃ st' s', Reach env 1 st s 1 st' s' ∧ LoopInv s0 p tbl c crc0 len st' s' := by
  intro k
  induction k with
  | zero =>
    intro i st s hi h
    rw [Nat.add_zero] at hi
    subst hi
    exact ⟨st, s, Reach.refl env 1 st s, h⟩
  | succ k ih =>
    intro i st s hi h
    have hlen' := h.keep hlen (Or.inr (Or.inl (by omega)))
    have hT' : ∀ j < 256, Bits s tbl.id (8 * (tbl.offset.toNat + 4 * j)) 32
        (Bzip2.Oracle.Crc.table[j]!).toBitVec := fun j hj => h.keep (hT j hj) (Or.inl htne)
    have hR1 := Reach.step env (step1_lt env st s p i len h.h0 h.h1 h64 hlen' (by omega) hl
      (by omega))
    obtain ⟨s', e, hS⟩ := step2 env st s p tbl c i (crcN crc0 c i) h.h0 h.h2 h.h4 h.h1
      (by omega) h64 h.crc hT64 hT'
    have hR2 := Reach.step env e
    have hI : LoopInv s0 p tbl c crc0 (i + 1) (Function.update st 1
        (PoisonOr.value (BitVec.ofNat 32 (i + 1)) : LLVM.IntW 32)) s' := by
      refine ⟨?_, ?_, ?_, ?_, h.frame.store hS fun k h1 h2 => ⟨rfl, h1, h2⟩, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact h.h0
      · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact h.h2
      · rw [Function.update_of_ne (by omega)]; exact h.h4
      · rw [crcN_succ]; exact hS.same
    obtain ⟨st', s'', hR, hI'⟩ := ih (i + 1) _ s' (by omega) hI
    exact ⟨st', s'', (hR1.trans env hR2).trans env hR, hI'⟩

/-! ### Chunks in a row -/

/-- `s'` is `s` after the chunks `s->block[s->nblock] = v; s->nblock++` for the bytes `l`, in
order, from `s->nblock = n`. -/
inductive Appends (p blk : Pointer) : GlobalState → GlobalState → Nat → List (BitVec 8) → Prop
  | nil (s : GlobalState) (n : Nat) : Appends p blk s s n []
  | cons {s s1 s' : GlobalState} {n : Nat} {v : BitVec 8} {l : List (BitVec 8)} :
      Appended s s1 p blk n v → Appends p blk s1 s' (n + 1) l → Appends p blk s s' n (v :: l)

/-- The bits chunks write, from `s->nblock = n` to `s->nblock = m`: `s->nblock` and
`block[n .. m)`. -/
def appW (p blk : Pointer) (n m : Nat) (b : BlockId) (k : Nat) : Prop :=
  (b = p.id ∧ 8 * (p.offset.toNat + 108) ≤ k ∧ k < 8 * (p.offset.toNat + 108) + 32) ∨
    (b = blk.id ∧ 8 * (blk.offset.toNat + n) ≤ k ∧ k < 8 * (blk.offset.toNat + m))

/-- What chunks leave: `s->nblock = n + l.length`, `block[n + j] = l[j]`, nothing else
changed. -/
theorem Appends.spec {p blk : Pointer} {s s' : GlobalState} {n : Nat} {l : List (BitVec 8)}
    (h : Appends p blk s s' n l) (hne : blk.id ≠ p.id)
    (hnb : Bits s p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 n)) :
    Frame s s' (appW p blk n (n + l.length)) ∧
      Bits s' p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 (n + l.length)) ∧
      ∀ j (hj : j < l.length), Bits s' blk.id (8 * (blk.offset.toNat + n + j)) 8 l[j] := by
  induction h with
  | nil s n =>
    exact ⟨Frame.refl _ _, by simpa using hnb, fun j hj => absurd hj (by simp)⟩
  | @cons s s1 s' n v l hA _ ih =>
    obtain ⟨sm, S1, S2⟩ := hA
    obtain ⟨hF, hN, hB⟩ := ih S2.same
    have hlen : (v :: l).length = l.length + 1 := rfl
    refine ⟨?_, ?_, ?_⟩
    · refine ((S1.frame.mono ?_).trans (S2.frame.mono ?_)).trans (hF.mono ?_)
      · rintro b k ⟨rfl, h1, h2⟩
        exact Or.inr ⟨rfl, by omega, by omega⟩
      · rintro b k ⟨rfl, h1, h2⟩
        exact Or.inl ⟨rfl, h1, h2⟩
      · rintro b k (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
        · exact Or.inl ⟨rfl, h1, h2⟩
        · exact Or.inr ⟨rfl, by omega, by omega⟩
    · rw [hlen, show n + (l.length + 1) = n + 1 + l.length by omega]
      exact hN
    · intro j hj
      cases j with
      | zero =>
        have h1 := S2.keep S1.same (Or.inl hne)
        refine hF.bits (by simpa using h1) ?_
        rintro k h1 h2 (⟨hb, -, -⟩ | ⟨-, h3, -⟩)
        · exact hne hb
        · omega
      | succ j =>
        have := hB j (by simp at hj; omega)
        rw [show blk.offset.toNat + (n + 1) + j = blk.offset.toNat + n + (j + 1) by omega] at this
        simpa using this

end Bzip2LeanMLIR.Fn.add_pair_to_block

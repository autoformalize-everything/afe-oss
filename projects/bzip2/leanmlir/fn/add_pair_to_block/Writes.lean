import add_pair_to_block.Steps

/-!
# `add_pair_to_block`: the nodes that write the block

Nodes 3 to 8 of `fn` (`Program.lean`): `s->inUse[s->state_in_ch] = True` and the `switch`
(`bzlib.c:223-224`), then the cases (`bzlib.c:225-245`). Each case is a number of chunks
`s->block[s->nblock] = ch; s->nblock++`, which clang emits as the same five operations (load
`s->block`, load `s->nblock`, store the byte, load `s->nblock`, store it plus one): `chunk` runs
one, for any code after it, and gives `Appended`. The default case is cut into nodes 7 and 8
inside its fourth chunk.

`Ctx s p blk x n k` is what a chunk needs: `s->block` holds `x`, which `intToPtr` decodes to
`blk`, a pointer into another block than the `EState`'s, `s->nblock = n`, and the bytes
`block[n .. n + k)` lie inside the block's object.
-/

namespace Bzip2LeanMLIR.Fn.add_pair_to_block

open LeanMLIR Bzip2LeanMLIR.CFG

/-- What the nodes that write the block need, with `s->nblock = n` and room for `k` more bytes:
the `EState` at `p` (its first 652 bytes inside the 64-bit offsets), `s->block`'s 8 bytes holding
`x`, which `intToPtr` decodes to `blk` (in another block than the `EState`'s, at an offset below
`2 ^ 40`), `s->nblock = n`, the bytes `block[n], ..., block[n + k - 1]` inside the block's object,
and `n + k < 2 ^ 31`, so that `s->nblock++` does not overflow. -/
structure Ctx (s : GlobalState) (p blk : Pointer) (x : BitVec 64) (n k : Nat) : Prop where
  h64 : p.offset.toNat + 652 ≤ 2 ^ 64
  bp : Bits s p.id (8 * (p.offset.toNat + 64)) 64 x
  hx : SLLVM.intToPtr (PoisonOr.value x) = PoisonOr.value blk
  bo : blk.offset.toNat < 2 ^ 40
  ne : blk.id ≠ p.id
  nb : Bits s p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 n)
  room : ∀ j < k, ∃ u, Bits s blk.id (8 * (blk.offset.toNat + n + j)) 8 u
  ovf : n + k < 2 ^ 31

/-- `s'` is `s` after `s->block[s->nblock] = v; s->nblock++`, with `s->nblock = n`. -/
def Appended (s s' : GlobalState) (p blk : Pointer) (n : Nat) (v : BitVec 8) : Prop :=
  ∃ s1, Stored s s1 blk.id (8 * (blk.offset.toNat + n)) 8 v ∧
    Stored s1 s' p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 (n + 1))

/-- A store of `block[n]` keeps `Ctx`. -/
theorem Ctx.keep_blk {s s1 : GlobalState} {p blk : Pointer} {x : BitVec 64} {n k : Nat}
    {v : BitVec 8} (hC : Ctx s p blk x n k)
    (hS : Stored s s1 blk.id (8 * (blk.offset.toNat + n)) 8 v) : Ctx s1 p blk x n k := by
  refine ⟨hC.h64, hS.keep hC.bp (Or.inl (Ne.symm hC.ne)), hC.hx, hC.bo, hC.ne,
    hS.keep hC.nb (Or.inl (Ne.symm hC.ne)), fun j hj => ?_, hC.ovf⟩
  by_cases h0 : j = 0
  · subst h0
    exact ⟨v, by simpa using hS.same⟩
  · obtain ⟨u, hu⟩ := hC.room j hj
    exact ⟨u, hS.keep hu (Or.inr (Or.inr (by omega)))⟩

/-- `s->nblock = n + 1` moves `Ctx` on by one byte. -/
theorem Ctx.bump {s s1 : GlobalState} {p blk : Pointer} {x : BitVec 64} {n k : Nat}
    (hC : Ctx s p blk x n (k + 1))
    (hS : Stored s s1 p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 (n + 1))) :
    Ctx s1 p blk x (n + 1) k := by
  refine ⟨hC.h64, hS.keep hC.bp (Or.inr (Or.inl (by omega))), hC.hx, hC.bo, hC.ne, hS.same,
    fun j hj => ?_, by have := hC.ovf; omega⟩
  obtain ⟨u, hu⟩ := hC.room (j + 1) (by omega)
  refine ⟨u, ?_⟩
  rw [show blk.offset.toNat + (n + 1) + j = blk.offset.toNat + n + (j + 1) by omega]
  exact hS.keep hu (Or.inl hC.ne)

/-- A store of one byte of `s->inUse` keeps `Ctx`. -/
theorem Ctx.keep_inUse {s s1 : GlobalState} {p blk : Pointer} {x : BitVec 64} {n k : Nat}
    {off : Nat} {v : BitVec 8} (hC : Ctx s p blk x n k) (hS : Stored s s1 p.id off 8 v)
    (hoff : 8 * (p.offset.toNat + 128) ≤ off) : Ctx s1 p blk x n k :=
  ⟨hC.h64, hS.keep hC.bp (Or.inr (Or.inl (by omega))), hC.hx, hC.bo, hC.ne,
    hS.keep hC.nb (Or.inr (Or.inl (by omega))),
    fun j hj => (hC.room j hj).imp fun _ hu => hS.keep hu (Or.inl hC.ne), hC.ovf⟩

/-- The byte offset of `block[n]`: the block pointer's offset plus `n` sign-extended. -/
theorem off_blk (o : BitVec 64) (n : Nat) (ho : o.toNat < 2 ^ 40) (hn : n < 2 ^ 31) :
    (o + BitVec.signExtend 64 (BitVec.ofNat 32 n)).toNat = o.toNat + n := by
  rw [BitVec.toNat_add, toNat_sext64 n hn, Nat.mod_eq_of_lt (by omega)]

/-- One chunk `s->block[s->nblock] = v; s->nblock++` (`bzlib.c:226`), in the form clang emits it
in every case, followed by any code `K`: no UB, and the memory is `Appended`. -/
theorem chunk {s : GlobalState} {p blk : Pointer} {x : BitVec 64} {n k : Nat}
    (hC : Ctx s p blk x n (k + 1)) (v : BitVec 8) :
    ∃ s', Appended s s' p blk n v ∧ Ctx s' p blk x (n + 1) k ∧
      ∀ {β : Type} (K : Unit × GlobalState → PoisonOr β),
      ((liftM (SLLVM.load (PoisonOr.value { id := p.id, offset := p.offset + BitVec.ofInt 64 64 })
          64) : EffectM (LLVM.IntW 64)) s >>= fun x =>
        (liftM (SLLVM.load (PoisonOr.value
          { id := p.id, offset := p.offset + BitVec.ofInt 64 108 }) 32) :
            EffectM (LLVM.IntW 32)) x.2 >>= fun x_1 =>
        (liftM (SLLVM.store (SLLVM.ptradd (SLLVM.intToPtr x.1)
          (x_1.1 >>= fun x' => PoisonOr.value (BitVec.signExtend 64 x'))) (PoisonOr.value v)) :
            EffectM Unit) x_1.2 >>= fun x =>
        (liftM (SLLVM.load (PoisonOr.value
          { id := p.id, offset := p.offset + BitVec.ofInt 64 108 }) 32) :
            EffectM (LLVM.IntW 32)) x.2 >>= fun x =>
        (liftM (SLLVM.store (PoisonOr.value
          { id := p.id, offset := p.offset + BitVec.ofInt 64 108 })
          (x.1 >>= fun x' => if x'.saddOverflow (BitVec.ofInt 32 1) = true then PoisonOr.poison
            else PoisonOr.value (x' + BitVec.ofInt 32 1))) : EffectM Unit) x.2 >>= K) =
      K ((), s') := by
  have h64 := hC.h64
  have hov := hC.ovf
  obtain ⟨u, hu⟩ := hC.room 0 (by omega)
  rw [Nat.add_zero] at hu
  obtain ⟨s1, e1, S1⟩ := store_at s blk.id (blk.offset + BitVec.signExtend 64 (BitVec.ofNat 32 n))
    (blk.offset.toNat + n) 8 v u (off_blk _ _ hC.bo (by omega)) hu
  have hnb1 : Bits s1 p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 n) :=
    S1.keep hC.nb (Or.inl (Ne.symm hC.ne))
  obtain ⟨s2, e2, S2⟩ := store_at s1 p.id (p.offset + BitVec.ofInt 64 108)
    (p.offset.toNat + 108) 32 (BitVec.ofNat 32 (n + 1)) (BitVec.ofNat 32 n)
    (off_field _ _ _ toNat_ofInt64_108 (by omega)) hnb1
  refine ⟨s2, ⟨s1, S1, S2⟩, Ctx.bump (Ctx.keep_blk hC S1) S2, ?_⟩
  intro β K
  rw [load_at s p.id _ _ 64 x (off_field _ _ _ toNat_ofInt64_64 (by omega)) hC.bp]
  simp only [PoisonOr.value_bind]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_108 (by omega)) hC.nb]
  simp only [PoisonOr.value_bind, hC.hx, ptradd_value]
  rw [e1]
  simp only [PoisonOr.value_bind]
  rw [load_at s1 p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_108 (by omega)) hnb1]
  simp only [PoisonOr.value_bind, saddOverflow_one n (by omega), add_one32, Bool.false_eq_true,
    ite_false]
  rw [e2]
  simp only [PoisonOr.value_bind]

/-- The first half of a chunk, `s->block[s->nblock] = v` (the end of node 7). -/
theorem chunk_first {s : GlobalState} {p blk : Pointer} {x : BitVec 64} {n k : Nat}
    (hC : Ctx s p blk x n (k + 1)) (v : BitVec 8) :
    ∃ s', Stored s s' blk.id (8 * (blk.offset.toNat + n)) 8 v ∧ Ctx s' p blk x n (k + 1) ∧
      ∀ {β : Type} (K : Unit × GlobalState → PoisonOr β),
      ((liftM (SLLVM.load (PoisonOr.value { id := p.id, offset := p.offset + BitVec.ofInt 64 64 })
          64) : EffectM (LLVM.IntW 64)) s >>= fun x =>
        (liftM (SLLVM.load (PoisonOr.value
          { id := p.id, offset := p.offset + BitVec.ofInt 64 108 }) 32) :
            EffectM (LLVM.IntW 32)) x.2 >>= fun x_1 =>
        (liftM (SLLVM.store (SLLVM.ptradd (SLLVM.intToPtr x.1)
          (x_1.1 >>= fun x' => PoisonOr.value (BitVec.signExtend 64 x'))) (PoisonOr.value v)) :
            EffectM Unit) x_1.2 >>= K) =
      K ((), s') := by
  have h64 := hC.h64
  have hov := hC.ovf
  obtain ⟨u, hu⟩ := hC.room 0 (by omega)
  rw [Nat.add_zero] at hu
  obtain ⟨s1, e1, S1⟩ := store_at s blk.id (blk.offset + BitVec.signExtend 64 (BitVec.ofNat 32 n))
    (blk.offset.toNat + n) 8 v u (off_blk _ _ hC.bo (by omega)) hu
  refine ⟨s1, S1, Ctx.keep_blk hC S1, ?_⟩
  intro β K
  rw [load_at s p.id _ _ 64 x (off_field _ _ _ toNat_ofInt64_64 (by omega)) hC.bp]
  simp only [PoisonOr.value_bind]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_108 (by omega)) hC.nb]
  simp only [PoisonOr.value_bind, hC.hx, ptradd_value]
  rw [e1]
  simp only [PoisonOr.value_bind]

/-- The second half of a chunk, `s->nblock++` (the start of node 8). -/
theorem chunk_second {s : GlobalState} {p : Pointer} {n : Nat}
    (hnb : Bits s p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 n))
    (h64 : p.offset.toNat + 652 ≤ 2 ^ 64) (hn : n + 1 < 2 ^ 31) :
    ∃ s', Stored s s' p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 (n + 1)) ∧
      ∀ {β : Type} (K : Unit × GlobalState → PoisonOr β),
      ((liftM (SLLVM.load (PoisonOr.value
          { id := p.id, offset := p.offset + BitVec.ofInt 64 108 }) 32) :
            EffectM (LLVM.IntW 32)) s >>= fun x =>
        (liftM (SLLVM.store (PoisonOr.value
          { id := p.id, offset := p.offset + BitVec.ofInt 64 108 })
          (x.1 >>= fun x' => if x'.saddOverflow (BitVec.ofInt 32 1) = true then PoisonOr.poison
            else PoisonOr.value (x' + BitVec.ofInt 32 1))) : EffectM Unit) x.2 >>= K) =
      K ((), s') := by
  obtain ⟨s1, e1, S1⟩ := store_at s p.id (p.offset + BitVec.ofInt 64 108)
    (p.offset.toNat + 108) 32 (BitVec.ofNat 32 (n + 1)) (BitVec.ofNat 32 n)
    (off_field _ _ _ toNat_ofInt64_108 (by omega)) hnb
  refine ⟨s1, S1, ?_⟩
  intro β K
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_108 (by omega)) hnb]
  simp only [PoisonOr.value_bind, saddOverflow_one n hn, add_one32, Bool.false_eq_true,
    ite_false]
  rw [e1]
  simp only [PoisonOr.value_bind]

/-- The node `switch (s->state_in_len)` (`bzlib.c:224`) goes to: `bb31`, `bb41` and `bb60` for
cases 1, 2 and 3, `bb88` (node 7) otherwise. -/
def caseNode (len : Nat) : Nat :=
  if len = 1 then 4 else if len = 2 then 5 else if len = 3 then 6 else 7

theorem eq_ofInt32_1 (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x = BitVec.ofInt 32 1) = (x = 1) := by
  have h : (BitVec.ofInt 32 1).toNat = 1 := by decide
  apply propext; constructor
  · intro e; have := congrArg BitVec.toNat e; rw [h, BitVec.toNat_ofNat] at this; omega
  · intro e; subst e; decide

theorem eq_ofInt32_2 (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x = BitVec.ofInt 32 2) = (x = 2) := by
  have h : (BitVec.ofInt 32 2).toNat = 2 := by decide
  apply propext; constructor
  · intro e; have := congrArg BitVec.toNat e; rw [h, BitVec.toNat_ofNat] at this; omega
  · intro e; subst e; decide

theorem eq_ofInt32_3 (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x = BitVec.ofInt 32 3) = (x = 3) := by
  have h : (BitVec.ofInt 32 3).toNat = 3 := by decide
  apply propext; constructor
  · intro e; have := congrArg BitVec.toNat e; rw [h, BitVec.toNat_ofNat] at this; omega
  · intro e; subst e; decide

section
variable (env : Env)

/-- `bb23`: `s->inUse[s->state_in_ch] = True` (`bzlib.c:223`; `True` is 1,
`bzlib_private.h:49`), then `switch (s->state_in_len)`. -/
theorem step3 (st : St) (s : GlobalState) (p : Pointer) (c : UInt8) (len : Nat) (u : BitVec 8)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)) (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hch : Bits s p.id (8 * (p.offset.toNat + 92)) 32 (BitVec.ofNat 32 c.toNat))
    (hu : Bits s p.id (8 * (p.offset.toNat + 128 + c.toNat)) 8 u)
    (hlen : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (hl : len < 2 ^ 31) :
    ∃ s', (fn.step env 3 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (caseNode len, st), s') ∧
      Stored s s' p.id (8 * (p.offset.toNat + 128 + c.toNat)) 8 1#8 := by
  have h1 : BitVec.ofInt 8 1 = 1#8 := by decide
  have hc := c.toNat_lt
  have ho : (p.offset + BitVec.ofInt 64 128 +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 c.toNat)).toNat = p.offset.toNat + 128 + c.toNat := by
    rw [BitVec.toNat_add, off_field _ _ _ toNat_ofInt64_128 (by omega), BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s', e, hS⟩ := store_at s p.id _ _ 8 1#8 u ho hu
  refine ⟨s', ?_, hS⟩
  rw [Fn.step_code env fn nodes3]
  simp only [pick_cons, pick_nil]
  rw [h0]
  simp only [node3, op]; apb_denote
  simp only [ptradd_value]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_92 (by omega)) hch]
  simp only [PoisonOr.value_bind, ptradd_value, h1]
  rw [e]
  simp only [PoisonOr.value_bind]
  rw [load_at s' p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_96 (by omega))
    (hS.keep hlen (Or.inr (Or.inl (by omega))))]
  simp only [PoisonOr.value_bind, eq_ofInt32_1 len hl, eq_ofInt32_2 len hl, eq_ofInt32_3 len hl]
  unfold caseNode
  split_ifs <;>
    simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, EffectM.pure_eq,
      PoisonOr.value_bind] <;> rfl

/-- `bb31`, `case 1` (`bzlib.c:225-227`): one chunk, then `bb144`. -/
theorem step4 (st : St) (s : GlobalState) (p blk : Pointer) (x : BitVec 64) (n k : Nat)
    (v : BitVec 8) (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h2 : st 2 = (PoisonOr.value v : LLVM.IntW 8)) (hC : Ctx s p blk x n (k + 1)) :
    ∃ s', (fn.step env 4 st : StateT GlobalState PoisonOr _) s = .value (.inl (9, st), s') ∧
      Appended s s' p blk n v := by
  obtain ⟨s', hA, -, e⟩ := chunk hC v
  refine ⟨s', ?_, hA⟩
  rw [Fn.step_code env fn nodes4]
  simp only [pick_cons, pick_nil]
  rw [h0, h2]
  simp only [node4, op]; apb_denote
  simp only [ptradd_value]
  rw [e]
  simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq]
  rfl

/-- `bb41`, `case 2` (`bzlib.c:228-231`): two chunks, then `bb144`. -/
theorem step5 (st : St) (s : GlobalState) (p blk : Pointer) (x : BitVec 64) (n k : Nat)
    (v : BitVec 8) (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h2 : st 2 = (PoisonOr.value v : LLVM.IntW 8)) (hC : Ctx s p blk x n (k + 2)) :
    ∃ s', (fn.step env 5 st : StateT GlobalState PoisonOr _) s = .value (.inl (9, st), s') ∧
      ∃ s1, Appended s s1 p blk n v ∧ Appended s1 s' p blk (n + 1) v := by
  obtain ⟨s1, hA1, hC1, e1⟩ := chunk hC v
  obtain ⟨s2, hA2, -, e2⟩ := chunk hC1 v
  refine ⟨s2, ?_, s1, hA1, hA2⟩
  rw [Fn.step_code env fn nodes5]
  simp only [pick_cons, pick_nil]
  rw [h0, h2]
  simp only [node5, op]; apb_denote
  simp only [ptradd_value]
  rw [e1]; dsimp only
  rw [e2]
  simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq]
  rfl

set_option maxRecDepth 100000 in
/-- `bb60`, `case 3` (`bzlib.c:232-236`): three chunks, then `bb144`. -/
theorem step6 (st : St) (s : GlobalState) (p blk : Pointer) (x : BitVec 64) (n k : Nat)
    (v : BitVec 8) (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h2 : st 2 = (PoisonOr.value v : LLVM.IntW 8)) (hC : Ctx s p blk x n (k + 3)) :
    ∃ s', (fn.step env 6 st : StateT GlobalState PoisonOr _) s = .value (.inl (9, st), s') ∧
      ∃ s1 s2, Appended s s1 p blk n v ∧ Appended s1 s2 p blk (n + 1) v ∧
        Appended s2 s' p blk (n + 2) v := by
  obtain ⟨s1, hA1, hC1, e1⟩ := chunk hC v
  obtain ⟨s2, hA2, hC2, e2⟩ := chunk hC1 v
  obtain ⟨s3, hA3, -, e3⟩ := chunk hC2 v
  refine ⟨s3, ?_, s1, s2, hA1, hA2, hA3⟩
  rw [Fn.step_code env fn nodes6]
  simp only [pick_cons, pick_nil]
  rw [h0, h2]
  simp only [node6, op]; apb_denote
  simp only [ptradd_value]
  rw [e1]; dsimp only
  rw [e2]; dsimp only
  rw [e3]
  simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq]
  rfl

set_option maxRecDepth 100000 in
/-- `bb88`, the default case (`bzlib.c:237-245`), first part: `s->inUse[s->state_in_len-4] = True`,
three chunks and the byte of the fourth; on to node 8 with `&s->nblock` in slot 3. -/
theorem step7 (st : St) (s : GlobalState) (p blk : Pointer) (x : BitVec 64) (n k len : Nat)
    (v u : BitVec 8) (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h2 : st 2 = (PoisonOr.value v : LLVM.IntW 8))
    (hlen : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (h4 : 4 ≤ len) (hl : len < 2 ^ 31) (h256 : len - 4 < 256)
    (hu : Bits s p.id (8 * (p.offset.toNat + 128 + (len - 4))) 8 u)
    (hC : Ctx s p blk x n (k + 4)) :
    ∃ s', (fn.step env 7 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (8, Function.update st 3 (PoisonOr.value
        { id := p.id, offset := p.offset + BitVec.ofInt 64 108 } : SLLVM.Ptr)), s') ∧
      ∃ s0 s1 s2 s3, Stored s s0 p.id (8 * (p.offset.toNat + 128 + (len - 4))) 8 1#8 ∧
        Appended s0 s1 p blk n v ∧ Appended s1 s2 p blk (n + 1) v ∧
        Appended s2 s3 p blk (n + 2) v ∧
        Stored s3 s' blk.id (8 * (blk.offset.toNat + (n + 3))) 8 v ∧
        Ctx s' p blk x (n + 3) (k + 1) := by
  have h64 := hC.h64
  have h1 : BitVec.ofInt 8 1 = 1#8 := by decide
  have ho : (p.offset + BitVec.ofInt 64 128 +
      BitVec.signExtend 64 (BitVec.ofNat 32 (len - 4))).toNat =
      p.offset.toNat + 128 + (len - 4) := by
    rw [BitVec.toNat_add, off_field _ _ _ toNat_ofInt64_128 (by omega),
      toNat_sext64 _ (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s0, e0, S0⟩ := store_at s p.id _ _ 8 1#8 u ho hu
  have hC0 := hC.keep_inUse S0 (by omega)
  obtain ⟨s1, hA1, hC1, e1⟩ := chunk hC0 v
  obtain ⟨s2, hA2, hC2, e2⟩ := chunk hC1 v
  obtain ⟨s3, hA3, hC3, e3⟩ := chunk hC2 v
  obtain ⟨s4, S4, hC4, e4⟩ := chunk_first hC3 v
  refine ⟨s4, ?_, s0, s1, s2, s3, S0, hA1, hA2, hA3, S4, hC4⟩
  rw [Fn.step_code env fn nodes7]
  simp only [pick_cons, pick_nil]
  rw [h0, h2]
  simp only [node7, op]; apb_denote
  simp only [ptradd_value]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_96 (by omega)) hlen]
  simp only [PoisonOr.value_bind, ssubOverflow_four len h4 hl, sub_four32 len h4,
    Bool.false_eq_true, ite_false, ptradd_value, h1]
  rw [e0]; simp only [PoisonOr.value_bind]
  rw [e1]; dsimp only
  rw [e2]; dsimp only
  rw [e3]; dsimp only
  rw [e4]
  simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil, EffectM.pure_eq]
  rfl

/-- `bb88`, second part: the end of the fourth chunk (`s->nblock++`), then the byte
`(UChar)(s->state_in_len-4)` (`bzlib.c:243-244`), then `bb144`. -/
theorem step8 (st : St) (s : GlobalState) (p blk : Pointer) (x : BitVec 64) (n k len : Nat)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h3 : st 3 = (PoisonOr.value
      { id := p.id, offset := p.offset + BitVec.ofInt 64 108 } : SLLVM.Ptr))
    (hlen : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (h4 : 4 ≤ len) (hl : len < 2 ^ 31) (hC : Ctx s p blk x n (k + 2)) :
    ∃ s', (fn.step env 8 st : StateT GlobalState PoisonOr _) s = .value (.inl (9, st), s') ∧
      ∃ s1, Stored s s1 p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 (n + 1)) ∧
        Appended s1 s' p blk (n + 1) (BitVec.ofNat 8 (len - 4)) := by
  have h64 := hC.h64
  have hov := hC.ovf
  obtain ⟨s1, S1, e1⟩ := chunk_second hC.nb h64 (by omega)
  have hC1 := hC.bump S1
  obtain ⟨s2, hA2, -, e2⟩ := chunk hC1 (BitVec.ofNat 8 (len - 4))
  refine ⟨s2, ?_, s1, S1, hA2⟩
  rw [Fn.step_code env fn nodes8]
  simp only [pick_cons, pick_nil]
  rw [h3, h0]
  simp only [node8, op]; apb_denote
  simp only [ptradd_value]
  rw [e1]; dsimp only
  rw [load_at s1 p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_96 (by omega))
    (S1.keep hlen (Or.inr (Or.inl (by omega))))]
  simp only [PoisonOr.value_bind, ssubOverflow_four len h4 hl, sub_four32 len h4,
    Bool.false_eq_true, ite_false, truncate_ofNat8]
  rw [e2]
  simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq]
  rfl

end

end Bzip2LeanMLIR.Fn.add_pair_to_block

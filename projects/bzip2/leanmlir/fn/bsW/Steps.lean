import bsW.Basic
import bsW.Writer

/-!
# `bsW`: one step of each node of the imported program

Lemmas about `Fn.step` on `Bzip2LeanMLIR.Fn.bsW.fn` (`Program.lean`, imported from `ir.ll`,
`compress.c:71-78`): for each node, what one step does when the slots and the memory it reads hold
known values. The loop and the whole function (`Refines.lean`) are proved from these, never from
the nodes' code.

Slots 0 to 2 are the arguments `s` (the `EState*`, here `p`), `n` and `v`; no node writes a slot.
The nodes are the IR's basic blocks (`ir.ll`):
* 0 `bb`: on to `bb3`;
* 1 `bb3`: `s->bsLive >= 8` (`compress.c:60`), on to `bb6` or `bb26`;
* 2 `bb6`: `s->zbits[s->numZ] = (UChar)(s->bsBuff >> 24); s->numZ++; s->bsBuff <<= 8;
  s->bsLive -= 8;` (`compress.c:61-65`), back to `bb3`;
* 3 `bb26`: `s->bsBuff |= (v << (32 - s->bsLive - n)); s->bsLive += n;` (`compress.c:76-77`),
  on to node 4, `ret void`.

The `EState` fields are stated with `Bits` (`Mem.lean`): `Fields s p zb nz buff live` says the
fields `zbits`, `numZ`, `bsBuff` and `bsLive` of the `EState` at `p` hold the pointer `zb`, the
`Int32` `nz`, the bits `buff` and the `Int32` `live`.
-/

namespace Bzip2LeanMLIR.Fn.bsW

open LeanMLIR Bzip2LeanMLIR.CFG

-- Lean v4.36.0's `omega` exceeds the default depth (512) on facts like
-- `k < 8 * (o + 640) + 32 → k < 8 * (o + 648)`, with the struct offsets of `bsBuff`/`bsLive`.
set_option maxRecDepth 4000

/-- The slots of `fn`. -/
abbrev St := State fn.tys

theorem nodes0 : fn.nodes[0]? = some (.code [] [] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some (.code [0] [] node1) := rfl
theorem nodes2 : fn.nodes[2]? = some (.code [0] [] node2) := rfl
theorem nodes3 : fn.nodes[3]? = some (.code [0, 1, 2] [] node3) := rfl
theorem nodes4 : fn.nodes[4]? = some .ret := rfl

/-- The fields of the `EState` at `p` that `bsW` uses (`ir.ll`: fields 11, 19, 24 and 25 of
`%struct.EState`; `bzlib_private.h:219`, `232`, `241`, `242`): `zbits` (byte 80) holds the
pointer `zb`, `numZ` (byte 116) the `Int32` `nz`, `bsBuff` (byte 640) the bits `buff`, and
`bsLive` (byte 644) the `Int32` `live`. -/
structure Fields (s : GlobalState) (p zb : Pointer) (nz : Nat) (buff : BitVec 32) (live : Nat) :
    Prop where
  zbits : Bits s p.id (8 * (p.offset.toNat + 80)) 64 (ptrBits zb)
  numZ : Bits s p.id (8 * (p.offset.toNat + 116)) 32 (BitVec.ofNat 32 nz)
  bsBuff : Bits s p.id (8 * (p.offset.toNat + 640)) 32 buff
  bsLive : Bits s p.id (8 * (p.offset.toNat + 644)) 32 (BitVec.ofNat 32 live)

/-- The bits `bsW` may change when it moves `k` bytes to `zbits` from `zbits[nz]` on: those bytes
and the fields `numZ`, `bsBuff` and `bsLive`. -/
def Written (p zb : Pointer) (nz k : Nat) (b : BlockId) (i : Nat) : Prop :=
  (b = zb.id ∧ 8 * (zb.offset.toNat + nz) ≤ i ∧ i < 8 * (zb.offset.toNat + nz + k)) ∨
  (b = p.id ∧ 8 * (p.offset.toNat + 116) ≤ i ∧ i < 8 * (p.offset.toNat + 120)) ∨
  (b = p.id ∧ 8 * (p.offset.toNat + 640) ≤ i ∧ i < 8 * (p.offset.toNat + 648))

theorem topByte_toBitVec (buff : BitVec 32) :
    (topByte buff).toBitVec = BitVec.truncate 8 (buff >>> BitVec.ofInt 32 24) := by
  rw [trunc_top]
  apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, topByte_toNat, BitVec.toNat_ofNat]
  have := buff.isLt
  omega

/-! ### One step of each node -/

section
variable (env : Env)

/-- `bb`: on to `bb3`. -/
theorem step0 (st : St) (s : GlobalState) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s = .value (.inl (1, st), s) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_nil]
  simp only [node0, op]; bsw_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb3` with `s->bsLive >= 8`: on to `bb6`. -/
theorem step1_ge (st : St) (s : GlobalState) (p : Pointer) (live : Nat)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)) (hp : p.offset.toNat + 648 ≤ 2 ^ 64)
    (hL : Bits s p.id (8 * (p.offset.toNat + 644)) 32 (BitVec.ofNat 32 live))
    (hl : live < 2 ^ 31) (h8 : 8 ≤ live) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s = .value (.inl (2, st), s) := by
  have lL := load_at s p.id (p.offset + BitVec.ofInt 64 644) _ 32 _ (off644 p.offset hp) hL
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h0]
  simp only [node1, op]; bsw_denote
  simp only [ptradd_val, lL, PoisonOr.value_bind, sle8 live hl, h8, decide_true, ite_true,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb3` with `s->bsLive < 8`: on to `bb26`. -/
theorem step1_lt (st : St) (s : GlobalState) (p : Pointer) (live : Nat)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)) (hp : p.offset.toNat + 648 ≤ 2 ^ 64)
    (hL : Bits s p.id (8 * (p.offset.toNat + 644)) 32 (BitVec.ofNat 32 live))
    (h8 : live < 8) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s = .value (.inl (3, st), s) := by
  have lL := load_at s p.id (p.offset + BitVec.ofInt 64 644) _ 32 _ (off644 p.offset hp) hL
  have h8' : ¬ 8 ≤ live := by omega
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h0]
  simp only [node1, op]; bsw_denote
  simp only [ptradd_val, lL, PoisonOr.value_bind, sle8 live (by omega), h8', decide_false,
    Bool.false_eq_true, ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
  rfl

/-- `bb6`, one pass of `bsNEEDW` (`compress.c:61-65`): `zbits[nz]` becomes the top byte of
`bsBuff`, `numZ` becomes `nz + 1`, `bsBuff` is shifted left by 8 and `bsLive` loses 8; nothing
else changes. -/
theorem step2 (st : St) (s : GlobalState) (p zb : Pointer) (nz : Nat) (buff : BitVec 32)
    (live : Nat) (u : BitVec 8)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)) (hp : p.offset.toNat + 648 ≤ 2 ^ 64)
    (hzb : zb.id.id < 2 ^ 24) (hzo : zb.offset.toNat < 2 ^ 40)
    (hF : Fields s p zb nz buff live) (hnz : nz + 1 < 2 ^ 31) (h8 : 8 ≤ live)
    (hl : live < 2 ^ 31)
    (hu : Bits s zb.id (8 * (zb.offset.toNat + nz)) 8 u)
    (d80 : Disj zb.id (8 * (zb.offset.toNat + nz)) (8 * (zb.offset.toNat + nz) + 8)
      p.id (8 * (p.offset.toNat + 80)) (8 * (p.offset.toNat + 88)))
    (d116 : Disj zb.id (8 * (zb.offset.toNat + nz)) (8 * (zb.offset.toNat + nz) + 8)
      p.id (8 * (p.offset.toNat + 116)) (8 * (p.offset.toNat + 120)))
    (d640 : Disj zb.id (8 * (zb.offset.toNat + nz)) (8 * (zb.offset.toNat + nz) + 8)
      p.id (8 * (p.offset.toNat + 640)) (8 * (p.offset.toNat + 648))) :
    ∃ s', (fn.step env 2 st : StateT GlobalState PoisonOr _) s = .value (.inl (1, st), s') ∧
      Fields s' p zb (nz + 1) (buff <<< (8 : Nat)) (live - 8) ∧
      Bits s' zb.id (8 * (zb.offset.toNat + nz)) 8 (topByte buff).toBitVec ∧
      (∀ (b : BlockId) (off w : Nat) (x : BitVec w), Bits s b off w x →
        Disj b off (off + w) zb.id (8 * (zb.offset.toNat + nz)) (8 * (zb.offset.toNat + nz) + 8) →
        Disj b off (off + w) p.id (8 * (p.offset.toNat + 116)) (8 * (p.offset.toNat + 120)) →
        Disj b off (off + w) p.id (8 * (p.offset.toNat + 640)) (8 * (p.offset.toNat + 648)) →
        Bits s' b off w x) ∧
      Frame s s' (Written p zb nz 1) := by
  obtain ⟨hZ, hN, hB, hL⟩ := hF
  have e80 := off80 p.offset hp
  have e116 := off116 p.offset hp
  have e640 := off640 p.offset hp
  have e644 := off644 p.offset hp
  have ez := off_sext zb.offset nz (by omega) (by omega)
  have lB := load_at s p.id _ _ 32 buff e640 hB
  have lZ := load_at s p.id _ _ 64 _ e80 hZ
  have lN := load_at s p.id _ _ 32 _ e116 hN
  -- `s->zbits[s->numZ] = (UChar)(s->bsBuff >> 24)`
  obtain ⟨s1, hs1, S1⟩ := store_at s zb.id
    (zb.offset + BitVec.signExtend 64 (BitVec.ofNat 32 nz)) _ 8
    (BitVec.truncate 8 (buff >>> BitVec.ofInt 32 24)) u ez hu
  have hZ1 := S1.keep hZ (d80.symm.mono le_rfl (by omega) le_rfl (by omega))
  have hN1 := S1.keep hN (d116.symm.mono le_rfl (by omega) le_rfl (by omega))
  have hB1 := S1.keep hB (d640.symm.mono le_rfl (by omega) le_rfl (by omega))
  have hL1 := S1.keep hL (d640.symm.mono (by omega) (by omega) le_rfl (by omega))
  -- `s->numZ++`
  have lN1 := load_at s1 p.id _ _ 32 _ e116 hN1
  obtain ⟨s2, hs2, S2⟩ := store_at s1 p.id (p.offset + BitVec.ofInt 64 116) _ 32
    (BitVec.ofNat 32 (nz + 1)) _ e116 hN1
  have hZ2 := S2.keep hZ1 (Disj.of_le (by omega))
  have hB2 := S2.keep hB1 (Disj.of_le (by omega))
  have hL2 := S2.keep hL1 (Disj.of_le (by omega))
  have hu2 := S2.keep S1.same (d116.mono le_rfl (by omega) le_rfl (by omega))
  -- `s->bsBuff <<= 8`
  have lB2 := load_at s2 p.id _ _ 32 _ e640 hB2
  obtain ⟨s3, hs3, S3⟩ := store_at s2 p.id (p.offset + BitVec.ofInt 64 640) _ 32
    (buff <<< (8 : Nat)) _ e640 hB2
  have hZ3 := S3.keep hZ2 (Disj.of_le (by omega))
  have hN3 := S3.keep S2.same (Disj.of_le (by omega))
  have hL3 := S3.keep hL2 (Disj.of_le (by omega))
  have hu3 := S3.keep hu2 (d640.mono le_rfl (by omega) le_rfl (by omega))
  -- `s->bsLive -= 8`
  have lL3 := load_at s3 p.id _ _ 32 _ e644 hL3
  obtain ⟨s4, hs4, S4⟩ := store_at s3 p.id (p.offset + BitVec.ofInt 64 644) _ 32
    (BitVec.ofNat 32 (live - 8)) _ e644 hL3
  refine ⟨s4, ?_, ⟨S4.keep hZ3 (Disj.of_le (by omega)), S4.keep hN3 (Disj.of_le (by omega)),
    S4.keep S3.same (Disj.of_le (by omega)), S4.same⟩, ?_, ?_, ?_⟩
  · rw [Fn.step_code env fn nodes2]
    simp only [pick_cons, pick_nil]
    rw [h0]
    simp only [node2, op]; bsw_denote
    simp only [ptradd_val, lB, lZ, lN, PoisonOr.value_bind, intToPtr_ptrBits zb hzb hzo,
      shift24_ok, ite_false, hs1, lN1, saddOverflow_one hnz, add_one32, Bool.false_eq_true, hs2,
      lB2, shift8_ok, shl8, hs3, lL3, ssubOverflow_eight h8 hl, sub_eight32 live h8, hs4,
      hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
    rfl
  · rw [topByte_toBitVec]
    exact S4.keep hu3 (d640.mono le_rfl (by omega) (by omega) (by omega))
  · intro b off w x hx da db dc
    exact S4.keep (S3.keep (S2.keep (S1.keep hx da) db) (dc.mono le_rfl le_rfl le_rfl
      (by omega))) (dc.mono le_rfl le_rfl (by omega) (by omega))
  · have F1 := (Frame.refl s (Written p zb nz 1)).store S1 (fun k h1 h2 => by
      unfold Written; exact Or.inl ⟨rfl, h1, by omega⟩)
    have F2 := F1.store S2 (fun k h1 h2 => by
      unfold Written; exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩))
    have F3 := F2.store S3 (fun k h1 h2 => by
      unfold Written; exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
    exact F3.store S4 (fun k h1 h2 => by
      unfold Written; exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))

/-- `bb26` (`compress.c:76-77`), with `bsLive = r < 8` after the loop: `bsBuff` becomes
`bsBuff | v << (32 - r - n)` and `bsLive` becomes `r + n`; nothing else changes. -/
theorem step3 (st : St) (s : GlobalState) (p : Pointer) (n : Nat) (v buff : BitVec 32) (r : Nat)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h1 : st 1 = (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32))
    (h2 : st 2 = (PoisonOr.value v : LLVM.IntW 32)) (hp : p.offset.toNat + 648 ≤ 2 ^ 64)
    (hB : Bits s p.id (8 * (p.offset.toNat + 640)) 32 buff)
    (hL : Bits s p.id (8 * (p.offset.toNat + 644)) 32 (BitVec.ofNat 32 r))
    (hr : r < 8) (hrn1 : 1 ≤ r + n) (hrn : r + n ≤ 32) :
    ∃ s', (fn.step env 3 st : StateT GlobalState PoisonOr _) s = .value (.inl (4, st), s') ∧
      Bits s' p.id (8 * (p.offset.toNat + 640)) 32 (buff ||| v <<< (32 - r - n)) ∧
      Bits s' p.id (8 * (p.offset.toNat + 644)) 32 (BitVec.ofNat 32 (r + n)) ∧
      (∀ (b : BlockId) (off w : Nat) (x : BitVec w), Bits s b off w x →
        Disj b off (off + w) p.id (8 * (p.offset.toNat + 640)) (8 * (p.offset.toNat + 648)) →
        Bits s' b off w x) ∧
      Frame s s' (fun b i => b = p.id ∧ 8 * (p.offset.toNat + 640) ≤ i ∧
        i < 8 * (p.offset.toNat + 648)) := by
  have e640 := off640 p.offset hp
  have e644 := off644 p.offset hp
  have lL := load_at s p.id _ _ 32 _ e644 hL
  have lB := load_at s p.id _ _ 32 _ e640 hB
  obtain ⟨s1, hs1, S1⟩ := store_at s p.id (p.offset + BitVec.ofInt 64 640) _ 32
    (buff ||| v <<< (32 - r - n)) buff e640 hB
  have hL1 := S1.keep hL (Disj.of_le (by omega))
  have lL1 := load_at s1 p.id _ _ 32 _ e644 hL1
  obtain ⟨s2, hs2, S2⟩ := store_at s1 p.id (p.offset + BitVec.ofInt 64 644) _ 32
    (BitVec.ofNat 32 (r + n)) _ e644 hL1
  refine ⟨s2, ?_, S2.keep S1.same (Disj.of_le (by omega)), S2.same, ?_, ?_⟩
  · rw [Fn.step_code env fn nodes3]
    simp only [pick_cons, pick_nil]
    rw [h0, h1, h2]
    simp only [node3, op]; bsw_denote
    simp only [ptradd_val, lL, lB, PoisonOr.value_bind, ssubOverflow_32 hr, sub_32 r (by omega),
      Bool.false_eq_true, ite_false, ssubOverflow_n (a := 32 - r) (n := n) (by omega) (by omega),
      sub_n (32 - r) n (by omega) (by omega), shift_ok (t := 32 - r - n) (by omega),
      shl_nat v (32 - r - n) (by omega), hs1, lL1,
      saddOverflow_n (r := r) (n := n) (by omega) (by omega), add_n32, hs2,
      hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil]
    rfl
  · intro b off w x hx d
    exact S2.keep (S1.keep hx (d.mono le_rfl le_rfl le_rfl (by omega)))
      (d.mono le_rfl le_rfl (by omega) le_rfl)
  · have F1 := (Frame.refl s (fun b i => b = p.id ∧ 8 * (p.offset.toNat + 640) ≤ i ∧
        i < 8 * (p.offset.toNat + 648))).store S1 (fun k h1 h2 => ⟨rfl, by omega, by omega⟩)
    exact F1.store S2 (fun k h1 h2 => ⟨rfl, by omega, by omega⟩)

/-- Node 4: `ret void`. -/
theorem step4 (st : St) (s : GlobalState) :
    (fn.step env 4 st : StateT GlobalState PoisonOr _) s = .value (.inr .nil, s) := by
  rw [Fn.step_ret env fn nodes4]
  rfl

end

/-! ### Runs: `Steps` -/

variable (X : Env)

/-- From node `pc` with slots `st` and memory `s`, the function reaches node `pc'` with slots
`st'` and memory `s'`, with no UB on the way: some fuel `n` turns every run from the first into the
same run from the second. -/
def Steps (pc : Nat) (st : St) (s : GlobalState) (pc' : Nat) (st' : St) (s' : GlobalState) :
    Prop :=
  ∃ n, ∀ k, (fn.runFuel (env X) (n + k) pc st : StateT GlobalState PoisonOr _) s =
    (fn.runFuel (env X) k pc' st' : StateT GlobalState PoisonOr _) s'

variable {X}

theorem Steps.refl (pc : Nat) (st : St) (s : GlobalState) : Steps X pc st s pc st s :=
  ⟨0, fun k => by rw [Nat.zero_add]⟩

theorem Steps.trans {pc1 pc2 pc3 : Nat} {st1 st2 st3 : St} {s1 s2 s3 : GlobalState}
    (h1 : Steps X pc1 st1 s1 pc2 st2 s2) (h2 : Steps X pc2 st2 s2 pc3 st3 s3) :
    Steps X pc1 st1 s1 pc3 st3 s3 := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  exact ⟨n1 + n2, fun k => by rw [Nat.add_assoc, h1, h2]⟩

/-- One node that goes on to another. -/
theorem Steps.of_step {pc pc' : Nat} {st st' : St} {s s' : GlobalState}
    (h : (Fn.step (env X) fn pc st : StateT GlobalState PoisonOr _) s =
      .value (.inl (pc', st'), s')) : Steps X pc st s pc' st' s' := by
  refine ⟨1, fun k => ?_⟩
  rw [Nat.add_comm, Fn.runFuel_succ]
  simp only [EffectM.bind_eq]
  rw [h]
  rfl

/-- At node 4 (`ret`) the run returns, with no UB. -/
theorem runFuel_ret (m : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel (env X) (m + 1) 4 st : StateT GlobalState PoisonOr _) s =
      .value (some .nil, s) := by
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq, step4]
  rfl

end Bzip2LeanMLIR.Fn.bsW

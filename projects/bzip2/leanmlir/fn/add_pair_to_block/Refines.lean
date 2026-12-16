import add_pair_to_block.Facts

/-!
# `add_pair_to_block` refines the Oracle's `addPairToBlock` (L2)

`add_pair_to_block_refines` is about `sem X`, the imported program `fn` (`Program.lean`) run by
the track's CFG semantics (`Bzip2LeanMLIR/CFG.lean`), on any memory whose `EState` holds an Oracle
state `S` (`Fields`, the representation `trial/oracle-map.tsv` names: `EState`
`block/nblock/blockCRC/inUse/state_in_ch/state_in_len = Blocks.State`) with a run pending
(`S.ch = some c`, `1 ≤ S.len ≤ 255`): the run has no UB and returns (`sem` is UB on a run that
never returns), and the memory afterwards holds `Bzip2.Oracle.Compress.Blocks.addPairToBlock S`
in those fields and in the block, with every other bit of memory unchanged.

The proof: `run_spec` runs the program (`Steps.lean`, `Writes.lean`, `Run.lean`) and says what the
memory is afterwards in the memory's own terms (`crcN`, `written`); `Facts.lean` says the same of
the Oracle; the theorem matches the two.
-/

namespace Bzip2LeanMLIR.Fn.add_pair_to_block

open LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Oracle.Compress.Blocks

/-- The argument `(s)`: the `EState` pointer. -/
def args (p : Pointer) : HVector TyDenote.toType fn.argTys :=
  (show SLLVM.Ptr from PoisonOr.value p) ::ₕ .nil

theorem init_0 (X : Env) (p : Pointer) :
    fn.init X (args p) 0 = (PoisonOr.value p : SLLVM.Ptr) := rfl

theorem init_4 (X : Env) (p : Pointer) :
    fn.init X (args p) 4 = X.global "BZ2_crc32Table" := rfl

/-! ### Memory facts -/

/-- A live block stays live with the same length through a `Frame`. -/
theorem Frame.live {s s' : GlobalState} {W : BlockId → Nat → Prop} (h : Frame s s' W)
    {b : BlockId} {n : Nat} {B : BitVec (8 * n)} (hb : s.mem.mem[b]? = some (.live ⟨n, B⟩)) :
    ∃ B' : BitVec (8 * n), s'.mem.mem[b]? = some (.live ⟨n, B'⟩) ∧
      ∀ k, ¬ W b k → B'.getLsbD k = B.getLsbD k := by
  rcases h.2 b with e | ⟨n', B1, B2, h1, h2, h3⟩
  · exact ⟨B, e.trans hb, fun _ _ => rfl⟩
  · rw [hb] at h1
    obtain ⟨rfl, hB⟩ := live_inj h1
    subst hB
    exact ⟨B2, h2, h3⟩

theorem Bits.extract {s : GlobalState} {b : BlockId} {off w : Nat} {v : BitVec w}
    (h : Bits s b off w v) {n : Nat} {B : BitVec (8 * n)}
    (hb : s.mem.mem[b]? = some (.live ⟨n, B⟩)) : B.extractLsb' off w = v := by
  obtain ⟨n', B', hb', -, hv⟩ := h
  rw [hb] at hb'
  obtain ⟨rfl, hB⟩ := live_inj hb'
  subst hB
  exact hv

theorem extract_congr {n : Nat} {B B' : BitVec n} {off w : Nat}
    (h : ∀ k, off ≤ k → k < off + w → B'.getLsbD k = B.getLsbD k) :
    B'.extractLsb' off w = B.extractLsb' off w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  exact h _ (by omega) (by omega)

/-- The loop keeps `Ctx`: it writes only `s->blockCRC`. -/
theorem Ctx.keep_crc {s s' : GlobalState} {p blk : Pointer} {x : BitVec 64} {n k : Nat}
    (hC : Ctx s p blk x n k) (hF : Frame s s' (crcW p)) : Ctx s' p blk x n k :=
  ⟨hC.h64, hF.bits hC.bp (fun _ _ _ ⟨_, _, _⟩ => by omega), hC.hx, hC.bo, hC.ne,
    hF.bits hC.nb (fun _ _ _ ⟨_, _, _⟩ => by omega),
    fun j hj => (hC.room j hj).imp fun _ hu => hF.bits hu fun _ _ _ ⟨hb, _, _⟩ => hC.ne hb,
    hC.ovf⟩

/-! ### The cases of the `switch` -/

/-- From the `switch` (`bzlib.c:224`) to `bb144`: for `state_in_len = len` in `1..255`, the case
taken writes `inUse[len - 4]` when `len ≥ 4`, then the bytes `written c len` with their
`s->nblock++`. -/
theorem cases_run (X : Env) (st : St) (s3 : GlobalState) (p blk : Pointer) (x : BitVec 64)
    (c : UInt8) (n len : Nat) (h1 : 1 ≤ len) (h255 : len ≤ 255)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h2 : st 2 = (PoisonOr.value c.toBitVec : LLVM.IntW 8))
    (hl : Bits s3 p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (hU : ∀ i < 256, ∃ u, Bits s3 p.id (8 * (p.offset.toNat + 128 + i)) 8 u)
    (hC : Ctx s3 p blk x n (written c len).length) :
    ∃ st' s', Reach X (caseNode len) st s3 9 st' s' ∧
      ∃ s0, ((len ≤ 3 ∧ s0 = s3) ∨
          (4 ≤ len ∧ Stored s3 s0 p.id (8 * (p.offset.toNat + 128 + (len - 4))) 8 1#8)) ∧
        Appends p blk s0 s' n (written c len) := by
  have hw := written_length c len
  have hne := hC.ne
  rcases (show len = 1 ∨ len = 2 ∨ len = 3 ∨ 4 ≤ len by omega) with h | h | h | h
  · subst h
    rw [show (written c 1).length = 0 + 1 by rw [hw]; rfl] at hC
    obtain ⟨s', e, hA⟩ := step4 X st s3 p blk x n 0 c.toBitVec h0 h2 hC
    refine ⟨st, s', Reach.step X e, s3, Or.inl ⟨by omega, rfl⟩, ?_⟩
    rw [show written c 1 = [c.toBitVec] by simp [written]]
    exact .cons hA (.nil _ _)
  · subst h
    rw [show (written c 2).length = 0 + 2 by rw [hw]; rfl] at hC
    obtain ⟨s', e, s1, hA1, hA2⟩ := step5 X st s3 p blk x n 0 c.toBitVec h0 h2 hC
    refine ⟨st, s', Reach.step X e, s3, Or.inl ⟨by omega, rfl⟩, ?_⟩
    rw [show written c 2 = [c.toBitVec, c.toBitVec] by simp [written]]
    exact .cons hA1 (.cons hA2 (.nil _ _))
  · subst h
    rw [show (written c 3).length = 0 + 3 by rw [hw]; rfl] at hC
    obtain ⟨s', e, s1, s2, hA1, hA2, hA3⟩ := step6 X st s3 p blk x n 0 c.toBitVec h0 h2 hC
    refine ⟨st, s', Reach.step X e, s3, Or.inl ⟨by omega, rfl⟩, ?_⟩
    rw [show written c 3 = [c.toBitVec, c.toBitVec, c.toBitVec] by simp [written]]
    exact .cons hA1 (.cons hA2 (.cons hA3 (.nil _ _)))
  · rw [show (written c len).length = 1 + 4 by rw [hw, ite_eq_right (by omega)]] at hC
    obtain ⟨u, hu⟩ := hU (len - 4) (by omega)
    obtain ⟨s7, e7, s0, s1, s2, s3', S0, A1, A2, A3, S4, hC7⟩ :=
      step7 X st s3 p blk x n 1 len c.toBitVec u h0 h2 hl h (by omega) (by omega) hu hC
    -- node 8 reads `state_in_len` again: nothing has written it since
    have keepA : ∀ {sa sb : GlobalState} {m : Nat} {v : BitVec 8}, Appended sa sb p blk m v →
        Bits sa p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len) →
        Bits sb p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len) := by
      intro sa sb m v ⟨sm, T1, T2⟩ hb
      exact T2.keep (T1.keep hb (Or.inl (Ne.symm hne))) (Or.inr (Or.inl (by omega)))
    have hl7 : Bits s7 p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len) :=
      S4.keep (keepA A3 (keepA A2 (keepA A1 (S0.keep hl (Or.inr (Or.inl (by omega)))))))
        (Or.inl (Ne.symm hne))
    obtain ⟨s8, e8, s4, S5, A6⟩ := step8 X (Function.update st 3 (PoisonOr.value
        { id := p.id, offset := p.offset + BitVec.ofInt 64 108 } : SLLVM.Ptr)) s7 p blk x (n + 3)
      0 len (by rw [Function.update_of_ne (by omega)]; exact h0) (Function.update_self ..) hl7 h
      (by omega) hC7
    have hcase : caseNode len = 7 := by unfold caseNode; split_ifs <;> omega
    refine ⟨_, s8, hcase ▸ (Reach.step X e7).trans X (Reach.step X e8), s0, Or.inr ⟨h, S0⟩, ?_⟩
    rw [show written c len = [c.toBitVec, c.toBitVec, c.toBitVec, c.toBitVec,
      BitVec.ofNat 8 (len - 4)] by simp [written, show ¬ len ≤ 3 by omega]]
    exact .cons A1 (.cons A2 (.cons A3 (.cons ⟨s7, S4, S5⟩ (.cons A6 (.nil _ _)))))

/-! ### The whole run -/

/-- The bits `add_pair_to_block` writes, for `ch = c`, `state_in_len = len` and `nblock = n`:
`s->blockCRC`, `s->inUse[c]`, `s->inUse[len - 4]` when `len ≥ 4`, `s->nblock`, and
`block[n .. n + (written c len).length)`. -/
def W (p blk : Pointer) (c : UInt8) (len n : Nat) (b : BlockId) (k : Nat) : Prop :=
  crcW p b k ∨
    (b = p.id ∧ 8 * (p.offset.toNat + 128 + c.toNat) ≤ k ∧
      k < 8 * (p.offset.toNat + 128 + c.toNat) + 8) ∨
    (4 ≤ len ∧ b = p.id ∧ 8 * (p.offset.toNat + 128 + (len - 4)) ≤ k ∧
      k < 8 * (p.offset.toNat + 128 + (len - 4)) + 8) ∨
    appW p blk n (n + (written c len).length) b k

/-- **The run, in the memory's terms.** From an `EState` at `p` with `state_in_ch = c`,
`state_in_len = len` in `1..255`, `blockCRC = crc0`, `nblock = n`, the block pointer and room
for the bytes (`Ctx`), and `BZ2_crc32Table` at `tbl` holding the Oracle's table: `sem X` returns,
with no UB, a memory `s'` that differs from `s` only in `W`, where `blockCRC` holds
`crcN crc0 c len`, `nblock` holds `n` plus the number of bytes written, `inUse[c]` and (for
`len ≥ 4`) `inUse[len - 4]` hold 1, and the block from `block[n]` holds `written c len`. -/
theorem run_spec (X : Env) (s : GlobalState) (p blk tbl : Pointer) (x : BitVec 64) (c : UInt8)
    (crc0 : UInt32) (n len : Nat) (h1 : 1 ≤ len) (h255 : len ≤ 255)
    (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hch : Bits s p.id (8 * (p.offset.toNat + 92)) 32 (BitVec.ofNat 32 c.toNat))
    (hl : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (hcrc : Bits s p.id (8 * (p.offset.toNat + 648)) 32 crc0.toBitVec)
    (hU : ∀ i < 256, ∃ u, Bits s p.id (8 * (p.offset.toNat + 128 + i)) 8 u)
    (hC : Ctx s p blk x n (written c len).length)
    (hT : X.global "BZ2_crc32Table" = PoisonOr.value tbl) (hTne : tbl.id ≠ p.id)
    (hT64 : tbl.offset.toNat + 1024 ≤ 2 ^ 64)
    (hTab : ∀ j < 256, Bits s tbl.id (8 * (tbl.offset.toNat + 4 * j)) 32
      (Bzip2.Oracle.Crc.table[j]!).toBitVec) :
    ∃ s', (sem X (args p) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      Frame s s' (W p blk c len n) ∧
      Bits s' p.id (8 * (p.offset.toNat + 648)) 32 (crcN crc0 c len).toBitVec ∧
      Bits s' p.id (8 * (p.offset.toNat + 108)) 32
        (BitVec.ofNat 32 (n + (written c len).length)) ∧
      Bits s' p.id (8 * (p.offset.toNat + 128 + c.toNat)) 8 1#8 ∧
      (4 ≤ len → Bits s' p.id (8 * (p.offset.toNat + 128 + (len - 4))) 8 1#8) ∧
      ∀ j (hj : j < (written c len).length),
        Bits s' blk.id (8 * (blk.offset.toNat + n + j)) 8 (written c len)[j] := by
  have hne := hC.ne
  have hcl := c.toNat_lt
  -- `bb`: `ch`, `i = 0`
  have R0 := Reach.step X (step0 X (fn.init X (args p)) s p c (init_0 X p) h64 hch)
  -- the CRC loop
  have I0 : LoopInv s p tbl c crc0 0 (Function.update (Function.update (fn.init X (args p)) 1
      (PoisonOr.value (BitVec.ofNat 32 0) : LLVM.IntW 32)) 2
      (PoisonOr.value c.toBitVec : LLVM.IntW 8)) s := by
    refine ⟨?_, ?_, ?_, ?_, Frame.refl _ _, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; rfl
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), init_4, hT]
    · simpa [crcN] using hcrc
  obtain ⟨stL, sL, RL, IL⟩ := loop X s p tbl c crc0 len (by omega) h64 hT64 hTne hTab hl len 0 _ s
    (by omega) I0
  -- `i == state_in_len`: out of the loop
  have hlL := IL.keep hl (Or.inr (Or.inl (by omega)))
  have RE := Reach.step X (step1_ge X stL sL p len len IL.h0 IL.h1 h64 hlL (by omega) (by omega)
    le_rfl)
  -- `bb23`: `inUse[c] = True`, the `switch`
  obtain ⟨u, hu⟩ := hU c.toNat hcl
  obtain ⟨s3, e3, S3⟩ := step3 X stL sL p c len u IL.h0 h64
    (IL.keep hch (Or.inr (Or.inl (by omega)))) (IL.keep hu (Or.inr (Or.inl (by omega)))) hlL
    (by omega)
  have R3 := Reach.step X e3
  have hC3 : Ctx s3 p blk x n (written c len).length :=
    (hC.keep_crc IL.frame).keep_inUse S3 (by omega)
  have hl3 := S3.keep hlL (Or.inr (Or.inl (by omega)))
  have hU3 : ∀ i < 256, ∃ u, Bits s3 p.id (8 * (p.offset.toNat + 128 + i)) 8 u := by
    intro i hi
    by_cases hic : i = c.toNat
    · subst hic; exact ⟨1#8, S3.same⟩
    · obtain ⟨u, hu⟩ := hU i hi
      exact ⟨u, S3.keep (IL.keep hu (Or.inr (Or.inl (by omega))))
        (Or.inr (by omega))⟩
  -- the cases, then `bb144` and `ret`
  obtain ⟨st', s', R4, s0, hs0, hA⟩ := cases_run X stL s3 p blk x c n len h1 h255 IL.h0 IL.h2 hl3
    hU3 hC3
  have R9 := Reach.step X (step9 X st' s')
  obtain ⟨K, hK⟩ := R0.trans X (RL.trans X (RE.trans X (R3.trans X (R4.trans X R9))))
  have hrun : (sem X (args p) : StateT GlobalState PoisonOr _) s = .value (.nil, s') := by
    apply Fn.run_of_runFuel (env X) fn (args p) s s' (K + 1)
    exact (hK 1).trans (runFuel_ret X 0 st' s')
  -- the memory at `s0`, before the bytes
  have hcrc3 := S3.keep IL.crc (Or.inr (Or.inr (by omega)))
  have hF3 : Frame s s3 (W p blk c len n) :=
    (IL.frame.mono fun _ _ h => Or.inl h).trans (S3.frame.mono fun _ _ ⟨hb, h1, h2⟩ =>
      Or.inr (Or.inl ⟨hb, h1, h2⟩))
  have hs0' : Frame s s0 (W p blk c len n) ∧
      Bits s0 p.id (8 * (p.offset.toNat + 648)) 32 (crcN crc0 c len).toBitVec ∧
      Bits s0 p.id (8 * (p.offset.toNat + 108)) 32 (BitVec.ofNat 32 n) ∧
      Bits s0 p.id (8 * (p.offset.toNat + 128 + c.toNat)) 8 1#8 ∧
      (4 ≤ len → Bits s0 p.id (8 * (p.offset.toNat + 128 + (len - 4))) 8 1#8) := by
    rcases hs0 with ⟨hle, rfl⟩ | ⟨h4, S0⟩
    · exact ⟨hF3, hcrc3, hC3.nb, S3.same, fun h => absurd h (by omega)⟩
    · refine ⟨hF3.trans (S0.frame.mono fun _ _ ⟨hb, h1, h2⟩ =>
          Or.inr (Or.inr (Or.inl ⟨h4, hb, h1, h2⟩))),
        S0.keep hcrc3 (Or.inr (Or.inr (by omega))),
        S0.keep hC3.nb (Or.inr (Or.inl (by omega))), ?_, fun _ => S0.same⟩
      by_cases hc4 : c.toNat = len - 4
      · rw [hc4]; exact S0.same
      · exact S0.keep S3.same (Or.inr (by omega))
  obtain ⟨hF0, hcrc0, hnb0, hc0, hl40⟩ := hs0'
  -- the bytes
  obtain ⟨hFA, hnbA, hbA⟩ := hA.spec hne hnb0
  have notA : ∀ off, (off + 8 ≤ 8 * (p.offset.toNat + 108) ∨
      8 * (p.offset.toNat + 108) + 32 ≤ off) →
      ∀ k, off ≤ k → k < off + 8 → ¬ appW p blk n (n + (written c len).length) p.id k := by
    rintro off hoff k h1 h2 (⟨-, h3, h4⟩ | ⟨hb, -, -⟩)
    · omega
    · exact hne hb.symm
  refine ⟨s', hrun, hF0.trans (hFA.mono fun _ _ h => Or.inr (Or.inr (Or.inr h))), ?_, hnbA,
    hFA.bits hc0 (notA _ (Or.inr (by omega))), fun h4 => hFA.bits (hl40 h4)
      (notA _ (Or.inr (by omega))), hbA⟩
  refine hFA.bits hcrc0 ?_
  rintro k h1 h2 (⟨-, h3, h4⟩ | ⟨hb, -, -⟩)
  · omega
  · exact hne hb.symm

/-! ### The statement -/

/-- The fields of the `EState` that `add_pair_to_block` reads or writes hold the Oracle state `S`,
in the bits `E` of the `EState`'s block from byte `so` (the layout of `%struct.EState` in
`ir.ll`, `bzlib_private.h:196-266`): `trial/oracle-map.tsv`'s
`block/nblock/blockCRC/inUse/state_in_ch/state_in_len = Blocks.State`, but for the block's bytes,
which are in the block's own object (`add_pair_to_block_refines` says what it does to them). -/
structure Fields {ne : Nat} (E : BitVec (8 * ne)) (so : Nat) (S : State) : Prop where
  /-- `state_in_ch` (`UInt32`, bytes 92-95): the byte of `S.ch`, 256 for `none`
  (`bzlib.c:133`). -/
  ch : E.extractLsb' (8 * (so + 92)) 32 = BitVec.ofNat 32 ((S.ch.map UInt8.toNat).getD 256)
  /-- `state_in_len` (`Int32`, bytes 96-99): `S.len`. -/
  len : E.extractLsb' (8 * (so + 96)) 32 = BitVec.ofNat 32 S.len
  /-- `nblock` (`Int32`, bytes 108-111): the length of `S.block`. -/
  nblock : E.extractLsb' (8 * (so + 108)) 32 = BitVec.ofNat 32 S.block.size
  /-- `S.inUse` has 256 flags. -/
  inUse_size : S.inUse.size = 256
  /-- `inUse[i]` (`Bool`, byte 128 + i): 1 for `S.inUse[i]`, 0 otherwise (`True` and `False`,
  `bzlib_private.h:49-50`). -/
  inUse : ∀ i < 256, E.extractLsb' (8 * (so + 128 + i)) 8 = if S.inUse[i]! then 1#8 else 0#8
  /-- `blockCRC` (`UInt32`, bytes 648-651): `S.crc`, not yet finalised. -/
  crc : E.extractLsb' (8 * (so + 648)) 32 = S.crc.toBitVec

/-- The bits of the `EState` from byte `so` that `add_pair_to_block` may write: `nblock`,
`inUse[0..256)` and `blockCRC`. -/
def Written (so k : Nat) : Prop :=
  (8 * (so + 108) ≤ k ∧ k < 8 * (so + 112)) ∨ (8 * (so + 128) ≤ k ∧ k < 8 * (so + 384)) ∨
    (8 * (so + 648) ≤ k ∧ k < 8 * (so + 652))

/-- **`add_pair_to_block` computes the Oracle's `addPairToBlock`.**

Run on memory `s` with the argument `s` pointing at byte `p.offset` of a live block (its bits
`E`, 652 bytes from there inside it), whose fields hold the Oracle state `S` (`Fields`) with a
run of `c` pending (`S.ch = some c`, as both callers test, `bzlib.c:254` and `bzlib.c:277`) of
length `1 ≤ S.len ≤ 255`; `s->block` holding the pointer `blk` (as the C stores pointers,
`ptrToInt`) into another live block (bits `B`) with room for the bytes the call appends;
`(addPairToBlock S).block.size < 2 ^ 31` (no `nblock++` overflows); and `BZ2_crc32Table` at
`tbl`, in a live block other than the `EState`'s, holding the Oracle's `Crc.table`: the imported
function returns, without UB, a memory `s'` in which
* the allocator and every block other than these two are unchanged;
* the `EState`'s fields hold `addPairToBlock S` (`Fields`), and every other bit of its block is
  unchanged;
* the block's bytes `block[S.block.size ..< (addPairToBlock S).block.size]` are those of
  `(addPairToBlock S).block`, and every other bit of its block is unchanged. -/
theorem add_pair_to_block_refines (X : Env) (s : GlobalState) (p blk tbl : Pointer) (S : State)
    (c : UInt8) {ne nb nt : Nat} {E : BitVec (8 * ne)} {B : BitVec (8 * nb)}
    {T : BitVec (8 * nt)}
    (hE : s.mem.mem[p.id]? = some (.live ⟨ne, E⟩)) (hEsz : p.offset.toNat + 652 ≤ ne)
    (hE64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hF : Fields E p.offset.toNat S) (hc : S.ch = some c) (hlen1 : 1 ≤ S.len)
    (hlen255 : S.len ≤ 255)
    (hbp : SLLVM.ptrToInt (PoisonOr.value blk) =
      PoisonOr.value (E.extractLsb' (8 * (p.offset.toNat + 64)) 64))
    (hB : s.mem.mem[blk.id]? = some (.live ⟨nb, B⟩)) (hBne : blk.id ≠ p.id)
    (hroom : blk.offset.toNat + (addPairToBlock S).block.size ≤ nb)
    (hovf : (addPairToBlock S).block.size < 2 ^ 31)
    (hT : X.global "BZ2_crc32Table" = PoisonOr.value tbl)
    (hTm : s.mem.mem[tbl.id]? = some (.live ⟨nt, T⟩)) (hTne : tbl.id ≠ p.id)
    (hTsz : tbl.offset.toNat + 1024 ≤ nt) (hT64 : tbl.offset.toNat + 1024 ≤ 2 ^ 64)
    (hTab : ∀ j < 256, T.extractLsb' (8 * (tbl.offset.toNat + 4 * j)) 32 =
      (Bzip2.Oracle.Crc.table[j]!).toBitVec) :
    ∃ s', (sem X (args p) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      s'.alloc = s.alloc ∧
      (∀ id, id ≠ p.id → id ≠ blk.id → s'.mem.mem[id]? = s.mem.mem[id]?) ∧
      (∃ E' : BitVec (8 * ne), s'.mem.mem[p.id]? = some (.live ⟨ne, E'⟩) ∧
        Fields E' p.offset.toNat (addPairToBlock S) ∧
        ∀ k, ¬ Written p.offset.toNat k → E'.getLsbD k = E.getLsbD k) ∧
      (∃ B' : BitVec (8 * nb), s'.mem.mem[blk.id]? = some (.live ⟨nb, B'⟩) ∧
        (∀ j, S.block.size ≤ j → j < (addPairToBlock S).block.size →
          B'.extractLsb' (8 * (blk.offset.toNat + j)) 8 = ((addPairToBlock S).block[j]!).toBitVec) ∧
        ∀ k, (k < 8 * (blk.offset.toNat + S.block.size) ∨
            8 * (blk.offset.toNat + (addPairToBlock S).block.size) ≤ k) →
          B'.getLsbD k = B.getLsbD k) := by
  have hsize := apb_size S c hc
  have hwl := written_length c S.len
  have hcl := c.toNat_lt
  obtain ⟨hx, hbo⟩ := intToPtr_of_ptrToInt hbp
  have bitsE : ∀ off w, 8 * off + w ≤ 8 * ne →
      Bits s p.id (8 * off) w (E.extractLsb' (8 * off) w) :=
    fun off w h => ⟨ne, E, hE, h, rfl⟩
  have hch : Bits s p.id (8 * (p.offset.toNat + 92)) 32 (BitVec.ofNat 32 c.toNat) := by
    have := bitsE (p.offset.toNat + 92) 32 (by omega)
    rwa [hF.ch, hc] at this
  have hl : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 S.len) := by
    have := bitsE (p.offset.toNat + 96) 32 (by omega)
    rwa [hF.len] at this
  have hcrc : Bits s p.id (8 * (p.offset.toNat + 648)) 32 S.crc.toBitVec := by
    have := bitsE (p.offset.toNat + 648) 32 (by omega)
    rwa [hF.crc] at this
  have hC : Ctx s p blk (E.extractLsb' (8 * (p.offset.toNat + 64)) 64) S.block.size
      (written c S.len).length :=
    ⟨hE64, bitsE (p.offset.toNat + 64) 64 (by omega), hx, hbo, hBne,
      by have := bitsE (p.offset.toNat + 108) 32 (by omega); rwa [hF.nblock] at this,
      fun j hj => ⟨_, Bits.byte hB _ (by omega)⟩, by omega⟩
  obtain ⟨s', hrun, hFr, hcrc', hnb', hc1, hl4, hbytes⟩ :=
    run_spec X s p blk tbl (E.extractLsb' (8 * (p.offset.toNat + 64)) 64) c S.crc S.block.size
      S.len hlen1 hlen255 hE64 hch hl hcrc
      (fun i hi => ⟨_, bitsE (p.offset.toNat + 128 + i) 8 (by omega)⟩) hC hT hTne hT64
      (fun j hj => ⟨nt, T, hTm, by omega, hTab j hj⟩)
  -- the blocks that did not change
  have hout : ∀ id k, id ≠ p.id → id ≠ blk.id → ¬ W p blk c S.len S.block.size id k := by
    rintro id k h1 h2 (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> contradiction
  refine ⟨s', hrun, hFr.1, fun id h1 h2 => ?_, ?_, ?_⟩
  · rcases hFr.2 id with e | ⟨n', B1, B2, e1, e2, e3⟩
    · exact e
    · rw [e1, e2]
      have : B2 = B1 := BitVec.eq_of_getLsbD_eq fun k _ => e3 k (hout id k h1 h2)
      rw [this]
  · -- the `EState`
    obtain ⟨E', hE', hEk⟩ := hFr.live hE
    have keep : ∀ off w,
        (∀ k, 8 * off ≤ k → k < 8 * off + w → ¬ W p blk c S.len S.block.size p.id k) →
        E'.extractLsb' (8 * off) w = E.extractLsb' (8 * off) w :=
      fun off w h => extract_congr fun k h1 h2 => hEk k (h k h1 h2)
    refine ⟨E', hE', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun k hk => hEk k ?_⟩
    · rw [apb_ch, keep _ _ ?_, hF.ch]
      rintro k h1 h2 (⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h3, -⟩ | ⟨h, -⟩)
      any_goals omega
      exact hBne h.symm
    · rw [apb_len, keep _ _ ?_, hF.len]
      rintro k h1 h2 (⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h3, -⟩ | ⟨h, -⟩)
      any_goals omega
      exact hBne h.symm
    · rw [hnb'.extract hE', hsize]
    · rw [apb_inUse_size S c hc, hF.inUse_size]
    · intro i hi
      rw [apb_inUse S c hc hF.inUse_size i hi]
      by_cases hic : i = c.toNat
      · rw [ite_eq_left (Or.inl hic), hic, hc1.extract hE']
        rfl
      · by_cases hi4 : 4 ≤ S.len ∧ i = S.len - 4
        · rw [ite_eq_left (Or.inr hi4), hi4.2, (hl4 hi4.1).extract hE']
          rfl
        · rw [ite_eq_right (show ¬ (i = c.toNat ∨ (4 ≤ S.len ∧ i = S.len - 4)) by tauto),
            keep _ _ ?_, hF.inUse i hi]
          rintro k h1 h2 (⟨-, h3, -⟩ | ⟨-, h3, h4⟩ | ⟨h5, -, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨h, -⟩)
          · omega
          · omega
          · omega
          · omega
          · exact hBne h.symm
    · rw [hcrc'.extract hE', apb_crc S c hc]
    · rintro (⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨h, -⟩)
      · exact hk (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact hk (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact hk (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact hk (Or.inl ⟨by omega, by omega⟩)
      · exact hBne h.symm
  · -- the block
    obtain ⟨B', hB', hBk⟩ := hFr.live hB
    refine ⟨B', hB', fun j h1 h2 => ?_, fun k hk => hBk k ?_⟩
    · have hj : j - S.block.size < (written c S.len).length := by omega
      have := (hbytes (j - S.block.size) hj).extract hB'
      rw [show blk.offset.toNat + S.block.size + (j - S.block.size) = blk.offset.toNat + j by
        omega] at this
      rw [this, apb_get_ge S c hc j h1 h2, getElem!_pos (written c S.len) (j - S.block.size) hj]
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h3, h4⟩)
      · exact hBne h
      · exact hBne h
      · exact hBne h
      · exact hBne h
      · omega

end Bzip2LeanMLIR.Fn.add_pair_to_block

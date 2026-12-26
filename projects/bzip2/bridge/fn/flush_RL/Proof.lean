import fn.flush_RL.Stack
import fn.flush_RL.Layout

/-!
# `flush_RL` refines `State.flushRL`

`flush_RL (s)` (`bzlib.c:251-256`):

```c
static
void flush_RL ( EState* s )
{
   if (s->state_in_ch < 256) add_pair_to_block ( s );
   init_RL ( s );
}
```

Lifted (`Lifted.lean`): `bb` loads `state_in_ch` (offset 92) and branches on `< 256`; `bb3`
calls `add_pair_to_block`; `bb4` calls `init_RL` and returns.

The proof uses only what the two callees' `Spec`s say (`Callees`): it meets
`add_pair_to_block.Pre` on the pending branch and `init_RL.Pre` on both, and composes their
`Post`s. The memory they leave together is `after` for the Oracle's `S.flushRL`
(`flush_RL_refines`).
-/

namespace Bzip2.Bridge.Fn.flush_RL

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-- What the proof assumes of the two library callees: exactly their proved `Spec`s. -/
structure Callees (E : Env) : Prop where
  add : add_pair_to_block.Spec E (E.call "add_pair_to_block")
  init : init_RL.Spec E (E.call "init_RL")

/-! ## The branch -/

theorem gep_ch {m : Mem} {sb so : Nat} {o : Obj} (hi : init_RL.Hyps m sb so o) :
    (gep (.mem sb (so : Int)) [92]).run m = .ok (.mem sb ((so + 92 : Nat) : Int), m) := by
  rw [run_gep hi.obj hi.live (by have := hi.size; simp [inbounds]; omega)]
  simp

/-- `s->state_in_ch`, when its bytes hold `v`. -/
theorem load_ch {m : Mem} {sb so : Nat} {o : Obj} (hi : init_RL.Hyps m sb so o) {v : BitVec 32}
    (hv : readBytes o.bytes (so + 92) 4 = encode 32 v) :
    (load 32 (.mem sb ((so + 92 : Nat) : Int)) 4).run m = .ok (Bits.ofBitVec v, m) := by
  apply run_load hi.obj hi.live (by omega) (by have := hi.size; omega)
    (by have := hi.align; omega)
  rw [Int.toNat_natCast, hv]
  exact add_pair_to_block.decode_encode32 _

theorem ult_byte (c : UInt8) : (BitVec.ofNat 32 c.toNat).ult (256 : BitVec 32) = true := by
  have := c.toNat_lt
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  simpa using this

theorem ult_256 : (256 : BitVec 32).ult (256 : BitVec 32) = false := by decide

/-! ## Between the calls -/

/-- `add_pair_to_block` leaves the `EState` as `init_RL` needs it. -/
theorem init_after {glob : String → Ptr} {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : State} {c : UInt8} (h : add_pair_to_block.Hyps glob m sb so bk bo os ob S c) :
    init_RL.Hyps (add_pair_to_block.after m sb so bk bo os ob S) sb so
      { os with bytes := (add_pair_to_block.est os.bytes so
          (BitVec.ofNat 32 (addPairToBlock S).block.size) (fun i => (addPairToBlock S).inUse[i]!)
          (addPairToBlock S).crc.toBitVec) } := by
  refine ⟨add_pair_to_block.after_sb h, h.s_live, h.s_writable, h.s_align, ?_⟩
  simpa using (show so + 100 ≤ os.bytes.size by have := h.s_size; omega)

/-- Replacing an object by one of the same kind, liveness and size leaves its stack size. A
generic lemma about `Mem.stackSize`; it belongs in `Bzip2/Bridge/Proofs/Stack.lean`. -/
theorem stackSize_set {m : Mem} {b : Nat} {o o' : Obj} (hb : m[b]? = some o)
    (hl : o'.live = o.live) (hk : o'.kind = o.kind) (hs : o'.bytes.size = o.bytes.size)
    (c : Nat) : Mem.stackSize (m.set! b o') c = Mem.stackSize m c := by
  unfold Mem.stackSize
  by_cases hbc : b = c
  · subst c
    have hlt : b < m.size := add_pair_to_block.lt_size_of_get? hb
    rw [Array.set!, Array.getElem?_setIfInBounds_self_of_lt hlt, hb]
    simp [hl, hk, hs]
  · rw [Array.set!, Array.getElem?_setIfInBounds_ne hbc]

/-- `add_pair_to_block` changes no stack object, so `init_RL` has the same room. -/
theorem after_room {E : Env} {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : State} {c : UInt8}
    (h : add_pair_to_block.Hyps E.glob m sb so bk bo os ob S c)
    (hr : StackRoom E m 0) :
    StackRoom E (add_pair_to_block.after m sb so bk bo os ob S) 0 := by
  let os' : Obj := { os with bytes := (add_pair_to_block.est os.bytes so
    (BitVec.ofNat 32 (addPairToBlock S).block.size)
    (fun i => (addPairToBlock S).inUse[i]!) (addPairToBlock S).crc.toBitVec) }
  let ob' : Obj := { ob with bytes := (add_pair_to_block.blk ob.bytes bo S.block.size
    (addPairToBlock S).block.data.toList) }
  have hafter : add_pair_to_block.after m sb so bk bo os ob S = (m.set! sb os').set! bk ob' := rfl
  rw [hafter]
  unfold StackRoom at *
  rw [Mem.stackUse_congr]
  · exact hr
  · intro b
    have hbk : (m.set! sb os')[bk]? = some ob := by
      simpa only [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h.b_ne)] using h.b_obj
    calc
      Mem.stackSize ((m.set! sb os').set! bk ob') b = Mem.stackSize (m.set! sb os') b :=
        stackSize_set (o' := ob') hbk rfl rfl (by simp [ob']) b
      _ = Mem.stackSize m b := stackSize_set (o' := os') h.s_obj rfl rfl (by simp [os']) b

/-! ## The memory the two calls leave is the Oracle's -/

/-- With a run pending: `init_RL` after `add_pair_to_block` leaves `after` for `S.flushRL`. -/
theorem mem_pending {glob : String → Ptr} {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Stream.Compress.State} {c : UInt8}
    (h : add_pair_to_block.Hyps glob m sb so bk bo os ob S.rl c) :
    init_RL.after (add_pair_to_block.after m sb so bk bo os ob S.rl) sb so
        { os with bytes := (add_pair_to_block.est os.bytes so
          (BitVec.ofNat 32 (addPairToBlock S.rl).block.size)
          (fun i => (addPairToBlock S.rl).inUse[i]!) (addPairToBlock S.rl).crc.toBitVec) } =
      after m sb so bk bo S.rl.block.size S.flushRL.rl := by
  have hbk : (m.set! sb { os with bytes := estBytes os.bytes so S.flushRL.rl })[bk]? = some ob := by
    simpa only [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h.b_ne)] using h.b_obj
  rw [after, modify_of_get? h.s_obj, modify_of_get? hbk,
    estBytes_none _ _ _ (flushRL_ch S) (flushRL_len S)]
  simp only [init_RL.after, add_pair_to_block.after, Array.set!, flushRL_block, flushRL_crc,
    flushRL_inUse]
  rw [Array.setIfInBounds_comm _ _ h.b_ne, Array.setIfInBounds_setIfInBounds]

/-- With no run pending: `init_RL` alone leaves `after` for `S.flushRL`. -/
theorem mem_empty {m : Mem} {sb so bk bo : Nat} {os : Obj} {S : Stream.Compress.State}
    (hn : S.rl.ch = none) (hi : init_RL.Hyps m sb so os) (he : Empty os so S.rl) :
    init_RL.after m sb so os = after m sb so bk bo S.rl.block.size S.flushRL.rl := by
  rw [after, modify_of_get? hi.obj, modify_id]
  · rw [estBytes_none _ _ _ (flushRL_ch S) (flushRL_len S)]
    simp only [flushRL_block, flushRL_crc, flushRL_inUse, addPairToBlock_none hn, est_self he]
    rfl
  · intro ob
    rw [blk_self]
    rw [flushRL_block, addPairToBlock_none hn, Array.length_toList]
    exact Nat.le_refl _

/-! ## The theorem -/

/-- **L3: `flush_RL` refines the Oracle's `State.flushRL`.** For an Oracle state `S`
(`Bzip2.Oracle.Stream.Compress.State`) that the `EState` at byte `so` of object `sb` holds
(`Hyps`), with the callees meeting their proved `Spec`s, the lifted function returns without
undefined behaviour in at most three blocks, with any fuel on top, and leaves exactly
`after m sb so bk bo S.rl.block.size S.flushRL.rl`: the `EState`'s `nblock`, `inUse`,
`blockCRC`, `state_in_ch` and `state_in_len` hold those of `S.flushRL.rl` (`state_in_ch` 256
for its `ch = none`, `state_in_len` its 0), and the block, from `block[S.rl.block.size]` on,
holds `S.flushRL.rl`'s block; every other byte of every object is unchanged. -/
theorem flush_RL_refines (E : Env) (hc : Callees E) {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Stream.Compress.State} (hroom : StackRoom E m 0) (h : Hyps E.glob m sb so bk bo os ob S)
    (fuel : Nat) :
    (lifted E (fuel + 3) (.mem sb (so : Int))).run m =
      .ok ((), after m sb so bk bo S.rl.block.size S.flushRL.rl) := by
  have hg := gep_ch h.init
  rcases hch : S.rl.ch with _ | c
  · -- No run pending: `bb`, `bb4`.
    have he := h.empty hch
    have hr := load_ch h.init he.ch_bytes
    obtain ⟨r2, m2, hcall2, hpost2⟩ := hc.init _ _ hroom ⟨sb, so, os, rfl, h.init⟩
    obtain ⟨-, hm2⟩ := hpost2 sb so os rfl h.init
    subst m2
    simp only [init_RL.callArgs] at hcall2
    rw [← mem_empty hch h.init he, show fuel + 3 = fuel + 1 + 1 + 1 by omega]
    simp only [lifted, run_step_succ, step, bb, run_bind, hg, hr, bits_simp,
      Bits.run_branch, ult_256, Bool.false_eq_true, ↓reduceIte, run_pure, bb4, hcall2]
  · -- A run of `c` pending: `bb`, `bb3`, `bb4`.
    have ha := h.pending c hch
    have hr := load_ch h.init ha.ch_bytes
    obtain ⟨r1, m1, hcall1, hpost1⟩ := hc.add _ _ hroom
      ⟨sb, so, bk, bo, os, ob, S.rl, c, rfl, ha⟩
    obtain ⟨-, hm1⟩ := hpost1 sb so bk bo os ob S.rl c rfl ha
    subst m1
    have hi1 := init_after ha
    obtain ⟨r2, m2, hcall2, hpost2⟩ := hc.init _ _ (after_room ha hroom) ⟨sb, so, _, rfl, hi1⟩
    obtain ⟨-, hm2⟩ := hpost2 sb so _ rfl hi1
    subst m2
    simp only [add_pair_to_block.callArgs, init_RL.callArgs] at hcall1 hcall2
    rw [← mem_pending ha, show fuel + 3 = fuel + 1 + 1 + 1 by omega]
    simp only [lifted, run_step_succ, step, bb, run_bind, hg, hr, bits_simp,
      Bits.run_branch, ult_byte, ↓reduceIte, run_pure, bb3, hcall1, bb4, hcall2]

/-! ## End to end: the memory in the Spec's terms -/

/-- With a run of `c` pending, the Oracle's `S.flushRL` in memory is the Spec's:
`flush_RL_refines`'s `after`, rewritten with `Bzip2.Proofs.Rle.Split.addPairToBlock_block`,
`Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse` and `Bzip2.Proofs.Crc.updateByte_eq_spec`
(through `add_pair_to_block.foldl_updateByte`), as `add_pair_to_block_spec` does. -/
theorem after_eq_spec {glob : String → Ptr} {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Stream.Compress.State} {c : UInt8} (hch : S.rl.ch = some c)
    (ha : add_pair_to_block.Hyps glob m sb so bk bo os ob S.rl c) :
    after m sb so bk bo S.rl.block.size S.flushRL.rl =
      (m.set! sb { os with bytes := (init_RL.newBytes (add_pair_to_block.est os.bytes so
          (BitVec.ofNat 32 (S.rl.block.size + (Bzip2.Spec.Rle1.pair c S.rl.len).length))
          (fun i => i == c.toNat || (decide (4 ≤ S.rl.len) && i == S.rl.len - 4) ||
            S.rl.inUse[i]!)
          ((List.replicate S.rl.len c.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate
            S.rl.crc.toBitVec)) so) }).set! bk
        { ob with bytes := (add_pair_to_block.blk ob.bytes bo S.rl.block.size
          (S.rl.block.data.toList ++ Bzip2.Spec.Rle1.pair c S.rl.len)) } := by
  have hbk :
      (m.set! sb { os with bytes := estBytes os.bytes so S.flushRL.rl })[bk]? = some ob := by
    simpa only [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm ha.b_ne)] using ha.b_obj
  rw [after, modify_of_get? ha.s_obj, modify_of_get? hbk,
    estBytes_none _ _ _ (flushRL_ch S) (flushRL_len S)]
  simp only [flushRL_block, flushRL_crc, flushRL_inUse]
  rw [add_pair_to_block.apb_size S.rl c hch, add_pair_to_block.pair_length,
    (Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S.rl c hch).1,
    add_pair_to_block.foldl_updateByte, List.map_replicate,
    Bzip2.Proofs.Rle.Split.addPairToBlock_block S.rl c hch,
    add_pair_to_block.est_congr_u
      (fun i hi => add_pair_to_block.apb_inUse S.rl c hch ha.inUse_size i hi)]

/-- **L4: `flush_RL` meets the Spec.** Under the hypotheses of `flush_RL_refines`, for every
fuel, the lifted function returns without undefined behaviour within 3 blocks and leaves:
* with no run pending (`S.rl.ch = none`), `init_RL.after m sb so os`: `state_in_ch` holds 256
  and `state_in_len` 0, and nothing else changes;
* with a run of `S.rl.len` bytes `c` pending, also the run written as the Spec's RLE1 encoder
  emits it: the block from `block[nblock]` holds `Bzip2.Spec.Rle1.pair c S.rl.len` (the run if
  `len < 4`, else four bytes `c` and the count byte `len - 4`), `nblock` holds
  `S.rl.block.size` plus its length, `blockCRC` holds the Spec's bitwise CRC
  (`Bzip2.Spec.Crc.crcUpdate`) of `len` more bytes `c` from `S.rl.crc`, and the flag `i` is set
  when `i = c`, or `i = len - 4` with `len ≥ 4`, or `S.rl.inUse[i]`; every other byte of every
  object unchanged. -/
theorem flush_RL_spec (E : Env) (hc : Callees E) {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Stream.Compress.State} (hroom : StackRoom E m 0) (h : Hyps E.glob m sb so bk bo os ob S)
    (fuel : Nat) :
    (S.rl.ch = none →
      (lifted E (fuel + 3) (.mem sb (so : Int))).run m = .ok ((), init_RL.after m sb so os)) ∧
    (∀ c, S.rl.ch = some c →
      (lifted E (fuel + 3) (.mem sb (so : Int))).run m =
        .ok ((), (m.set! sb { os with bytes := (init_RL.newBytes (add_pair_to_block.est os.bytes
          so (BitVec.ofNat 32 (S.rl.block.size + (Bzip2.Spec.Rle1.pair c S.rl.len).length))
          (fun i => i == c.toNat || (decide (4 ≤ S.rl.len) && i == S.rl.len - 4) ||
            S.rl.inUse[i]!)
          ((List.replicate S.rl.len c.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate
            S.rl.crc.toBitVec)) so) }).set! bk
        { ob with bytes := (add_pair_to_block.blk ob.bytes bo S.rl.block.size
          (S.rl.block.data.toList ++ Bzip2.Spec.Rle1.pair c S.rl.len)) })) := by
  refine ⟨fun hn => ?_, fun c hch => ?_⟩
  · rw [flush_RL_refines E hc hroom h fuel, ← mem_empty hn h.init (h.empty hn)]
  · rw [flush_RL_refines E hc hroom h fuel, after_eq_spec hch (h.pending c hch)]

end Bzip2.Bridge.Fn.flush_RL

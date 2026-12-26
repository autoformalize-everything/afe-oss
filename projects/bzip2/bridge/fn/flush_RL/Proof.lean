import fn.flush_RL.Stack
import fn.add_pair_to_block.Spec
import fn.init_RL.Spec

/-!
`flush_RL` (`bzlib.c:251-256`) reads `state_in_ch`, calls `add_pair_to_block`
when it is below 256, then calls `init_RL`. The hypotheses below describe both
the pending and empty-run states accepted by its real caller.
-/

namespace Bzip2.Bridge.Fn.flush_RL

open Bzip2.Bridge

/-- The EState fields needed for the branch and the two calls. -/
structure Hyps (E : Env) (m : Mem) (sb so : Nat) (o : Obj) where
  init : init_RL.Hyps m sb so o
  ch : BitVec 32
  ch_bytes : readBytes o.bytes (so + 92) 4 = encode 32 ch
  pending : ch.ult (256 : BitVec 32) = true →
    add_pair_to_block.Pre E.glob (add_pair_to_block.callArgs sb so) m

/-- The branch's load reads the encoded `state_in_ch`. -/
theorem gep_ch {E : Env} {m : Mem} {sb so : Nat} {o : Obj}
    (h : Hyps E m sb so o) :
    (gep (.mem sb (so : Int)) [92]).run m =
      .ok (.mem sb ((so + 92 : Nat) : Int), m) := by
  have hi := h.init
  rw [run_gep hi.obj hi.live (by have := hi.size; simp [inbounds]; omega)]
  simp

theorem read_ch {E : Env} {m : Mem} {sb so : Nat} {o : Obj}
    (h : Hyps E m sb so o) :
    (load 32 (.mem sb ((so + 92 : Nat) : Int)) 4).run m =
      .ok (Bits.ofBitVec h.ch, m) := by
  have hi := h.init
  apply run_load hi.obj hi.live (by omega) (by have := hi.size; omega)
    (by have := hi.align; omega)
  rw [Int.toNat_natCast, h.ch_bytes]
  exact add_pair_to_block.decode_encode32 _

/-- `add_pair_to_block` preserves the object fields needed by `init_RL`. -/
theorem init_after {E : Env} {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Bzip2.Oracle.Compress.Blocks.State} {c : UInt8}
    (h : add_pair_to_block.Hyps E.glob m sb so bk bo os ob S c) :
    ∃ os', init_RL.Hyps (add_pair_to_block.after m sb so bk bo os ob S) sb so os' := by
  refine ⟨_, add_pair_to_block.after_sb h, h.s_live, h.s_writable, h.s_align, ?_⟩
  simpa using (show so + 100 ≤ os.bytes.size by have := h.s_size; omega)

/-- The two calls have their proved interfaces and preserve stack room. -/
structure Callees (E : Env) : Prop where
  add : add_pair_to_block.Spec E (E.call "add_pair_to_block")
  init : init_RL.Spec E (E.call "init_RL")

theorem stackSize_set {m : Mem} {b : Nat} {o o' : Obj} (hb : m[b]? = some o)
    (hl : o'.live = o.live) (hk : o'.kind = o.kind) (hs : o'.bytes.size = o.bytes.size)
    (c : Nat) : Mem.stackSize (m.set! b o') c = Mem.stackSize m c := by
  unfold Mem.stackSize
  by_cases hbc : b = c
  · subst c
    have hlt : b < m.size := by
      rcases Nat.lt_or_ge b m.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hb
    rw [Array.set!, Array.getElem?_setIfInBounds_self_of_lt hlt, hb]
    simp [hl, hk, hs]
  · rw [Array.set!, Array.getElem?_setIfInBounds_ne hbc]

theorem after_room {E : Env} {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Bzip2.Oracle.Compress.Blocks.State} {c : UInt8}
    (h : add_pair_to_block.Hyps E.glob m sb so bk bo os ob S c)
    (hr : StackRoom E m 0) :
    StackRoom E (add_pair_to_block.after m sb so bk bo os ob S) 0 := by
  let os' : Obj := { os with bytes := (add_pair_to_block.est os.bytes so
    (BitVec.ofNat 32 (Bzip2.Oracle.Compress.Blocks.addPairToBlock S).block.size)
    (fun i => (Bzip2.Oracle.Compress.Blocks.addPairToBlock S).inUse[i]!)
    (Bzip2.Oracle.Compress.Blocks.addPairToBlock S).crc.toBitVec) }
  let ob' : Obj := { ob with bytes := (add_pair_to_block.blk ob.bytes bo S.block.size
    (Bzip2.Oracle.Compress.Blocks.addPairToBlock S).block.data.toList) }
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

/-- L1: on either branch, `flush_RL` returns without undefined behaviour. -/
theorem flush_RL_safe (E : Env) (hc : Callees E) (m : Mem) (sb so : Nat) (o : Obj)
    (hroom : StackRoom E m 0) (h : Hyps E m sb so o) :
    ∃ k, ∀ fuel, ∃ r m',
      (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok (r, m') := by
  have hg := gep_ch h
  have hr := read_ch h
  by_cases hp : h.ch.ult (256 : BitVec 32) = true
  · obtain ⟨r1, m1, hcall1, hpost1⟩ := hc.add _ _ hroom (h.pending hp)
    obtain ⟨sb', so', bk, bo, os, ob, S, c, hargs, ha⟩ := h.pending hp
    have hids : sb' = sb ∧ so' = so := by
      simpa [add_pair_to_block.callArgs] using hargs.symm
    have hsb := hids.1
    have hso := hids.2
    subst sb'
    subst so'
    obtain ⟨hr1, hm1⟩ := hpost1 sb so bk bo os ob S c rfl ha
    subst r1
    subst m1
    have hroom1 := after_room (E := E) ha hroom
    obtain ⟨os', hi⟩ := init_after (E := E) ha
    obtain ⟨r2, m2, hcall2, _⟩ := hc.init _ _ hroom1
      ⟨sb, so, os', rfl, hi⟩
    simp only [add_pair_to_block.callArgs, init_RL.callArgs] at hcall1 hcall2
    refine ⟨3, fun fuel => ⟨(), m2, ?_⟩⟩
    rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega]
    simp only [lifted, run_step_succ, step, bb, run_bind, hg, hr, bits_simp,
      Bits.run_branch, hp, ↓reduceIte, run_pure, bb3, hcall1, bb4, hcall2]
  · obtain ⟨r2, m2, hcall2, _⟩ := hc.init _ _ hroom
      ⟨sb, so, o, rfl, h.init⟩
    simp only [init_RL.callArgs] at hcall2
    refine ⟨2, fun fuel => ⟨(), m2, ?_⟩⟩
    rw [show fuel + 2 = fuel + 1 + 1 by omega]
    have hfalse : h.ch.ult (256 : BitVec 32) = false := Bool.eq_false_iff.mpr hp
    simp only [lifted, run_step_succ, step, bb, run_bind, hg, hr, bits_simp,
      Bits.run_branch, hfalse, Bool.false_eq_true, ↓reduceIte, run_pure, bb4, hcall2]

end Bzip2.Bridge.Fn.flush_RL

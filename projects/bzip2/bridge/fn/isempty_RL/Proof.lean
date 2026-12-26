import fn.isempty_RL.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Stream.Compress

/-!
# The pending run test in `bzlib.c:138-144`

The first branch compares an unsigned word with 256. Only a byte value leads
to the signed length comparison. In particular, the sentinel set at
`bzlib.c:133` needs no hypothesis about the length field.
-/

namespace Bzip2.Bridge.Fn.isempty_RL

open Bzip2.Bridge Bzip2.Oracle.Stream.Compress

def charWord : Option UInt8 → BitVec 32
  | none => 256
  | some c => BitVec.ofNat 32 c.toNat

/-- The part of the Oracle state read through the pointer at byte `off` of object `b`. -/
structure Hyps (m : Mem) (b off : Nat) (obj : Obj) (s : State) : Prop where
  object : m[b]? = some obj
  live : obj.live = true
  chSize : off + 96 ≤ obj.bytes.size
  chAlign : off % 4 = 0
  ch : decode 32 (readBytes obj.bytes (off + 92) 4) = some (charWord s.rl.ch)
  len : s.rl.ch.isSome → off + 100 ≤ obj.bytes.size ∧ off % 8 = 0 ∧
    s.rl.len < 2 ^ 31 ∧
    decode 32 (readBytes obj.bytes (off + 96) 4) = some (BitVec.ofNat 32 s.rl.len)

private theorem char_test (ch : Option UInt8) :
    (charWord ch).ult 256 = ch.isSome := by
  cases ch with
  | none => decide
  | some c =>
    have := c.toNat_lt
    simp [charWord, BitVec.ult]
    omega

private theorem len_test (n : Nat) (hn : n < 2 ^ 31) :
    (0 : BitVec 32).slt (BitVec.ofNat 32 n) = decide (0 < n) := by
  rw [BitVec.slt, show (0 : BitVec 32).toInt = 0 by rfl,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  split <;> simp
  omega

/-- Four blocks suffice in every case. The byte encodes the Oracle's answer
and the entire memory is unchanged. -/
theorem isempty_RL_refines (E : Env) {m : Mem} {b off : Nat} {obj : Obj} {s : State}
    (_hs : StackRoom E m 0) (h : Hyps m b off obj s) (fuel : Nat) :
    (lifted E (fuel + 4) (.mem b off)).run m =
      .ok (if s.rlEmpty then 1 else 0, m) := by
  have hsize := h.chSize
  have halign := h.chAlign
  have gc := run_gep (o := off) (ds := [92]) h.object h.live
    (by simp [inbounds]; omega)
  have lc : (load 32 (.mem b (off + 92)) 4).run m = .ok (charWord s.rl.ch, m) := by
    apply run_load h.object h.live (by omega) (by omega) (by omega)
    rw [show ((off : Int) + 92).toNat = off + 92 by omega]
    exact h.ch
  rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, run_bind, gc, List.sum_singleton, lc,
    bits_simp, char_test, Bits.run_branch]
  cases hc : s.rl.ch with
  | none =>
    rw [State.rlEmpty, hc]
    rfl
  | some c =>
    obtain ⟨hsz, ha, hn, hd⟩ := h.len (by simp [hc])
    have gl := run_gep (o := off) (ds := [96]) h.object h.live
      (by simp [inbounds]; omega)
    have ll : (load 32 (.mem b (off + 96)) 8).run m =
        .ok (BitVec.ofNat 32 s.rl.len, m) := by
      apply run_load h.object h.live (by omega) (by omega) (by omega)
      rw [show ((off : Int) + 96).toNat = off + 96 by omega]
      exact hd
    simp only [Option.isSome_some, ↓reduceIte, run_pure, bb3,
      run_bind, gl, List.sum_singleton, ll, bits_simp, len_test _ hn, Bits.run_branch,
      State.rlEmpty, hc, Option.isNone_some, Bool.false_or]
    by_cases hz : s.rl.len = 0
    · rw [hz]
      rfl
    · rw [decide_eq_true (Nat.pos_of_ne_zero hz), show (s.rl.len == 0) = false by simp [hz]]
      rfl

end Bzip2.Bridge.Fn.isempty_RL

import fn.bsPutUInt32.Lifted
import fn.bsW.Spec
import fn.bsPutUInt32.Stack
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.bsPutUInt32

open Bzip2.Bridge

/-- The four arguments passed to `bsW`, in high-byte-first order. -/
def byte (u : UInt32) (shift : Nat) : UInt32 :=
  UInt32.ofBitVec (((u.toBitVec >>> shift).setWidth 64 &&& (255 : BitVec 64)).setWidth 32)

theorem byte_lt (u : UInt32) (shift : Nat) : (byte u shift).toNat < 2 ^ 8 := by
  unfold byte
  rw [UInt32.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_and]
  have h := Nat.and_le_right (n := ((u.toBitVec >>> shift).setWidth 64).toNat)
    (m := (255 : BitVec 64).toNat)
  have hp : (255 : BitVec 64).toNat = 255 := by decide
  omega

/-- The state observed at the entry to each call to `bsW`. -/
structure State where
  m : Mem
  sb : Nat
  so : Nat
  zb : Nat
  zo : Nat
  os : Obj
  oz : Obj
  Z : List UInt8
  buff : BitVec 32
  live : Nat

def next (s : State) (v : UInt32) : State where
  m := bsW.after s.m s.sb s.so s.zb s.zo s.os s.oz s.Z s.buff s.live 8 v
  sb := s.sb
  so := s.so
  zb := s.zb
  zo := s.zo
  os := { s.os with bytes := (bsW.est s.os.bytes s.so
    (BitVec.ofNat 32 (bsW.newZ s.Z s.buff s.live).length)
    (bsW.newBuff s.buff s.live 8 v) (BitVec.ofNat 32 (s.live % 8 + 8))) }
  oz := { s.oz with bytes := (bsW.zbk s.oz.bytes s.zo s.Z.length
    (bsW.newZ s.Z s.buff s.live)) }
  Z := bsW.newZ s.Z s.buff s.live
  buff := bsW.newBuff s.buff s.live 8 v
  live := s.live % 8 + 8

def writer (s : State) : Bzip2.Oracle.BitIO.BitWriter := bsW.writer s.Z s.buff s.live

def Ready (E : Env) (s : State) (v : UInt32) : Prop :=
  StackRoom E s.m 0 ∧ bsW.Hyps s.m s.sb s.so s.zb s.zo s.os s.oz s.Z s.buff s.live 8 v

theorem next_room (E : Env) (s : State) (v : UInt32)
    (h : bsW.Hyps s.m s.sb s.so s.zb s.zo s.os s.oz s.Z s.buff s.live 8 v)
    (hs : StackRoom E s.m 0) : StackRoom E (next s v).m 0 := by
  unfold StackRoom at hs ⊢
  have heq : Mem.stackUse (next s v).m = Mem.stackUse s.m := by
    apply Mem.stackUse_congr
    intro b
    unfold Mem.stackSize
    by_cases hb : b = s.sb
    · subst b
      simp only [next]
      rw [bsW.after_sb h]
      simp [Mem.stackSize, h.s_obj]
    · by_cases hz : b = s.zb
      · subst b
        simp only [next]
        rw [bsW.after_zb h]
        simp [Mem.stackSize, h.z_obj]
      · simp only [next]
        rw [bsW.after_ne hb hz]
  omega

/-- The writer assumptions at each of the four call sites. -/
def Chain (s : State) (u : UInt32) : Prop :=
  let s1 := next s (byte u 24)
  let s2 := next s1 (byte u 16)
  let s3 := next s2 (byte u 8)
  bsW.Hyps s.m s.sb s.so s.zb s.zo s.os s.oz s.Z s.buff s.live 8 (byte u 24) ∧
    bsW.Hyps s1.m s1.sb s1.so s1.zb s1.zo s1.os s1.oz s1.Z s1.buff s1.live 8
      (byte u 16) ∧
    bsW.Hyps s2.m s2.sb s2.so s2.zb s2.zo s2.os s2.oz s2.Z s2.buff s2.live 8
      (byte u 8) ∧
    bsW.Hyps s3.m s3.sb s3.so s3.zb s3.zo s3.os s3.oz s3.Z s3.buff s3.live 8
      (byte u 0)

theorem call_run (E : Env) (hc : bsW.Spec E (E.call "bsW")) (s : State) (v : UInt32)
    (h : Ready E s v) :
    (E.call "bsW" (bsW.callArgs s.sb s.so 8 v)).run s.m =
      .ok (.void, (next s v).m) := by
  obtain ⟨r, m', hr, hp⟩ := hc _ _ h.1 ⟨s.sb, s.so, s.zb, s.zo, s.os, s.oz,
    s.Z, s.buff, s.live, 8, v, rfl, h.2⟩
  obtain ⟨rfl, rfl⟩ := hp _ _ _ _ _ _ _ _ _ _ _ rfl h.2
  exact hr

theorem writer_next (E : Env) (s : State) (v : UInt32) (h : Ready E s v) :
    writer (next s v) = (writer s).writeBits 8 v := by
  exact bsW.writer_after h.2

private theorem args (s : State) (u : UInt32) (k : Nat) :
    bsW.callArgs s.sb s.so 8 (byte u k) =
      [.ptr (.mem s.sb s.so), .int 32 (Bits.ofBitVec (8 : BitVec 32)),
        .int 32 (Bits.ofBitVec (((u.toBitVec >>> k).setWidth 64 &&&
          (255 : BitVec 64)).setWidth 32))] := by
  rfl

theorem run_chain (E : Env) (hc : bsW.Spec E (E.call "bsW")) (s : State) (u : UInt32)
    (hs : StackRoom E s.m 0) (h : Chain s u) (fuel : Nat) :
    (lifted E (fuel + 1) (.mem s.sb s.so) u.toBitVec).run s.m =
      .ok ((), (next (next (next (next s (byte u 24)) (byte u 16))
        (byte u 8)) (byte u 0)).m) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hs1 := next_room E s (byte u 24) h0 hs
  have hs2 := next_room E (next s (byte u 24)) (byte u 16) h1 hs1
  have hs3 := next_room E (next (next s (byte u 24)) (byte u 16)) (byte u 8) h2 hs2
  have c0 := call_run E hc s (byte u 24) ⟨hs, h0⟩
  have c1 := call_run E hc (next s (byte u 24)) (byte u 16) ⟨hs1, h1⟩
  have c2 := call_run E hc (next (next s (byte u 24)) (byte u 16)) (byte u 8) ⟨hs2, h2⟩
  have c3 := call_run E hc (next (next (next s (byte u 24)) (byte u 16))
    (byte u 8)) (byte u 0) ⟨hs3, h3⟩
  simp only [lifted, run_step_succ, step, bb, run_bind,
    run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
    run_lshr (show (16 : BitVec 32).toNat < 32 by decide),
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide),
    show (24 : BitVec 32).toNat = 24 by decide,
    show (16 : BitVec 32).toNat = 16 by decide,
    show (8 : BitVec 32).toNat = 8 by decide,
    bits_simp]
  rw [args] at c0 c1 c2 c3
  dsimp only [next, State.m, State.sb, State.so] at c1 c2 c3 ⊢
  rw [c0]
  dsimp only
  dsimp only [next, State.m, State.sb, State.so]
  rw [c1]
  dsimp only
  try dsimp only [next, State.m, State.sb, State.so]
  rw [c2]
  dsimp only
  try dsimp only [next, State.m, State.sb, State.so]
  simp only [BitVec.ushiftRight_zero] at c3
  rw [c3]
  simp only [run_pure]

/-- The four calls in `compress.c:85-88` return under the writer assumptions of their
successive states. The sole block needs one unit of fuel. -/
theorem bsPutUInt32_safe (E : Env) (hc : bsW.Spec E (E.call "bsW")) (s : State)
    (u : UInt32) (hs : StackRoom E s.m 0) (h : Chain s u) :
    ∃ k, ∀ fuel, ∃ (r : Unit) (m' : Mem),
      (lifted E (fuel + k) (.mem s.sb s.so) u.toBitVec).run s.m = .ok (r, m') := by
  refine ⟨1, fun fuel => ⟨(), (next (next (next (next s (byte u 24)) (byte u 16))
    (byte u 8)) (byte u 0)).m, ?_⟩⟩
  exact run_chain E hc s u hs h fuel

end Bzip2.Bridge.Fn.bsPutUInt32

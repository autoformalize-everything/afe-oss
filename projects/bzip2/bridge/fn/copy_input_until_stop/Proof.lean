import fn.copy_input_until_stop.Stack
import Bzip2.Bridge.Proofs.Ops
import fn.add_pair_to_block.Mem

/-! Reusable proofs for the loop's immediate stop at a full block (`bzlib.c:298`, `bzlib.c:314`). -/

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge

private theorem gep_field {m : Mem} {b o d : Nat} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (hs : o + d ≤ obj.bytes.size) :
    (gep (.mem b (o : Int)) [(d : Int)]).run m =
      .ok (.mem b ((o + d : Nat) : Int), m) := by
  rw [run_gep h hl (by simp [inbounds]; omega)]
  simp

private theorem load_field {m : Mem} {b o al : Nat} {obj : Obj} {v : BitVec 32}
    (h : m[b]? = some obj) (hl : obj.live = true)
    (hs : o + 4 ≤ obj.bytes.size) (ha : o % al = 0)
    (hv : readBytes obj.bytes o 4 = encode 32 v) :
    (load 32 (.mem b (o : Int)) al).run m = .ok (Bits.ofBitVec v, m) :=
  run_load h hl (by omega) (by norm_num; omega) (by exact_mod_cast ha)
    (by rw [Int.toNat_natCast]; norm_num; rw [hv]; exact add_pair_to_block.decode_encode32 v)

private theorem toInt_ofNat32 (a : Nat) (h : a < 2 ^ 31) :
    (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

private theorem sle_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

/-- The EState fields read before either loop tests the stream. -/
structure FullBlock (m : Mem) (b o : Nat) (obj : Obj) (mode nblock limit : Nat) : Prop where
  object : m[b]? = some obj
  live : obj.live = true
  size : o + 116 ≤ obj.bytes.size
  aligned : o % 8 = 0
  mode_lt : mode < 2 ^ 32
  nblock_lt : nblock < 2 ^ 31
  limit_lt : limit < 2 ^ 31
  full : limit ≤ nblock
  mode_bytes : readBytes obj.bytes (o + 8) 4 = encode 32 (BitVec.ofNat 32 mode)
  nblock_bytes : readBytes obj.bytes (o + 108) 4 = encode 32 (BitVec.ofNat 32 nblock)
  limit_bytes : readBytes obj.bytes (o + 112) 4 = encode 32 (BitVec.ofNat 32 limit)

/-- A full block returns false without reading `s->strm`, in either mode. -/
theorem full_block_returns (E : Env) (m : Mem) (b o : Nat) (obj : Obj)
    (mode nblock limit : Nat) (_hs : StackRoom E m 0)
    (h : FullBlock m b o obj mode nblock limit) (fuel : Nat) (hf : 3 ≤ fuel) :
    (lifted E fuel (.mem b (o : Int))).run m = .ok ((0 : BitVec 8), m) := by
  have hsize := h.size
  have halign := h.aligned
  have gm := gep_field (b := b) (o := o) (d := 8) h.object h.live (by omega)
  have lm := load_field (b := b) (o := o + 8) (al := 8) h.object h.live
    (by omega) (by omega) h.mode_bytes
  have gn := gep_field (b := b) (o := o) (d := 108) h.object h.live (by omega)
  have ln := load_field (b := b) (o := o + 108) (al := 4) h.object h.live
    (by omega) (by omega) h.nblock_bytes
  have gx := gep_field (b := b) (o := o) (d := 112) h.object h.live (by omega)
  have lx := load_field (b := b) (o := o + 112) (al := 8) h.object h.live
    (by omega) (by omega) h.limit_bytes
  simp only [Nat.cast_ofNat] at gm gn gx
  have hsle := sle_ofNat32 limit nblock h.limit_lt h.nblock_lt
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 + 1 := ⟨fuel - 3, by omega⟩
  unfold lifted
  rw [run_step_succ]
  simp only [step, bb, run_bind, gm, lm, bits_simp, Bits.run_branch]
  by_cases hm : (BitVec.ofNat 32 mode) == (2 : BitVec 32)
  · simp only [hm, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [step, bb4, run_bind, gn, ln, gx, lx, bits_simp, Bits.run_branch,
      hsle, h.full, decide_true, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [step, bb233, run_pure, bits_simp]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [step, bb115, run_bind, gn, ln, gx, lx, bits_simp, Bits.run_branch,
      hsle, h.full, decide_true, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [step, bb233, run_pure, bits_simp]

end Bzip2.Bridge.Fn.copy_input_until_stop

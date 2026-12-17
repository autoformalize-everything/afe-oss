import unRLE_obuf_to_output_FAST.Fields

/-!
# `unRLE_obuf_to_output_FAST`: running a node's code with `simp`

A node's denotation (after `un_denote`) is a chain of loads and stores in `PoisonOr`. With the
lemmas here, `simp` runs the chain: a load at a constant offset `k` from a pointer is `rdB` there
(`load_add`), a store is `wrB` (`store_add`), and a read after stores is the value stored or the
value before (`rd_wr_same`, `rd_wr_disj`). The side conditions (the bits are inside a live block,
two ranges do not overlap, an offset does not wrap) are proved by `un_disch` from `Ctx.Ok` and
`M`. `un_run` is the `simp` call.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

/-- A load at byte `k` from `⟨b, o⟩`. -/
theorem load_add {s : GlobalState} {b : BlockId} {o : BitVec 64} {w : Nat} (k : Nat)
    (h : o.toNat + (OfNat.ofNat k : Nat) < 2 ^ 64)
    (hin : InB s b (8 * (o.toNat + (OfNat.ofNat k : Nat))) w) :
    (liftM (SLLVM.load (PoisonOr.value (⟨b, o + BitVec.ofInt 64 (no_index (OfNat.ofNat k : Int))⟩ : Pointer))
      w) : EffectM (LLVM.IntW w)) s =
      .value (.value (rdB s b (8 * (o.toNat + (OfNat.ofNat k : Nat))) w), s) := by
  have e := toNat_add_lit' o k h
  rw [load_rd (by rw [e]; exact hin), e]
  rfl

/-- A store at byte `k` from `⟨b, o⟩`. -/
theorem store_add {s : GlobalState} {b : BlockId} {o : BitVec 64} {w : Nat} (k : Nat)
    (v : BitVec w) (h : o.toNat + (OfNat.ofNat k : Nat) < 2 ^ 64)
    (hin : InB s b (8 * (o.toNat + (OfNat.ofNat k : Nat))) w) :
    (liftM (SLLVM.store (PoisonOr.value (⟨b, o + BitVec.ofInt 64 (no_index (OfNat.ofNat k : Int))⟩ :
      Pointer)) (PoisonOr.value v)) : EffectM Unit) s =
      .value ((), wrB s b (8 * (o.toNat + (OfNat.ofNat k : Nat))) v) := by
  have e := toNat_add_lit' o k h
  rw [store_wr v (by rw [e]; exact hin), e]
  rfl

/-- A load of `s->strm`, at `ps` itself. -/
theorem load_ps {c : Ctx} {s : GlobalState} (hin : InB s c.ps.id (8 * c.ps.offset.toNat) 64) :
    (liftM (SLLVM.load (PoisonOr.value c.ps) 64) : EffectM (LLVM.IntW 64)) s =
      .value (.value (rdB s c.ps.id (8 * c.ps.offset.toNat) 64), s) :=
  load_rd hin

theorem Const.inD0 {c : Ctx} {rb : BitVec 8} {s : GlobalState} (hK : Const c rb s) :
    InB s c.ps.id (8 * c.ps.offset.toNat) 64 :=
  hK.inD.mono (by omega) (by omega)

theorem ite_toNat32 (p : Prop) [Decidable p] (a b : Int) :
    (if p then BitVec.ofInt 32 a else BitVec.ofInt 32 b).toNat =
      if p then (BitVec.ofInt 32 a).toNat else (BitVec.ofInt 32 b).toNat := by
  split <;> rfl

/-- The side conditions of the `simp` run of a node: offsets that do not wrap (`omega`), bits
inside the live ranges of `Const` (after `InB_wr`), and ranges that do not overlap (`disj`). -/
macro "un_disch" hc:term "," hM:term : tactic => `(tactic| first
  | assumption
  | omega
  | ((try simp only [InB_wr]); first
      | exact ($hM).k.inD0
      | (refine ($hM).k.inD' _ _ ?_; omega)
      | (refine ($hM).k.inZ' _ _ ?_ ?_ <;> omega)
      | (refine ($hM).k.inO' _ ?_; omega)
      | (refine (($hM).k.tt _ ?_).1; omega)
      | (refine (($hM).k.crc _ ?_).1; omega)
      | (refine (($hM).k.rn _ ?_).1; omega))
  | disj $hc)

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

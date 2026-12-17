import unRLE_obuf_to_output_FAST.FastTop

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop's inner loop (nodes 1 to 7)

The randomised loop (`bzlib.c:540-587`, nodes 1 to 39) works on the `DState` and `bz_stream`
fields themselves. `Fr c f0 r lo hi` is the memory's fields holding the registers `r` (the mask's
state with the walk), the bytes `r.out` written, and the counters `total_out` at `lo` and `hi`.

Nodes here: 1 `bb34` (the top of `while (True)`), 2 `bb35` (`if (s->strm->avail_out == 0) return
False;`, `bzlib.c:545`), 3 (`if (s->state_out_len == 0) break;`, `bzlib.c:546`), 4 (one byte,
`bzlib.c:547-552`), 5 and 6 (`if (s->strm->total_out_lo32 == 0) s->strm->total_out_hi32++;`,
`bzlib.c:553`), 7 (back to 2). Proved here: nodes 1 to 3. Node 4's proof (the byte, the CRC and
the five stores) elaborates, but the kernel stops on it with "deep recursion detected" (see the
results record), so it is not here yet.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The fields while the randomised loop runs. -/
def Fr (c : Ctx) (f0 : Fl) (r : Regs) (lo hi : BitVec 32) : Fl :=
  { f0 with
    ch := r.ch.toBitVec
    len := BitVec.ofNat 32 r.len
    rn := BitVec.ofNat 32 r.walk.rand.rNToGo
    rp := BitVec.ofNat 32 r.walk.rand.rTPos
    tp := BitVec.ofNat 32 r.walk.tPos
    k0 := BitVec.ofNat 32 r.k0.toNat
    used := BitVec.ofNat 32 r.walk.used
    crc := r.crc.toBitVec
    next := enc (outp c r.out.size)
    avail := BitVec.ofNat 32 r.avail
    lo := lo
    hi := hi
    out := r.out }

/-- The slots the randomised loop reads and never writes: `s` and the two tables. -/
structure RK (c : Ctx) (st : St) : Prop where
  s0 : st 0 = PoisonOr.value c.ps
  tbl : st 62 = PoisonOr.value c.pc
  rn : st 63 = PoisonOr.value c.pr

theorem RK.keep {c : Ctx} {st st' : St} {l : List Nat} (h : RK c st) (hk : Keeps st st' l)
    (hl : 0 ∉ l ∧ 62 ∉ l ∧ 63 ∉ l) : RK c st' :=
  ⟨(hk.get hl.1).trans h.s0, (hk.get hl.2.1).trans h.tbl, (hk.get hl.2.2).trans h.rn⟩

/-- `un_run` with more lemmas. -/
syntax "un_run2 " term:max "," term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| un_run2 $hc, $hM [$hs,*]) => `(tactic|
  simp (disch := un_disch $hc, $hM) only [PoisonOr.value_bind, ptradd_val, hvector_head_cons,
    hvector_tail_cons, getOrUB_value, write_nil, load_ps, load_add, store_add, rd_wr_same,
    rd_wr_disj, pure_st, intToPtr_enc ($hc).ez, intToPtr_enc ($hc).et, ($hM).k.strm,
    ($hM).k.ttp, ($hM).k.rnd, ($hM).k.bs, ($hM).k.nb, ($hM).ch, ($hM).len, ($hM).rn, ($hM).rp,
    ($hM).tp, ($hM).k0, ($hM).used, ($hM).crc, ($hM).next, ($hM).avail, ($hM).lo, ($hM).hi,
    BitVec.toNat_ofInt, Int.reducePow, Int.reduceMod, Int.reduceToNat, $hs,*])

section
variable {c : Ctx} {rb : BitVec 8} {s : GlobalState}

/-- `ld_crc`, `ld_tt` and `ld_rn` with the address as `un_run` leaves it (`ptradd_val`). -/
theorem ld_crc' (hc : c.Ok) (hK : Const c rb s) (crc : UInt32) (ch : UInt8) :
    (liftM (SLLVM.load (PoisonOr.value (⟨c.pc.id, c.pc.offset +
      BitVec.zeroExtend 64 (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
        BitVec.zeroExtend 32 ch.toBitVec) * BitVec.ofInt 64 4⟩ : Pointer)) 32) :
      EffectM (LLVM.IntW 32)) s =
      .value (.value (Bzip2.Oracle.Crc.table[(crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
          BitVec.zeroExtend 32 ch.toBitVec).toNat]!).toBitVec, s) :=
  ld_crc hc hK crc ch

theorem ld_tt' (hc : c.Ok) (hK : Const c rb s) (i : Nat) (hi : i < c.tt.size) (h32 : i < 2 ^ 32) :
    (liftM (SLLVM.load (PoisonOr.value (⟨c.pt.id, c.pt.offset +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 i) * BitVec.ofInt 64 4⟩ : Pointer)) 32) :
      EffectM (LLVM.IntW 32)) s = .value (.value (c.tt[i]!).toBitVec, s) :=
  ld_tt hc hK i hi h32

theorem ld_rn' (hc : c.Ok) (hK : Const c rb s) (j : Nat) (hj : j < 512) :
    (liftM (SLLVM.load (PoisonOr.value (⟨c.pr.id, c.pr.offset +
      BitVec.signExtend 64 (BitVec.ofNat 32 j) * BitVec.ofInt 64 4⟩ : Pointer)) 32) :
      EffectM (LLVM.IntW 32)) s =
      .value (.value (BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[j]!), s) :=
  ld_rn hc hK j hj

end

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {f0 : Fl} {r : Regs} {lo hi : BitVec 32}

/-- Node 1, `bb34`: the top of `while (True)` (`bzlib.c:542`). -/
theorem r1 (k : Ends env 2 st s Q) : Ends env 1 st s Q := by
  un_step 1 []
  un_br [write_nil]
  exact k

/-- Node 2, `bb35`: `if (s->strm->avail_out == 0) return False;` (`bzlib.c:545`). -/
theorem r2 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st) (hav : r.avail < 2 ^ 32)
    (k67 : r.avail = 0 → ∀ st', st' 35 = PoisonOr.value (BitVec.ofInt 8 0) →
      Keeps st st' [35] → Ends env 67 st' s Q)
    (k3 : r.avail ≠ 0 → ∀ st', Keeps st st' [35] → Ends env 3 st' s Q) :
    Ends env 2 st s Q := by
  un_step 2 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  by_cases h : r.avail = 0
  · un_br [eq32_0 _ hav, beq32_0 _ hav, eq_true h]
    exact k67 h _ (by un_slot) (keeps_write _ _ _)
  · un_br [eq32_0 _ hav, beq32_0 _ hav, eq_false h]
    exact k3 h _ (keeps_write _ _ _)

/-- Node 3: `if (s->state_out_len == 0) break;` (`bzlib.c:546`). -/
theorem r3 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st) (hl : r.len < 2 ^ 31)
    (k8 : r.len = 0 → Ends env 8 st s Q) (k4 : r.len ≠ 0 → Ends env 4 st s Q) :
    Ends env 3 st s Q := by
  un_step 3 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  by_cases h : r.len = 0
  · un_br [eq32_0 r.len (by omega), beq32_0 r.len (by omega), eq_true h]
    exact k8 h
  · un_br [eq32_0 r.len (by omega), beq32_0 r.len (by omega), eq_false h]
    exact k4 h

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

import unRLE_obuf_to_output_FAST.FastTop

/-!
# `unRLE_obuf_to_output_FAST`: the randomised loop's inner loop (nodes 1 to 7)

The randomised loop (`bzlib.c:540-587`, nodes 1 to 39) works on the `DState` and `bz_stream`
fields themselves. `Fr c f0 r lo hi` is the memory's fields holding the registers `r` (the mask's
state with the walk), the bytes `r.out` written, and the counters `total_out` at `lo` and `hi`.

Nodes here: 1 `bb34` (the top of `while (True)`), 2 `bb35` (`if (s->strm->avail_out == 0) return
False;`, `bzlib.c:545`), 3 (`if (s->state_out_len == 0) break;`, `bzlib.c:546`), 4 (one byte,
`bzlib.c:547-552`), 5 and 6 (`if (s->strm->total_out_lo32 == 0) s->strm->total_out_hi32++;`,
`bzlib.c:553`), 7 (back to 2). `rinner` is the inner loop, by induction on the bytes it writes.

`un_run2` rewrites with `value_bind_p`, a copy of `PoisonOr.value_bind` whose proof is not `rfl`.
With the `rfl` lemma `simp` records no step for a `bind` it removes, and the kernel then has to
see that the node's code before the step is the code after it by unfolding: on node 4 that check
unfolds the stores still to come and stops with "deep recursion detected".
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


/-- `PoisonOr.value_bind` with a proof that is not `rfl`: `simp` then records the step. -/
theorem value_bind_p {α β : Type} (a : α) (f : α → PoisonOr β) :
    (PoisonOr.value a >>= f) = f a := by rw [PoisonOr.value_bind]

/-- `un_run` with more lemmas. -/
syntax "un_run2 " term:max "," term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| un_run2 $hc, $hM [$hs,*]) => `(tactic|
  simp (disch := un_disch $hc, $hM) only [value_bind_p, ptradd_val, hvector_head_cons,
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Node 4, `bb40`: one byte of the run, `*(s->strm->next_out) = s->state_out_ch;
BZ_UPDATE_CRC(…); s->state_out_len--; s->strm->next_out++; s->strm->avail_out--;
s->strm->total_out_lo32++;` (`bzlib.c:547-552`). -/
theorem r4 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (hroom : r.out.size + r.avail ≤ c.av) (hav : 0 < r.avail) (hav' : r.avail < 2 ^ 32)
    (hlen : 0 < r.len) (hlen' : r.len < 2 ^ 31)
    (k : ∀ st' s', st' 36 = PoisonOr.value (⟨c.pz.id, c.pz.offset + BitVec.ofInt 64 36⟩ : Pointer) →
      Keeps st st' [36] →
      M c rb s0 s' (Fr c f0 (r.write 1) (lo + BitVec.ofInt 32 1) hi) → Ends env 5 st' s' Q) :
    Ends env 4 st s Q := by
  have hn : r.out.size < c.av := by omega
  have hM' : M c rb s0 (wrB s c.po.id (8 * (c.po.offset.toNat + r.out.size)) r.ch.toBitVec)
      { Fr c f0 r lo hi with out := r.out.push r.ch } := hM.wr_out hc r.ch hn
  un_step 4 [hK.s0, hK.tbl]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr, intToPtr_enc (outp_enc hc (Nat.le_of_lt hn)), stO hc hM.k _ hn,
    ge32_24, ge32_8, ite_false, Bool.false_eq_true, ↓reduceIte, ld_crc' hc hM'.k r.crc r.ch,
    crc_bits, saddOverflow_m1 r.len (by omega) hlen', sub_one32 r.len (by omega) (by omega),
    sub_one32 r.avail (by omega) (by omega), outp_succ', outp_succ,
    ptrToInt_enc (outp_enc hc (show r.out.size + 1 ≤ c.av by omega))]
  have hM6 := ((((hM'.wr_crc hc (Crc.updateByte r.crc r.ch).toBitVec).wr_len hc
    (BitVec.ofNat 32 (r.len - 1))).wr_next hc (enc (outp c (r.out.size + 1)))).wr_avail hc
    (BitVec.ofNat 32 (r.avail - 1))).wr_lo hc (lo + BitVec.ofInt 32 1)
  un_br [Nat.reducePow, Nat.cast_ofNat]
  refine k _ _ (by un_slot) (keeps_write _ _ _) ?_
  simpa only [Fr, Regs.write_one, ByteArray.size_push] using hM6


/-- Node 5, `bb47`: `if (s->strm->total_out_lo32 == 0)` (`bzlib.c:553`). -/
theorem r5 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi))
    (h36 : st 36 = PoisonOr.value (⟨c.pz.id, c.pz.offset + BitVec.ofInt 64 36⟩ : Pointer))
    (k6 : lo = BitVec.ofInt 32 0 → Ends env 6 st s Q)
    (k7 : lo ≠ BitVec.ofInt 32 0 → Ends env 7 st s Q) :
    Ends env 5 st s Q := by
  un_step 5 [h36]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  by_cases h : lo = BitVec.ofInt 32 0
  · un_br [h, beq_self_eq_true, eq_self_iff_true, write_nil]
    exact k6 h
  · un_br [h, beq_eq_false_iff_ne.mpr h, write_nil]
    exact k7 h

/-- Node 6, `bb92`: `s->strm->total_out_hi32++` (`bzlib.c:553`). -/
theorem r6 (hc : c.Ok) (hM : M c rb s0 s (Fr c f0 r lo hi)) (hK : RK c st)
    (k : ∀ s', M c rb s0 s' (Fr c f0 r lo (hi + BitVec.ofInt 32 1)) → Ends env 7 st s' Q) :
    Ends env 6 st s Q := by
  un_step 6 [hK.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run2 hc, hM [Fr]
  exact k _ (hM.wr_hi hc _)

/-- Node 7, `bb98`: back to the top of the inner loop (`bzlib.c:544`). -/
theorem r7 (k : Ends env 2 st s Q) : Ends env 7 st s Q := by
  un_step 7 []
  un_br [write_nil]
  exact k

/-- The inner loop (`bzlib.c:544-554`, nodes 2 to 7) from node 2: it writes
`min r.len r.avail` bytes, then returns `False` (node 67) if there is no room left, or goes on
to node 8. `total_out` is left free. -/
theorem rinner (hc : c.Ok) (n : Nat) : ∀ (r : Regs) (st : St) (s : GlobalState) (lo hi : BitVec 32),
    r.len = n → M c rb s0 s (Fr c f0 r lo hi) → RK c st → r.out.size + r.avail ≤ c.av →
    r.avail < 2 ^ 32 → r.len < 2 ^ 31 →
    (∀ st' s' lo' hi', RK c st' → (r.write (min r.len r.avail)).avail = 0 →
      st' 35 = PoisonOr.value (BitVec.ofInt 8 0) →
      M c rb s0 s' (Fr c f0 (r.write (min r.len r.avail)) lo' hi') → Ends env 67 st' s' Q) →
    (∀ st' s' lo' hi', RK c st' → (r.write (min r.len r.avail)).avail ≠ 0 →
      (r.write (min r.len r.avail)).len = 0 →
      M c rb s0 s' (Fr c f0 (r.write (min r.len r.avail)) lo' hi') → Ends env 8 st' s' Q) →
    Ends env 2 st s Q := by
  induction n with
  | zero =>
    intro r st s lo hi hn hM hK hroom hav hl k67 k8
    have e : min r.len r.avail = 0 := by omega
    rw [e, Regs.write_zero] at k67 k8
    refine r2 hc hM hK hav (fun h0 st' h35 hk => k67 st' s lo hi (hK.keep hk (by decide)) h0 h35 hM)
      (fun h0 st' hk => ?_)
    exact r3 hc hM (hK.keep hk (by decide)) hl
      (fun _ => k8 st' s lo hi (hK.keep hk (by decide)) h0 hn hM) (fun h => absurd hn h)
  | succ m ih =>
    intro r st s lo hi hn hM hK hroom hav hl k67 k8
    refine r2 hc hM hK hav (fun h0 st' h35 hk => ?_) (fun h0 st' hk => ?_)
    · have e : min r.len r.avail = 0 := by omega
      rw [e, Regs.write_zero] at k67
      exact k67 st' s lo hi (hK.keep hk (by decide)) h0 h35 hM
    · have hK1 := hK.keep hk (by decide)
      refine r3 hc hM hK1 hl (fun h => absurd h (by omega)) (fun _ => ?_)
      refine r4 hc hM hK1 hroom (by omega) hav (by omega) hl (fun st2 s2 h36 hk2 hM2 => ?_)
      have hK2 := hK1.keep hk2 (by decide)
      have e : min r.len r.avail = min (r.write 1).len (r.write 1).avail + 1 := by
        simp only [Regs.write_one]; omega
      have go : ∀ s3 lo3 hi3, M c rb s0 s3 (Fr c f0 (r.write 1) lo3 hi3) → Ends env 2 st2 s3 Q :=
        fun s3 lo3 hi3 hM3 => ih (r.write 1) st2 s3 lo3 hi3
          (by simp only [Regs.write_one]; omega) hM3 hK2
          (by rw [Regs.write_size]; simp only [Regs.write_one]; omega)
          (by simp only [Regs.write_one]; omega) (by simp only [Regs.write_one]; omega)
          (fun st' s' lo' hi' hK' h0' h35' hM' => by
            rw [Regs.write_succ, ← e] at h0' hM'
            exact k67 st' s' lo' hi' hK' h0' h35' hM')
          (fun st' s' lo' hi' hK' h0' hl' hM' => by
            rw [Regs.write_succ, ← e] at h0' hl' hM'
            exact k8 st' s' lo' hi' hK' h0' hl' hM')
      exact r5 hc hM2 h36 (fun _ => r6 hc hM2 hK2 (fun s3 hM3 => r7 (go s3 _ _ hM3)))
        (fun _ => r7 (go s2 _ _ hM2))

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

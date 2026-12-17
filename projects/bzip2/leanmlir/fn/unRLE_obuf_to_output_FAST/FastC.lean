import unRLE_obuf_to_output_FAST.FastB

/-!
# `unRLE_obuf_to_output_FAST`: the plain loop's `return_notr` (nodes 64 to 66)

`return_notr` (`bzlib.c:662-679`) adds the bytes written to `total_out_lo32`, carries into
`total_out_hi32` (nodes 64 and 65), stores the registers back into the `DState` and the
`bz_stream` (node 66), and returns `False` (nodes 67 and 68). `ret_notr` is the three together:
the memory after holds the registers `r` in the fields, and some `total_out`.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Stream.Decompress.Output (Regs)

set_option linter.unusedSimpArgs false

/-- The fields after the save (`bzlib.c:670-678`) of the registers `r`, with the counters
`total_out_lo32` and `total_out_hi32` at `lo` and `hi`. -/
def Fl.save (c : Ctx) (fl : Fl) (r : Regs) (lo hi : BitVec 32) : Fl :=
  { fl with
    crc := r.crc.toBitVec
    ch := r.ch.toBitVec
    len := BitVec.ofNat 32 r.len
    used := BitVec.ofNat 32 r.walk.used
    k0 := BitVec.ofNat 32 r.k0.toNat
    tp := BitVec.ofNat 32 r.walk.tPos
    next := enc (outp c r.out.size)
    avail := BitVec.ofNat 32 r.avail
    lo := lo
    hi := hi }

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop} {r : Regs}

/-- Node 64, `bb615`: `s->strm->total_out_lo32 += (avail_out_INIT - cs_avail_out);
if (s->strm->total_out_lo32 < total_out_lo32_old)` (`bzlib.c:664-666`). -/
theorem e64 {fl : Fl} {a : Nat} (hc : c.Ok) (hM : M c rb s0 s fl) (hF : FK c st)
    (h34 : st 34 = PoisonOr.value (BitVec.ofNat 32 a))
    (k65 : (fl.lo + (BitVec.ofNat 32 c.av - BitVec.ofNat 32 a) <ᵤ fl.lo) = true → ∀ s',
      M c rb s0 s' { fl with lo := fl.lo + (BitVec.ofNat 32 c.av - BitVec.ofNat 32 a) } →
      Ends env 65 st s' Q)
    (k66 : (fl.lo + (BitVec.ofNat 32 c.av - BitVec.ofNat 32 a) <ᵤ fl.lo) = false → ∀ s',
      M c rb s0 s' { fl with lo := fl.lo + (BitVec.ofNat 32 c.av - BitVec.ofNat 32 a) } →
      Ends env 66 st s' Q) :
    Ends env 64 st s Q := by
  un_step 64 [hF.s0, h34, hF.av]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run hc, hM
  have hM' := hM.wr_lo hc (fl.lo + (BitVec.ofNat 32 c.av - BitVec.ofNat 32 a))
  cases h : (fl.lo + (BitVec.ofNat 32 c.av - BitVec.ofNat 32 a) <ᵤ fl.lo)
  · un_br [ite_true]
    exact k66 h _ hM'
  · un_br [ite_true]
    exact k65 h _ hM'

/-- Node 65, `bb631`: `s->strm->total_out_hi32++;` (`bzlib.c:667`). -/
theorem e65 {fl : Fl} (hc : c.Ok) (hM : M c rb s0 s fl) (hF : FK c st)
    (k : ∀ s', M c rb s0 s' { fl with hi := fl.hi + 1 } → Ends env 66 st s' Q) :
    Ends env 65 st s Q := by
  un_step 65 [hF.s0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run hc, hM
  have hM' := hM.wr_hi hc (fl.hi + BitVec.ofInt 32 1)
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ hM'

/-- Node 66, `bb637`: the save (`bzlib.c:670-678`), and `return False`'s value. -/
theorem e66 {fl : Fl} (hc : c.Ok) (hM : M c rb s0 s fl) (hF : FK c st) (hP : P64 c st r)
    (hroom : r.out.size ≤ c.av)
    (k : ∀ st' s', st' 35 = PoisonOr.value (BitVec.ofInt 8 0) →
      M c rb s0 s' (Fl.save c fl r fl.lo fl.hi) → Ends env 67 st' s' Q) :
    Ends env 66 st s Q := by
  obtain ⟨h27, h28, h29, h30, h31, h32, h33, h34⟩ := hP
  un_step 66 [hF.s0, h33, h32, h31, h30, h29, hF.tt, h27, h28, h34]
  simp only [ptrToInt_enc hc.et, ptrToInt_enc (outp_enc hc hroom)]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run hc, hM
  have hM' := ((((((((hM.wr_crc hc r.crc.toBitVec).wr_ch hc r.ch.toBitVec).wr_len hc
    (BitVec.ofNat 32 r.len)).wr_used hc (BitVec.ofNat 32 r.walk.used)).wr_k0 hc
    (BitVec.ofNat 32 r.k0.toNat)).wr_ttp hc).wr_tp hc (BitVec.ofNat 32 r.walk.tPos)).wr_next hc
    (enc (outp c r.out.size))).wr_avail hc (BitVec.ofNat 32 r.avail)
  un_br [Nat.reducePow, Nat.cast_ofNat]
  exact k _ _ (by un_slot) hM'

/-- `return_notr` to the end: nodes 64 to 68 return `False` with the registers `r` saved. -/
theorem ret_notr {fl : Fl} (hc : c.Ok) (hM : M c rb s0 s fl) (hF : FK c st) (hP : P64 c st r)
    (hroom : r.out.size ≤ c.av)
    (hQ : ∀ s' lo hi, M c rb s0 s' (Fl.save c fl r lo hi) →
      Q (.cons (PoisonOr.value (BitVec.ofInt 8 0)) .nil) s') :
    Ends env 64 st s Q := by
  refine e64 hc hM hF hP.av (fun _ s1 hM1 => ?_) (fun _ s1 hM1 => ?_)
  · refine e65 hc hM1 hF (fun s2 hM2 => ?_)
    refine e66 hc hM2 hF hP hroom (fun st3 s3 h35 hM3 => ?_)
    refine e67 h35 (fun st4 h61 => e68 h61 ?_)
    exact hQ s3 _ _ hM3
  · refine e66 hc hM1 hF hP hroom (fun st3 s3 h35 hM3 => ?_)
    refine e67 h35 (fun st4 h61 => e68 h61 ?_)
    exact hQ s3 _ _ hM3

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

import unRLE_obuf_to_output_FAST.FastLoop

/-!
# `unRLE_obuf_to_output_FAST`: the call on a block that is not randomised

`Holds c rb f0 o`: the memory's fields `f0` (and `blockRandomised`, the byte `rb`) hold the
Oracle's state `o`, with `avail_out` (`c.av`) bytes of room at `next_out` (`c.po`). `Post` is what
the call leaves, for the Oracle's `Output.run false o c.av`.

`plain_ends`: on a block that is not randomised, the run from the entry (node 0) goes to the plain
loop (node 40, `bzlib.c:589-606`), which is `fastLoop` (`loop`), and ends as `Post` says.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress.Output (Regs Entry fastLoop State Result)

set_option linter.unusedSimpArgs false

/-- The memory before the call holds the Oracle's state `o`: `tt`, `save_nblock`, the walk,
`k0`, `state_out_len`, `state_out_ch`, `calculatedBlockCRC` and `blockRandomised` (the byte `rb`,
1 or 0); `next_out` is the output buffer `c.po`, `avail_out` its size `c.av`. The walk is inside
`tt` and at most two steps past the block's end, `state_out_len` is an `Int32`, and in a
randomised block `rNToGo` and `rTPos` hold the mask's state (they are not set for other blocks,
`decompress.c:574-577`). -/
structure Holds (c : Ctx) (rb : BitVec 8) (f0 : Fl) (o : State) : Prop where
  tt : c.tt = o.tt
  nb : c.nb = o.nblock
  rb : rb = if o.randomised then 1#8 else 0#8
  ch : f0.ch = o.stateOutCh.toBitVec
  len : f0.len = BitVec.ofNat 32 o.stateOutLen
  tp : f0.tp = BitVec.ofNat 32 o.walk.tPos
  k0 : f0.k0 = BitVec.ofNat 32 o.k0.toNat
  used : f0.used = BitVec.ofNat 32 o.walk.used
  crc : f0.crc = o.crc.toBitVec
  next : f0.next = enc c.po
  avail : f0.avail = BitVec.ofNat 32 c.av
  out : f0.out = ByteArray.empty
  tpLt : o.walk.tPos < o.tt.size
  usedLe : o.walk.used ≤ o.nblock + 2
  lenLt : o.stateOutLen < 2 ^ 31
  rn : o.randomised = true → f0.rn = BitVec.ofNat 32 o.walk.rand.rNToGo ∧
    f0.rp = BitVec.ofNat 32 o.walk.rand.rTPos ∧ o.walk.rand.rNToGo < 2 ^ 31 ∧
    o.walk.rand.rTPos < 512

/-- The fields after a call that saves its state: `res`'s state, room and bytes, and some
`total_out`; `rNToGo` and `rTPos` are saved only by the randomised loop (`rnd`). -/
def Fl.res (c : Ctx) (f0 : Fl) (rnd : Bool) (res : Result) (lo hi : BitVec 32) : Fl :=
  { f0 with
    ch := res.state.stateOutCh.toBitVec
    len := BitVec.ofNat 32 res.state.stateOutLen
    rn := if rnd then BitVec.ofNat 32 res.state.walk.rand.rNToGo else f0.rn
    rp := if rnd then BitVec.ofNat 32 res.state.walk.rand.rTPos else f0.rp
    tp := BitVec.ofNat 32 res.state.walk.tPos
    k0 := BitVec.ofNat 32 res.state.k0.toNat
    used := BitVec.ofNat 32 res.state.walk.used
    crc := res.state.crc.toBitVec
    next := enc (outp c res.bytes.size)
    avail := BitVec.ofNat 32 res.avail
    lo := lo
    hi := hi
    out := res.bytes }

/-- What the call leaves, for the Oracle's result `res`: it returns `res.corrupt` (`True` is 1);
in a plain block found corrupt (`bzlib.c:633-634`) the fields are as they were and the output
buffer starts with bytes `out` that are not reported (the Oracle has none); otherwise the fields
hold `Fl.res`. `total_out_lo32` and `total_out_hi32` are left free (the Oracle does not model them).
In both cases `M`'s frame is `W c n`, `n` the bytes written (`out.size` or `res.bytes.size`):
nothing else changed, and in particular the output buffer past those bytes holds what it held
before the call (`M.tail`; `Post.tail` says it of the bytes reported). -/
def Post (c : Ctx) (rb : BitVec 8) (s0 : GlobalState) (f0 : Fl) (rnd : Bool) (res : Result)
    (ret : Ret) (s' : GlobalState) : Prop :=
  ret = .cons (PoisonOr.value (if res.corrupt then BitVec.ofInt 8 1 else BitVec.ofInt 8 0)) .nil ∧
  if res.corrupt && !rnd then ∃ out, M c rb s0 s' { f0 with out := out }
  else ∃ lo hi, M c rb s0 s' (Fl.res c f0 rnd res lo hi)

/-- What `Post` says of the output buffer past the bytes reported: when the call reports its
bytes (every case but a plain block found corrupt), byte `i` of the buffer, for
`res.bytes.size ≤ i < c.av`, holds what it held before the call. This is `M`'s frame,
`W c res.bytes.size` (`M.tail`). -/
theorem Post.tail {c : Ctx} {rb : BitVec 8} {s0 : GlobalState} {f0 : Fl} {rnd : Bool}
    {res : Result} {ret : Ret} {s' : GlobalState} (hc : c.Ok) (hP : Post c rb s0 f0 rnd res ret s')
    (hn : (res.corrupt && !rnd) = false) {i : Nat} (h1 : res.bytes.size ≤ i) (h2 : i < c.av) :
    rdB s' c.po.id (8 * (c.po.offset.toNat + i)) 8 =
      rdB s0 c.po.id (8 * (c.po.offset.toNat + i)) 8 := by
  obtain ⟨-, hP⟩ := hP
  rw [hn] at hP
  simp only [Bool.false_eq_true, ↓reduceIte] at hP
  obtain ⟨lo, hi, hM⟩ := hP
  exact hM.tail hc h1 h2

section
variable {env : Env} {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {st : St}
  {Q : Ret → GlobalState → Prop}

/-- Node 0, `bb`: `if (s->blockRandomised)` (`bzlib.c:540`). -/
theorem e0 {fl : Fl} (hc : c.Ok) (hM : M c rb s0 s fl) (h0 : st 0 = PoisonOr.value c.ps)
    (k1 : rb ≠ 0#8 → Ends env 1 st s Q) (k40 : rb = 0#8 → Ends env 40 st s Q) :
    Ends env 0 st s Q := by
  un_step 0 [h0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run hc, hM
  by_cases h : rb = 0#8
  · have h' : rb = BitVec.ofInt 8 0 := by rw [h]; decide
    un_br [h', write_nil]
    exact k40 h
  · have h' : ¬ rb = BitVec.ofInt 8 0 := by intro e; apply h; rw [e]; decide
    un_br [h', write_nil]
    exact k1 h

set_option maxRecDepth 20000 in
/-- Node 40, `bb461`: the plain loop's copies of the fields (`bzlib.c:592-605`). -/
theorem e40 {fl : Fl} {r : Regs} (hc : c.Ok) (hM : M c rb s0 s fl) (G : c.Good)
    (h0 : st 0 = PoisonOr.value c.ps) (htbl : st 62 = PoisonOr.value c.pc)
    (htp : fl.tp = BitVec.ofNat 32 r.walk.tPos) (hnx : fl.next = enc (outp c 0))
    (hk0 : fl.k0 = BitVec.ofNat 32 r.k0.toNat) (hus : fl.used = BitVec.ofNat 32 r.walk.used)
    (hlen : fl.len = BitVec.ofNat 32 r.len) (hch : fl.ch = r.ch.toBitVec)
    (hcr : fl.crc = r.crc.toBitVec) (hav : fl.avail = BitVec.ofNat 32 c.av)
    (hra : r.avail = c.av) (hro : r.out.size = 0)
    (k : ∀ st', FK c st' → P41 c st' r → Ends env 41 st' s Q) :
    Ends env 40 st s Q := by
  have hnb := G.nb
  un_step 40 [h0]
  have := hc.sD; have := hc.ez.2; have := hc.sT
  un_run hc, hM
  simp only [htp, hnx, hk0, hus, hlen, hch, hcr, hav,
    intToPtr_enc (outp_enc hc (Nat.zero_le c.av)), saddOverflow_one c.nb (by omega), add_one32,
    Bool.false_eq_true, ↓reduceIte]
  un_br [Nat.reducePow, Nat.cast_ofNat]
  refine k _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> un_slot <;>
    (try simp only [hro, hra]) <;> first | rfl | assumption

/-- The registers `run` starts from (`Output.run`'s `r`). -/
def r0 (o : State) (avail : Nat) : Regs :=
  { len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
    avail := avail, out := ByteArray.empty }

/-- The Oracle's `run` on a block that is not randomised, by `fastLoop`'s result. -/
theorem run_plain {o : State} {avail : Nat} (ho : o.randomised = false) {r' : Regs} {b : Bool}
    (h : fastLoop o.tt o.nblock (3 * o.nblock + 12) .top
      (r0 o avail) = (r', b)) :
    Bzip2.Oracle.Stream.Decompress.Output.run false o avail =
      if b then { state := o, bytes := ByteArray.empty, avail, corrupt := true }
      else { state := o.save r', bytes := r'.out, avail := r'.avail, corrupt := false } := by
  simp only [r0] at h
  simp only [Bzip2.Oracle.Stream.Decompress.Output.run, ho, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, h]
  cases b <;> rfl

/-- A block that is not randomised: the run from node 0 ends as `Post` says for the Oracle's
`run false o c.av`. -/
theorem plain_ends {f0 : Fl} {o : State} (hc : c.Ok) (G : c.Good) (hM : M c rb s0 s f0)
    (hH : Holds c rb f0 o) (ho : o.randomised = false) (h0 : st 0 = PoisonOr.value c.ps)
    (htbl : st 62 = PoisonOr.value c.pc) :
    Ends env 0 st s (Post c rb s0 f0 false (Bzip2.Oracle.Stream.Decompress.Output.run false o c.av)) := by
  have hrb : rb = 0#8 := by rw [hH.rb, ho]; rfl
  refine e0 hc hM h0 (fun h => absurd hrb h) (fun _ => ?_)
  refine e40 (r := (r0 o c.av)) hc hM G h0 htbl hH.tp
    (by rw [hH.next, outp_zero]) hH.k0 hH.used hH.len hH.ch hH.crc hH.avail rfl rfl
    (fun st1 hF1 hP1 => ?_)
  have hM' : M c rb s0 s { f0 with out := ByteArray.empty } := by rw [← hH.out]; exact hM
  have hI : Inv c (r0 o c.av) :=
    ⟨by rw [hH.tt]; exact hH.tpLt, by rw [hH.nb]; exact hH.usedLe, hH.lenLt,
      by simp [r0]⟩
  have hu := hH.usedLe
  refine loop hc G (3 * c.nb + 12) .top (r0 o c.av) st1 s
    (by simp only [erank, r0]; rw [hH.nb]; omega) hI hF1 hP1 hM' ?_
  obtain ⟨⟨r', b⟩, hres⟩ : ∃ p, fastLoop c.tt c.nb (3 * c.nb + 12) .top
      (r0 o c.av) = p := ⟨_, rfl⟩
  have hrun := run_plain (avail := c.av) (r' := r') (b := b) ho (by rw [← hH.tt, ← hH.nb]; exact hres)
  rw [hres, hrun]
  refine ⟨fun hb st' s' hF hP hI' hM2 => ?_, fun hb st' s' h35 hM2 => ?_⟩
  · simp only at hb
    subst hb
    refine ret_notr hc hM2 hF hP (by have := hI'.room; omega) (fun s'' lo hi hM3 => ?_)
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨lo, hi, hM3⟩
  · simp only at hb
    subst hb
    refine e67 h35 (fun st'' h61 => e68 h61 ⟨rfl, ?_⟩)
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    exact ⟨r'.out, hM2⟩

end

/-- The argument `(s)`: the `DState` pointer. -/
def args (p : Pointer) : HVector TyDenote.toType fn.argTys :=
  (show SLLVM.Ptr from PoisonOr.value p) ::ₕ .nil

theorem init_0 (X : Env) (p : Pointer) :
    fn.init X (args p) 0 = (PoisonOr.value p : SLLVM.Ptr) := rfl

theorem init_62 (X : Env) (p : Pointer) :
    fn.init X (args p) 62 = X.global "BZ2_crc32Table" := rfl

/-- On a block that is not randomised, `sem X` returns (no UB, and it terminates: `Fn.run` is UB
on a run that does not return) with what `Post` says for the Oracle's
`Output.run false o avail_out`. This is the plain half of the function; `refines`
(`RandTop.lean`) adds the randomised loop (`bzlib.c:540-587`) and is the record's top theorem. -/
theorem plain_refines (X : Env) (s : GlobalState) (c : Ctx) (rb : BitVec 8) (f0 : Fl) (o : State)
    (hc : c.Ok) (G : c.Good) (hM : M c rb s s f0) (hH : Holds c rb f0 o)
    (ho : o.randomised = false) (hT : X.global "BZ2_crc32Table" = PoisonOr.value c.pc) :
    ∃ ret s', (sem X (args c.ps) : StateT GlobalState PoisonOr _) s = .value (ret, s') ∧
      Post c rb s f0 false (Bzip2.Oracle.Stream.Decompress.Output.run false o c.av) ret s' :=
  sem_of_ends (plain_ends hc G hM hH ho (init_0 X c.ps) (by rw [init_62]; exact hT))

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

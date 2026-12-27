import fn.handle_compress.Flow

/-!
# `handle_compress` refines the Oracle (`bzlib.c:360-403`)

`handle_compress_refines`: the lifted function returns, and does what `State.handleCompress` does.
It returns whether there was progress, it consumes as many bytes of the input, it writes the same
bytes to the output, and it leaves a memory that represents the Oracle's state.

**The loop ends** because `turns` (`Pass.lean`) falls at each pass that goes on: twice the input
left, plus 1 unless the block that is being copied out was closed at the end of a flush or a finish.
The Oracle's loop has no fuel of its own, so there is no bound of its to match. The lifted code
needs at most `28 * avail_in + 30` blocks.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Grown SortDead)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Handle (LS hcBody handleCompress_eq)

/-- What a call needs. `L` is the compressor's memory, `B` where `next_in` and `next_out` point,
`input` the `avail_in` bytes at `next_in`, and `availOut` is `avail_out`. -/
structure Hyps (E : Env) (L : Layout) (B : Buffers) (s : State) (input : ByteArray)
    (availOut : Nat) (m : Mem) : Prop where
  /-- The memory represents the Oracle's state `s`. -/
  rep : ∃ os ob, Rep E.glob L s m os ob
  inv : Inv s
  /-- `BZ2_bzCompress` returns first in `BZ_M_IDLE` (`bzlib.c:419-420`). -/
  mode : s.mode ≠ .idle
  /-- A block that takes input is not full. (The call leaves this too: a full block is closed
  before it returns, `bzlib.c:390-393`.) -/
  room : s.outputting = false → s.rl.block.size < nblockMax s.level
  windows : Windows E.glob L B input availOut m
  setting : Setting E L m
  /-- `s->blockNo++` (`bzlib.c:125`) does not overflow. -/
  number : (s.handleCompress input availOut).2.2.2.blockNo < 2 ^ 31

/-- What a call from the state `s` and the memory `m` leaves, for `r` the Oracle's result: progress,
bytes consumed, output, state. The first fields are those of `Hyps`, so the caller can call again.
`trace` is the whole of what the callees' `Spec`s say of the memory. `kept` and `still` are what
follows from it for a call that closes no block, and for one that finds nothing to do. -/
structure Left (E : Env) (L : Layout) (B : Buffers) (s : State) (input : ByteArray)
    (availOut : Nat) (r : Bool × Nat × ByteArray × State) (m m' : Mem) : Prop where
  /-- The memory represents the Oracle's new state. The totals are moved on. -/
  rep : ∃ os ob, Rep E.glob (L.moved r.2.1 r.2.2.1.size) r.2.2.2 m' os ob
  inv : Inv r.2.2.2
  mode : r.2.2.2.mode ≠ .idle
  room : r.2.2.2.outputting = false → r.2.2.2.rl.block.size < nblockMax r.2.2.2.level
  /-- The caller's part: the windows are moved on, the output is written, and the rest is as it
  was. -/
  moved : Moved L B input availOut r.2.1 r.2.2.1 m m'
  setting : Setting E L m'
  /-- Every object of the caller is there, and those that were added are dead. -/
  grown : Grown m m'
  /-- The calls that changed the memory, and what each did to it (`Trace.lean`). -/
  trace : Trace E.glob L B input availOut ⟨s, 0, .empty, m⟩ ⟨r.2.2.2, r.2.1, r.2.2.1, m'⟩
  /-- If no block was closed, `arr1` and `ftab` are as they were. So are the bytes of the state
  that `fieldWrites` does not name, and those of `arr2` that are not in the block. -/
  kept : closings r.2.2.2 = closings s → Kept L r.2.2.2 m m'
  /-- Without work, no byte has changed. -/
  still : NoWork s input availOut → m' = m

/-- The Oracle's loop from `x`. -/
def loop (input : ByteArray) (A : Nat) (x : LS) : LS :=
  forIn (m := Id) Lean.Loop.mk x (hcBody input A)

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat} {s0 : State} {m0 : Mem}

/-- The lifted loop is the Oracle's. -/
theorem loop_goes (c : Callees E) (W : Windows E.glob L B input A m0) (hs : StackRoom E m0 5312) :
    ∀ (n : Nat) (x : LS) (a b : BitVec 8) (m : Mem), turns input x = n → Tame input x →
      At E L B input A s0 m0 x a b m → (loop input A x).1.blockNo < 2 ^ 31 →
      ∃ a' b' m', At E L B input A s0 m0 (loop input A x) a' b' m' ∧
        Reach E (passBlocks * (n + 1)) (.bb6 (Bits.ofBitVec a) (Bits.ofBitVec b) L.state.ptr) m
          (.bb93 (Bits.ofBitVec a') (Bits.ofBitVec b')) m' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x a b m hn ht h hN
    have P := pass A ht
    have G := goes_pass c W hs ht h
    unfold loop at hN ⊢
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold] at hN ⊢
    revert P G hN
    cases hr : hcBody input A () x with
    | done y =>
      intro hN P G
      obtain ⟨a', b', m', h1, h2⟩ := G hN
      exact ⟨a', b', m', h1, h2.mono (Nat.le_mul_of_pos_right _ (by omega))⟩
    | yield y =>
      intro hN P G
      have hlt : turns input y < n := hn ▸ P.goes y rfl
      obtain ⟨a1, b1, m1, h1, h2⟩ := G ((loop_tame A _ y rfl P.tame).2.trans_lt hN)
      obtain ⟨a', b', m', h3, h4⟩ := ih _ hlt y a1 b1 m1 rfl P.tame h1 hN
      refine ⟨a', b', m', h3, (h2.trans h4).mono ?_⟩
      unfold passBlocks
      omega

theorem run_return (E : Env) (a b : BitVec 8) (m : Mem) (p : Bool)
    (h : p = true ↔ a ≠ 0 ∨ b ≠ 0) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb93 (Bits.ofBitVec a) (Bits.ofBitVec b))).run m =
      .ok (Bits.ofBitVec (if p then 1 else 0), m) := by
  have w (v : BitVec 8) : (v.setWidth 32 != (0 : BitVec 32)) = decide (v ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, not_iff_not]
    constructor
    · intro e
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat e
      have hv := v.isLt
      simp only [BitVec.toNat_setWidth] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · rintro rfl
      rfl
  have e : (if decide (a ≠ 0) = true then true else decide (b ≠ 0)) = p := by
    rw [Bool.eq_iff_iff, h]
    by_cases ha : a = 0 <;> simp [ha]
  rw [run_step_succ]
  simp only [step, bb93, bits_simp, run_bind, w]
  rw [Bits.run_select_bits]
  dsimp only
  rw [show (if decide (a ≠ 0) = true then Bits.ofBool true else Bits.ofBool (decide (b ≠ 0))) =
    Bits.ofBool p by rw [← e]; split <;> rfl]
  simp only [bits_simp, flag_byte, run_pure]

end

/-- **`handle_compress` refines `State.handleCompress`.** It returns, after at most
`28 * avail_in + 30` blocks, whether there was progress, and leaves what `Left` says. The callees
are known only by their `Spec`s, and `BZ2_blockSort` by `SortDead`: what it adds is dead. -/
theorem handle_compress_refines (E : Env)
    (hout : copy_output_until_stop.Spec E (E.call "copy_output_until_stop"))
    (hempty : isempty_RL.Spec E (E.call "isempty_RL"))
    (hprep : prepare_new_block.Spec E (E.call "prepare_new_block"))
    (hin : copy_input_until_stop.Spec E (E.call "copy_input_until_stop"))
    (hflush : flush_RL.Spec E (E.call "flush_RL"))
    (hclose : BZ2_compressBlock.Spec E (E.call "BZ2_compressBlock"))
    (hdead : SortDead E (E.call "BZ2_blockSort"))
    (L : Layout) (B : Buffers) (s : State) (input : ByteArray) (availOut : Nat) (m : Mem)
    (hs : StackRoom E m 5312) (h : Hyps E L B s input availOut m) :
    ∃ k ≤ 28 * input.size + 30, ∃ m',
      Left E L B s input availOut (s.handleCompress input availOut) m m' ∧
      ∀ fuel, (lifted E (fuel + k) L.stream.ptr).run m =
        .ok (Bits.ofBitVec (if (s.handleCompress input availOut).1 then 1 else 0), m') := by
  have c : Callees E := ⟨hout, hempty, hprep, hin, hflush, hclose, hdead⟩
  have W := h.windows
  obtain ⟨os, ob, r⟩ := h.rep
  have t : Tame input (s, 0, ByteArray.empty, false) :=
    ⟨Nat.zero_le _, h.mode, h.inv.level.1, h.room⟩
  have g : Good E L B input availOut s m s 0 ByteArray.empty m := {
    rep := ⟨os, ob, by rw [show ByteArray.empty.size = 0 from rfl, moved_zero]; exact r⟩
    inv := h.inv
    mode := h.mode
    moved := {
      used_le := Nat.zero_le _
      out_le := Nat.zero_le _
      fields := fun o0 o h0 h1 => by
        obtain ⟨o', w0, w1, w2, -⟩ := W.fields
        obtain rfl := Option.some.inj (w0.symm.trans h0)
        obtain rfl := Option.some.inj (w0.symm.trans h1)
        exact ⟨w1, w2, rfl, rfl⟩
      written := fun _ _ i hi => absurd hi (Nat.not_lt_zero i)
      shape := fun b o h0 => ⟨o.bytes, h0, rfl⟩
      other := fun b o o' _ h0 h1 _ _ _ => by rw [Option.some.inj (h0.symm.trans h1)]
      same := Mem.Same.refl m }
    grown := .refl m
    trace := .refl
    closed := le_rfl
    kept := fun _ => .refl L s m
    setting := h.setting }
  have hN := h.number
  rw [handleCompress_eq] at hN
  obtain ⟨a, b, m', ⟨g', hp⟩, k, hk, hr⟩ := loop_goes c W hs _ _ 0 0 m rfl t
    ⟨g, by simp⟩ hN
  have t' := (loop_tame availOut _ _ rfl t).1
  refine ⟨1 + k + 1, ?_, m', ?_, fun fuel => ?_⟩
  · have : turns input (s, 0, ByteArray.empty, false) ≤ 2 * input.size + 1 := by
      unfold turns
      dsimp only
      split <;> omega
    unfold passBlocks at hk
    omega
  · rw [handleCompress_eq]
    exact ⟨g'.rep, g'.inv, g'.mode, t'.room, g'.moved, g'.setting, g'.grown, g'.trace, g'.kept,
      fun w => congrArg Stage.m (g'.trace.still w h.room)⟩
  · obtain ⟨oz, hz, fz⟩ := r.others.stream
    have hzz := fz.room.fits
    have hza := fz.room.aligned
    have h1 : (step E (.bb L.stream.ptr)).run m = .ok (.jump (.bb6 (Bits.ofBitVec 0)
        (Bits.ofBitVec 0) L.state.ptr), m) := by
      have k1 : (gep L.stream.ptr [((48 : Nat) : Int)]).run m =
          .ok (.mem L.stream.block ((L.stream.offset + 48 : Nat) : Int), m) :=
        copy_input_until_stop.gep_field hz fz.room.live 48 (by omega)
      have k2 : (loadPtr (.mem L.stream.block ((L.stream.offset + 48 : Nat) : Int)) 8).run m =
          .ok (L.state.ptr, m) :=
        copy_input_until_stop.loadPtr_field hz fz.room.live (by omega) (by omega) fz.state
      simp only [step, bb, run_bind]
      rw [show ((48 : Int)) = ((48 : Nat) : Int) from rfl, k1]
      dsimp only
      rw [k2]
      rfl
    unfold lifted
    rw [show fuel + (1 + k + 1) = (fuel + 1 + k) + 1 by omega, run_step_succ, h1]
    dsimp only
    rw [hr, handleCompress_eq]
    exact run_return E a b m' _ hp fuel

/-- **No UB, and termination** (L1). -/
theorem handle_compress_safe (E : Env)
    (hout : copy_output_until_stop.Spec E (E.call "copy_output_until_stop"))
    (hempty : isempty_RL.Spec E (E.call "isempty_RL"))
    (hprep : prepare_new_block.Spec E (E.call "prepare_new_block"))
    (hin : copy_input_until_stop.Spec E (E.call "copy_input_until_stop"))
    (hflush : flush_RL.Spec E (E.call "flush_RL"))
    (hclose : BZ2_compressBlock.Spec E (E.call "BZ2_compressBlock"))
    (hdead : SortDead E (E.call "BZ2_blockSort"))
    (L : Layout) (B : Buffers) (s : State) (input : ByteArray) (availOut : Nat) (m : Mem)
    (hs : StackRoom E m 5312) (h : Hyps E L B s input availOut m) :
    ∃ r, ∀ fuel, 28 * input.size + 30 ≤ fuel → (lifted E fuel L.stream.ptr).run m = .ok r := by
  obtain ⟨k, hk, m', -, e⟩ := handle_compress_refines E hout hempty hprep hin hflush hclose hdead L B
    s input availOut m hs h
  refine ⟨(Bits.ofBitVec (if (s.handleCompress input availOut).1 then 1 else 0), m'),
    fun fuel hf => ?_⟩
  rw [← e (fuel - k), Nat.sub_add_cancel (hk.trans hf)]

end Bzip2.Bridge.Fn.handle_compress

import fn.copy_input_until_stop.Blocks

/-!
# `copy_input_until_stop` refines the Oracle's `copyInput`, and meets the Spec

`copy_input_until_stop_refines`: for a memory that holds the Oracle's stream state `s` and the
call's input (`Hyps`), the lifted function returns whether `s.copyInput input pos` takes a byte,
and leaves `after`, the memory that holds the state `copyInput` returns, with the stream moved on
by the bytes taken. `copy_input_until_stop_spec` adds what that means in the Spec's terms.

* `HeadR`, `Machine`: a loop as its head's tests (`bzlib.c:298-300`, `bzlib.c:314-318`), its body
  (`Loop`) and the way back. `machine_run` and `machine_other` are the two loops of the C.
* `loop_from`: a loop, from any pass on, against the loop of `copyInput`
  (`Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput.copyBody`), by induction on the bytes left.
-/

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks
open Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput (stopOf copyBody copyInput_eq)
open Bzip2.Bridge.Fn.add_pair_to_block (est blk toInt_ofNat32 ofNat32_beq)

attribute [local irreducible] esBytes zBytes est blk writeBytes cur

/-! ## The loops' heads -/

/-- What the tests at a loop's head read, in any memory: `nblock`, `nblockMAX`, `strm->avail_in`
and, unless `X` is `none`, `avail_in_expect`. -/
structure HeadR (M : Mem) (L : Lay) (nb lim A : Nat) (X : Option Nat) : Prop where
  g0 : (gep (.mem L.sb (L.so : Int)) []).run M = .ok (.mem L.sb (L.so : Int), M)
  g108 : (gep (.mem L.sb (L.so : Int)) [108]).run M = .ok (.mem L.sb ((L.so + 108 : Nat) : Int), M)
  g112 : (gep (.mem L.sb (L.so : Int)) [112]).run M = .ok (.mem L.sb ((L.so + 112 : Nat) : Int), M)
  g16 : (gep (.mem L.sb (L.so : Int)) [16]).run M = .ok (.mem L.sb ((L.so + 16 : Nat) : Int), M)
  gz8 : (gep (.mem L.zb (L.zo : Int)) [8]).run M = .ok (.mem L.zb ((L.zo + 8 : Nat) : Int), M)
  lstrm : (loadPtr (.mem L.sb (L.so : Int)) 8).run M = .ok (.mem L.zb (L.zo : Int), M)
  lnb : (load 32 (.mem L.sb ((L.so + 108 : Nat) : Int)) 4).run M =
    .ok (Bits.ofBitVec (BitVec.ofNat 32 nb), M)
  llim : (load 32 (.mem L.sb ((L.so + 112 : Nat) : Int)) 8).run M =
    .ok (Bits.ofBitVec (BitVec.ofNat 32 lim), M)
  lavail : (load 32 (.mem L.zb ((L.zo + 8 : Nat) : Int)) 8).run M =
    .ok (Bits.ofBitVec (BitVec.ofNat 32 A), M)
  laie : ∀ e, X = some e → e < 2 ^ 32 ∧
    (load 32 (.mem L.sb ((L.so + 16 : Nat) : Int)) 8).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 e), M)
  nb_lt : nb < 2 ^ 31
  lim_lt : lim < 2 ^ 31
  avail_lt : A < 2 ^ 32

/-- `HeadR` from the bytes of the two objects. -/
theorem headR_of {M : Mem} {L : Lay} {nb lim A : Nat} {X : Option Nat} {o1 o2 : Obj}
    (h1 : M[L.sb]? = some o1) (l1 : o1.live = true) (s1 : L.so + 652 ≤ o1.bytes.size)
    (a1 : L.so % 8 = 0) (h2 : M[L.zb]? = some o2) (l2 : o2.live = true)
    (s2 : L.zo + 20 ≤ o2.bytes.size) (a2 : L.zo % 8 = 0)
    (r0 : readBytes o1.bytes L.so 8 = encodePtr (.mem L.zb L.zo))
    (r1 : readBytes o1.bytes (L.so + 108) 4 = encode 32 (BitVec.ofNat 32 nb))
    (r2 : readBytes o1.bytes (L.so + 112) 4 = encode 32 (BitVec.ofNat 32 lim))
    (r3 : readBytes o2.bytes (L.zo + 8) 4 = encode 32 (BitVec.ofNat 32 A))
    (r4 : ∀ e, X = some e → e < 2 ^ 32 ∧
      readBytes o1.bytes (L.so + 16) 4 = encode 32 (BitVec.ofNat 32 e))
    (b1 : nb < 2 ^ 31) (b2 : lim < 2 ^ 31) (b3 : A < 2 ^ 32) : HeadR M L nb lim A X where
  g0 := gep_nil h1 l1 (by omega)
  g108 := gep_field h1 l1 108 (by omega)
  g112 := gep_field h1 l1 112 (by omega)
  g16 := gep_field h1 l1 16 (by omega)
  gz8 := gep_field h2 l2 8 (by omega)
  lstrm := loadPtr_field h1 l1 (by omega) (by omega) r0
  lnb := load_field h1 l1 (by omega) (by omega) r1
  llim := load_field h1 l1 (by omega) (by omega) r2
  lavail := load_field h2 l2 (by omega) (by omega) r3
  laie := fun e he => ⟨(r4 e he).1, load_field h1 l1 (by omega) (by omega) (r4 e he).2⟩
  nb_lt := b1
  lim_lt := b2
  avail_lt := b3

theorem sle_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

theorem beq_zero32 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == (0 : BitVec 32)) = decide (a = 0) :=
  ofNat32_beq a 0 ha (by omega)

/-- `avail_in_expect` when `j` bytes have been taken, `none` while the stream is running. -/
def left (X : Option Nat) (j : Nat) : Option Nat := X.map (· - j)

/-- The value of the field, if the loop writes it. -/
def aieOf (X : Option Nat) (j : Nat) : Option (BitVec 32) := (left X j).map (BitVec.ofNat 32)

/-- One of the two loops: its head (which carries `progress_in`), its body and the way back.
`X` is `avail_in_expect` when the call starts, in the loop that uses it. -/
structure Machine (E : Env) (m : Mem) (L : Lay) (X : Option Nat) (head : Bits 8 → Label)
    (l18 l112 : Label) : Prop where
  /-- The body's blocks. -/
  body : ∃ l28 l32 l64 l68 l72 l76 l77 l80 l85 l106,
    Loop E m L l18 l28 l32 l64 l68 l72 l76 l77 l80 l85 l106 l112
  /-- The loop ends at a full block, at the end of the input, or at `avail_in_expect == 0`. -/
  stop : ∀ (M : Mem) (nb lim A j : Nat) (x : BitVec 8), HeadR M L nb lim A (left X j) →
    lim ≤ nb ∨ A = 0 ∨ left X j = some 0 →
    ∀ fuel, (Step.run (step E) (fuel + 4) (head x)).run M = .ok (Bits.ofBitVec x, M)
  /-- Otherwise it goes on into its body. -/
  go : ∀ (M : Mem) (nb lim A j : Nat) (x : BitVec 8), HeadR M L nb lim A (left X j) →
    nb < lim → A ≠ 0 → left X j ≠ some 0 → ∃ k ≤ 3, Reach E k (head x) M l18 M
  /-- The way back to the head, with `progress_in` set and `avail_in_expect` one less. -/
  back : ∀ (V : Vals) (j : Nat), V.aie = aieOf X j → left X j ≠ some 0 →
    Reach E 1 l112 (cur m L V) (head (1 : BitVec 8)) (cur m L { V with aie := aieOf X (j + 1) })

section
variable {E : Env} {m : Mem} {L : Lay}

/-- The loop of the running stream (`bzlib.c:297-307`). -/
theorem machine_run (h : Wf E.glob m L) :
    Machine E m L none (fun x => .bb4 x (.mem L.sb (L.so : Int))) (.bb18 (.mem L.sb (L.so : Int)))
      (.bb112 (.mem L.sb (L.so : Int))) := by
  have r4 : ∀ (M : Mem) (nb lim A : Nat) (x : BitVec 8), HeadR M L nb lim A none →
      (step E (.bb4 x (.mem L.sb (L.so : Int)))).run M = .ok (.jump (if decide (lim ≤ nb) = true
        then .bb233 x else .bb11 (.mem L.sb (L.so : Int)) x), M) := fun M nb lim A x hR => by
    simp only [step, bb4, run_bind, hR.g108, hR.lnb, hR.g112, hR.llim, bits_simp, Bits.run_branch,
      run_jump_ite, sle_ofNat32 lim nb hR.lim_lt hR.nb_lt]
  have r11 : ∀ (M : Mem) (nb lim A : Nat) (x : BitVec 8), HeadR M L nb lim A none →
      (step E (.bb11 (.mem L.sb (L.so : Int)) x)).run M = .ok (.jump (if decide (A = 0) = true
        then .bb233 x else .bb18 (.mem L.sb (L.so : Int))), M) := fun M nb lim A x hR => by
    simp only [step, bb11, run_bind, hR.g0, hR.lstrm, hR.gz8, hR.lavail, bits_simp,
      Bits.run_branch, run_jump_ite, beq_zero32 A hR.avail_lt]
  constructor
  case body => exact ⟨_, _, _, _, _, _, _, _, _, _, loop_run h⟩
  case stop =>
    intro M nb lim A j x hR hs fuel
    have h4 := r4 M nb lim A x hR
    have h11 := r11 M nb lim A x hR
    by_cases e : lim ≤ nb
    · simp only [e, decide_true, ↓reduceIte] at h4
      rw [show fuel + 4 = fuel + 2 + 1 + 1 by rfl, run_step_succ, h4]
      simp only [run_step_succ, step, bb233, run_pure]
    · have eA : A = 0 := by
        rcases hs with h | h | h
        · exact absurd h e
        · exact h
        · simp [left] at h
      simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte] at h4
      simp only [eA, decide_true, ↓reduceIte] at h11
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by rfl, run_step_succ, h4]
      dsimp only
      rw [run_step_succ, h11]
      simp only [run_step_succ, step, bb233, run_pure]
  case go =>
    intro M nb lim A j x hR h1 h2 _
    have h4 := r4 M nb lim A x hR
    have h11 := r11 M nb lim A x hR
    simp only [Nat.not_le.mpr h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h4
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at h11
    exact ⟨1 + 1, by omega, (Reach.one h4).trans (.one h11)⟩
  case back =>
    intro V j hV _
    have : ({ V with aie := aieOf none (j + 1) } : Vals) = V := by
      cases V
      simp only [aieOf, left, Option.map_none] at hV ⊢
      rw [hV]
    rw [this]
    exact .one (by simp only [step, bb112, run_pure])

/-- The loop of the other modes (`bzlib.c:312-326`). -/
theorem machine_other (h : Wf E.glob m L) (e : Nat) :
    Machine E m L (some e) (fun x => .bb115 x (.mem L.sb (L.so : Int)))
      (.bb134 (.mem L.sb (L.so : Int))) (.bb228 (.mem L.sb (L.so : Int))) := by
  have r115 : ∀ (M : Mem) (nb lim A j : Nat) (x : BitVec 8),
      HeadR M L nb lim A (left (some e) j) →
      (step E (.bb115 x (.mem L.sb (L.so : Int)))).run M = .ok (.jump (if decide (lim ≤ nb) = true
        then .bb233 x else .bb122 (.mem L.sb (L.so : Int)) x), M) := fun M nb lim A j x hR => by
    simp only [step, bb115, run_bind, hR.g108, hR.lnb, hR.g112, hR.llim, bits_simp,
      Bits.run_branch, run_jump_ite, sle_ofNat32 lim nb hR.lim_lt hR.nb_lt]
  have r122 : ∀ (M : Mem) (nb lim A j : Nat) (x : BitVec 8),
      HeadR M L nb lim A (left (some e) j) →
      (step E (.bb122 (.mem L.sb (L.so : Int)) x)).run M = .ok (.jump (if decide (A = 0) = true
        then .bb233 x else .bb129 (.mem L.sb (L.so : Int)) x), M) := fun M nb lim A j x hR => by
    simp only [step, bb122, run_bind, hR.g0, hR.lstrm, hR.gz8, hR.lavail, bits_simp,
      Bits.run_branch, run_jump_ite, beq_zero32 A hR.avail_lt]
  have r129 : ∀ (M : Mem) (nb lim A j : Nat) (x : BitVec 8),
      HeadR M L nb lim A (left (some e) j) →
      (step E (.bb129 (.mem L.sb (L.so : Int)) x)).run M =
        .ok (.jump (if decide (e - j = 0) = true
          then .bb233 x else .bb134 (.mem L.sb (L.so : Int))), M) := fun M nb lim A j x hR => by
    obtain ⟨hlt, hl⟩ := hR.laie (e - j) rfl
    simp only [step, bb129, run_bind, hR.g16, hl, bits_simp, Bits.run_branch, run_jump_ite,
      beq_zero32 (e - j) hlt]
  constructor
  case body => exact ⟨_, _, _, _, _, _, _, _, _, _, loop_other h⟩
  case stop =>
    intro M nb lim A j x hR hs fuel
    have h115 := r115 M nb lim A j x hR
    have h122 := r122 M nb lim A j x hR
    have h129 := r129 M nb lim A j x hR
    by_cases e1 : lim ≤ nb
    · simp only [e1, decide_true, ↓reduceIte] at h115
      rw [show fuel + 4 = fuel + 2 + 1 + 1 by rfl, run_step_succ, h115]
      simp only [run_step_succ, step, bb233, run_pure]
    simp only [e1, decide_false, Bool.false_eq_true, ↓reduceIte] at h115
    by_cases e2 : A = 0
    · simp only [e2, decide_true, ↓reduceIte] at h122
      rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by rfl, run_step_succ, h115]
      dsimp only
      rw [run_step_succ, h122]
      simp only [run_step_succ, step, bb233, run_pure]
    simp only [e2, decide_false, Bool.false_eq_true, ↓reduceIte] at h122
    have e3 : e - j = 0 := by
      rcases hs with h | h | h
      · exact absurd h e1
      · exact absurd h e2
      · simpa [left] using h
    simp only [e3, decide_true, ↓reduceIte] at h129
    rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by rfl, run_step_succ, h115]
    dsimp only
    rw [run_step_succ, h122]
    dsimp only
    rw [run_step_succ, h129]
    simp only [run_step_succ, step, bb233, run_pure]
  case go =>
    intro M nb lim A j x hR h1 h2 h3
    have h115 := r115 M nb lim A j x hR
    have h122 := r122 M nb lim A j x hR
    have h129 := r129 M nb lim A j x hR
    have e3 : ¬ e - j = 0 := fun h => h3 (by simp [left, h])
    simp only [Nat.not_le.mpr h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h115
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at h122
    simp only [e3, decide_false, Bool.false_eq_true, ↓reduceIte] at h129
    exact ⟨1 + 1 + 1, by omega, ((Reach.one h115).trans (.one h122)).trans (.one h129)⟩
  case back =>
    intro V j hV h3
    have hV' : V.aie = some (BitVec.ofNat 32 (e - j)) := hV
    have e3 : e - j ≠ 0 := fun h => h3 (by simp [left, h])
    refine .one ?_
    simp only [step, bb228, run_bind, geps h _ 16 (by norm_num), load_aie h hV', store_aie h hV',
      run_add_wrap, ofNat_pred32 (e - j) (by omega), run_pure,
      show aieOf (some e) (j + 1) = some (BitVec.ofNat 32 (e - j - 1)) by
        simp only [aieOf, left, Option.map_some, Nat.sub_sub]]

end

/-! ## What the proof assumes -/

/-- `s->mode` (`bzlib_private.h:178-181`). -/
def modeVal : Stream.Compress.Mode → Nat
  | .idle => 1
  | .running => 2
  | .flushing => 3
  | .finishing => 4

/-- What the function needs of the input when there is some: `next_in` points at byte `io` of the
live object `ib`, whose bytes from there on are those of `input` from `pos` on, all defined. The
input may be in any object, that of the `EState`, the stream or the block included, if it shares no
byte with what the loop writes before its last read: the written fields, and the block from
`block[nblock]` to `block[nblockMAX - 1]` (`lim` is `nblockMAX`; a byte is read only while the block
holds fewer bytes than that). -/
structure Input (m : Mem) (L : Lay) (lim : Nat) (input : ByteArray) (pos : Nat) : Prop where
  next_ptr : readBytes L.oz.bytes L.zo 8 = encodePtr (.mem L.ib L.io)
  object : ∃ oi, m[L.ib]? = some oi ∧ oi.live = true ∧
    L.io + (input.size - pos) ≤ oi.bytes.size ∧
    ∀ j < input.size - pos, oi.bytes[L.io + j]! = .val (input[pos + j]!).toBitVec
  apart_b : L.ib = L.bk → ∀ j < input.size - pos,
    L.io + j < L.bo + L.n0 ∨ L.bo + lim ≤ L.io + j
  apart_s : L.ib = L.sb → ∀ j < input.size - pos,
    (L.io + j < L.so + 16 ∨ L.so + 20 ≤ L.io + j) ∧
    (L.io + j < L.so + 92 ∨ L.so + 100 ≤ L.io + j) ∧
    (L.io + j < L.so + 108 ∨ L.so + 112 ≤ L.io + j) ∧
    (L.io + j < L.so + 128 ∨ L.so + 384 ≤ L.io + j) ∧
    (L.io + j < L.so + 648 ∨ L.so + 652 ≤ L.io + j)
  apart : L.ib = L.zb → L.io + (input.size - pos) ≤ L.zo ∨ L.zo + 20 ≤ L.io

/-- The preconditions of `copy_input_until_stop (s)`: the memory `m`, laid out as `L`, holds the
Oracle's stream state `s` (`Bzip2.Oracle.Stream.Compress.State`), the input `input` from `pos` on
(`next_in`, `avail_in`) and the 64-bit `total_in = T`. -/
structure Hyps (glob : String → Ptr) (m : Mem) (L : Lay) (s : Stream.Compress.State)
    (input : ByteArray) (pos T : Nat) : Prop where
  /-- The objects of the `EState`, the stream, the block and the CRC table. -/
  wf : Wf glob m L
  /-- `s->mode`, and `s->nblockMAX` for the stream's level. -/
  mode_bytes : readBytes L.os.bytes (L.so + 8) 4 = encode 32 (BitVec.ofNat 32 (modeVal s.mode))
  limit_bytes : readBytes L.os.bytes (L.so + 112) 4 =
    encode 32 (BitVec.ofNat 32 (nblockMax s.level))
  /-- `s->avail_in_expect`, unless the stream is running: then the field may hold anything. -/
  expect_bytes : s.mode ≠ .running → s.availInExpect < 2 ^ 32 ∧
    readBytes L.os.bytes (L.so + 16) 4 = encode 32 (BitVec.ofNat 32 s.availInExpect)
  /-- The run-length state: `state_in_ch`, `state_in_len`, `nblock`, `blockCRC`, `inUse`. -/
  ch_bytes : readBytes L.os.bytes (L.so + 92) 4 = encode 32 (chVal s.rl.ch)
  len_bytes : readBytes L.os.bytes (L.so + 96) 4 = encode 32 (BitVec.ofNat 32 s.rl.len)
  run : RunLen s.rl
  nblock_bytes : readBytes L.os.bytes (L.so + 108) 4 =
    encode 32 (BitVec.ofNat 32 s.rl.block.size)
  nblock_lt : s.rl.block.size < 2 ^ 31
  crc_bytes : readBytes L.os.bytes (L.so + 648) 4 = encode 32 s.rl.crc.toBitVec
  inUse_size : s.rl.inUse.size = 256
  inUse_bytes : ∀ i < 256, L.os.bytes[L.so + 128 + i]! = .val (if s.rl.inUse[i]! then 1 else 0)
  /-- The block has room for `nblockMAX + 4` bytes. -/
  n0 : L.n0 = s.rl.block.size
  room : Room L (nblockMax s.level)
  /-- `avail_in` and `total_in`. -/
  pos_le : pos ≤ input.size
  avail_lt : input.size - pos < 2 ^ 32
  avail_bytes : readBytes L.oz.bytes (L.zo + 8) 4 =
    encode 32 (BitVec.ofNat 32 (input.size - pos))
  lo_bytes : readBytes L.oz.bytes (L.zo + 12) 4 = encode 32 (BitVec.ofNat 32 T)
  hi_bytes : readBytes L.oz.bytes (L.zo + 16) 4 = encode 32 (BitVec.ofNat 32 (T / 2 ^ 32))
  /-- The input, if `avail_in` is not 0. -/
  input : pos < input.size → Input m L (nblockMax s.level) input pos

theorem mode_beq (a : Stream.Compress.Mode) :
    (a == .running) = decide (a = .running) := by
  cases a <;> rfl

theorem mode_bne (a : Stream.Compress.Mode) :
    (a != .running) = decide (a ≠ .running) := by
  cases a <;> rfl

/-- `avail_in_expect`, in the modes that use it. -/
def expectOf (s : Stream.Compress.State) : Option Nat :=
  if s.mode = .running then none else some s.availInExpect

/-- The memory `copy_input_until_stop` leaves when it took `n` bytes and the Oracle's state is then
`s'`. With `n = 0` it is `m`. Otherwise it is `m` with
* in the `EState`: `state_in_ch`, `state_in_len`, `nblock`, `inUse` and `blockCRC` those of
  `s'.rl`, and `avail_in_expect` that of `s'` unless the stream is running;
* in the stream: `next_in` `n` bytes further, `avail_in = A - n` and `total_in = T + n`;
* in the block: from `block[n0]` on, the bytes of `s'.rl.block`;
every other byte unchanged. -/
def after (m : Mem) (L : Lay) (A T : Nat) (s' : Stream.Compress.State) (n : Nat) : Mem :=
  if n = 0 then m else
    cur m L (vals ((expectOf s').map (BitVec.ofNat 32)) s'.rl (.mem L.ib ((L.io + n : Nat) : Int))
      (A - n) (T + n))

section
variable {E : Env} {m : Mem} {L : Lay} {s : Stream.Compress.State} {input : ByteArray}
  {pos T : Nat}

/-- The values when the bytes from `pos` to `i` have been taken and the run-length state is `r`. -/
def at_ (L : Lay) (s : Stream.Compress.State) (input : ByteArray) (pos T : Nat) (r : State)
    (i : Nat) : Vals :=
  vals (aieOf (expectOf s) (i - pos)) r (.mem L.ib ((L.io + (i - pos) : Nat) : Int))
    (input.size - i) (T + (i - pos))

/-- The memory at the start is `cur`, when there is input. -/
theorem cur_start (h : Hyps E.glob m L s input pos T)
    (hi : Input m L (nblockMax s.level) input pos) :
    cur m L (at_ L s input pos T s.rl pos) = m := by
  have hs := h.wf.s_size
  have hz := h.wf.z_size
  have ea : aieBytes L.os.bytes L.so (aieOf (expectOf s) (pos - pos)) = L.os.bytes := by
    unfold expectOf
    split
    · rfl
    · rename_i hm
      simp only [aieOf, left, Option.map_some, Nat.sub_self, Nat.sub_zero, aieBytes]
      exact write_self (by omega) (h.expect_bytes hm).2
  have e1 : esBytes L.os.bytes L.so (at_ L s input pos T s.rl pos) = L.os.bytes := by
    unfold esBytes lowBytes
    simp only [at_, vals, ea]
    rw [write_self (n := 4) (by omega) h.ch_bytes, write_self (n := 4) (by omega) h.len_bytes]
    exact add_pair_to_block.est_self hs h.nblock_bytes h.inUse_bytes h.crc_bytes
  have e2 : zBytes L.oz.bytes L.zo (at_ L s input pos T s.rl pos) = L.oz.bytes := by
    unfold zBytes
    simp only [at_, vals, Nat.sub_self, Nat.add_zero]
    rw [write_self (n := 8) (by omega) hi.next_ptr, write_self (n := 4) (by omega) h.avail_bytes,
      write_self (n := 4) (by omega) h.lo_bytes, write_self (n := 4) (by omega) h.hi_bytes]
  have e3 : blk L.ob.bytes L.bo L.n0 (at_ L s input pos T s.rl pos).d = L.ob.bytes :=
    add_pair_to_block.blk_self (by
      rw [h.n0]
      exact (Bzip2.Proofs.Rle.Split.length_data s.rl.block).le)
  symm
  apply eq_cur h.wf
  · rw [e1]; exact h.wf.s_obj
  · rw [e3]; exact h.wf.b_obj
  · rw [e2]; exact h.wf.z_obj
  · intros; rfl

/-- The input's object is there, live and of the same size, whatever the call has written, and
while the block holds at most `nblockMAX` bytes the input's bytes are as they were. -/
theorem input_object (h : Hyps E.glob m L s input pos T)
    (hi : Input m L (nblockMax s.level) input pos) (V : Vals) :
    ∃ o' : Obj, (cur m L V)[L.ib]? = some o' ∧ o'.live = true ∧
      L.io + (input.size - pos) ≤ o'.bytes.size ∧
      (V.d.length ≤ nblockMax s.level → ∀ j < input.size - pos,
        o'.bytes[L.io + j]! = .val (input[pos + j]!).toBitVec) := by
  obtain ⟨oi, h1, h2, h3, h4⟩ := hi.object
  by_cases es : L.ib = L.sb
  · obtain rfl : oi = L.os := Option.some.inj (by rw [← h1, es, h.wf.s_obj])
    refine ⟨{ L.os with bytes := esBytes L.os.bytes L.so V }, by rw [es]; exact cur_sb h.wf V,
      h.wf.s_live, by simpa using h3, fun _ j hj => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hi.apart_s es j hj
    exact (esBytes_get_same (by omega) a1 a2 a3 a4 a5).trans (h4 j hj)
  by_cases eb : L.ib = L.bk
  · obtain rfl : oi = L.ob := Option.some.inj (by rw [← h1, eb, h.wf.b_obj])
    refine ⟨{ L.ob with bytes := blk L.ob.bytes L.bo L.n0 V.d }, by rw [eb]; exact cur_bk h.wf V,
      h.wf.b_live, by simpa using h3, fun hd j hj => ?_⟩
    have ha := hi.apart_b eb j hj
    exact (blk_get_same (by omega) (by omega)).trans (h4 j hj)
  by_cases ez : L.ib = L.zb
  · obtain rfl : oi = L.oz := Option.some.inj (by rw [← h1, ez, h.wf.z_obj])
    refine ⟨{ L.oz with bytes := zBytes L.oz.bytes L.zo V }, by rw [ez]; exact cur_zb h.wf V,
      h.wf.z_live, by simpa using h3, fun _ j hj => ?_⟩
    have ha := hi.apart ez
    exact (get_z_same (by omega) (by omega)).trans (h4 j hj)
  · exact ⟨oi, (cur_ne V es eb ez).trans h1, h2, h3, fun _ => h4⟩

/-- The byte at `next_in`, while the block holds at most `nblockMAX` bytes. -/
theorem input_load (h : Hyps E.glob m L s input pos T)
    (hi : Input m L (nblockMax s.level) input pos) (j : Nat) (hj : j < input.size - pos) (V : Vals)
    (hd : V.d.length ≤ nblockMax s.level) :
    (load 8 (.mem L.ib ((L.io + j : Nat) : Int)) 1).run (cur m L V) =
      .ok (Bits.ofBitVec (input[pos + j]!).toBitVec, cur m L V) := by
  obtain ⟨o', g1, g2, g3, g4⟩ := input_object h hi V
  apply run_load g1 g2 (by omega) (by norm_num; omega) (by omega)
  rw [Int.toNat_natCast, add_pair_to_block.readBytes_eq _ _ _ (by norm_num; omega)]
  simp only [show 8 / 8 = 1 from rfl, List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
    g4 hd j hj, decode, decodeNat]
  simp

/-- `next_in++`. -/
theorem input_gep (h : Hyps E.glob m L s input pos T)
    (hi : Input m L (nblockMax s.level) input pos) (j : Nat) (hj : j < input.size - pos)
    (V : Vals) :
    (gep (.mem L.ib ((L.io + j : Nat) : Int)) [1]).run (cur m L V) =
      .ok (.mem L.ib ((L.io + (j + 1) : Nat) : Int), cur m L V) := by
  obtain ⟨o', g1, g2, g3, -⟩ := input_object h hi V
  exact gep_field g1 g2 (o := L.io + j) 1 (by omega)

/-- What the head reads, in `cur`. -/
theorem headR_cur (h : Hyps E.glob m L s input pos T) (r : State) (i : Nat)
    (hpi : pos ≤ i) (hr : r.block.size < 2 ^ 31) :
    HeadR (cur m L (at_ L s input pos T r i)) L r.block.size (nblockMax s.level) (input.size - i)
      (left (expectOf s) (i - pos)) := by
  have hs := h.wf.s_size
  have hz := h.wf.z_size
  have hm := h.room.lt
  have ha := h.avail_lt
  have hp := h.pos_le
  refine headR_of (cur_sb h.wf _) h.wf.s_live (by simpa using hs) h.wf.s_align (cur_zb h.wf _)
    h.wf.z_live (by simpa using hz) h.wf.z_align
    (by rw [read_es_same hs (by omega) (by omega)]; exact h.wf.strm_ptr) (read_es_nb hs)
    (by rw [read_es_lim hs]; exact h.limit_bytes) (read_z_avail hz) ?_ hr (by omega) (by omega)
  · intro e he
    have hb : e < 2 ^ 32 := by
      unfold expectOf left at he
      split at he
      · simp at he
      · rename_i hmo
        have := (h.expect_bytes hmo).1
        have : s.availInExpect - (i - pos) = e := by simpa using he
        omega
    exact ⟨hb, read_es_aie hs (by simp only [at_, vals, aieOf, he, Option.map_some])⟩

/-- What the head reads, when the call starts. -/
theorem headR_start (h : Hyps E.glob m L s input pos T) :
    HeadR m L s.rl.block.size (nblockMax s.level) (input.size - pos) (left (expectOf s) 0) := by
  have hm := h.room.lt
  refine headR_of h.wf.s_obj h.wf.s_live h.wf.s_size h.wf.s_align h.wf.z_obj h.wf.z_live
    h.wf.z_size h.wf.z_align h.wf.strm_ptr h.nblock_bytes h.limit_bytes h.avail_bytes ?_
    h.nblock_lt (by omega) h.avail_lt
  intro e he
  unfold expectOf left at he
  split at he
  · simp at he
  · rename_i hmo
    obtain rfl : s.availInExpect = e := by simpa using he
    exact h.expect_bytes hmo

/-- The Oracle's bound on the input is the C's two tests. -/
theorem lt_stop (i : Nat) (hi : pos ≤ i) :
    i < stopOf s input pos ↔ input.size - i ≠ 0 ∧ left (expectOf s) (i - pos) ≠ some 0 := by
  unfold stopOf expectOf left
  by_cases e : s.mode = .running
  · simp only [mode_beq, e, decide_true, ↓reduceIte, Option.map_none]
    simp
    omega
  · simp only [mode_beq, e, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      Option.some.injEq, ne_eq]
    omega

/-! ## The loop -/

variable {head : Bits 8 → Label} {l18 l112 : Label}

/-- One pass, from head to head: the byte `input[i]` goes into the Oracle's state. -/
theorem iterate (K : Machine E m L (expectOf s) head l18 l112)
    (h : Hyps E.glob m L s input pos T)
    (hi : Input m L (nblockMax s.level) input pos) (hs : StackRoom E m 0)
    (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block")) (r : State) (i : Nat)
    (hpi : pos ≤ i) (hlt : i < stopOf s input pos) (hg : Good L r)
    (hr : r.block.size < nblockMax s.level) (x : BitVec 8) :
    ∃ k ≤ 12, Reach E k (head x) (cur m L (at_ L s input pos T r i)) (head (1 : BitVec 8))
      (cur m L (at_ L s input pos T (addCharToBlock r input[i]!) (i + 1))) := by
  have hm := h.room.lt
  obtain ⟨hA, hX⟩ := (lt_stop i hpi).mp hlt
  obtain ⟨k1, hk1, r1⟩ := K.go _ _ _ _ _ x (headR_cur h r i hpi (by omega)) hr hA hX
  obtain ⟨_, _, _, _, _, _, _, _, _, _, B⟩ := K.body
  have hin := input_load h hi (i - pos) (by omega) (at_ L s input pos T r i)
    (by simp only [at_, vals, Bzip2.Proofs.Rle.Split.length_data]; omega)
  rw [show pos + (i - pos) = i by omega] at hin
  obtain ⟨k2, hk2, r2⟩ := pass (a := aieOf (expectOf s) (i - pos)) (T := T + (i - pos)) B h.wf
    h.room hg hr hs hc (show 1 ≤ input.size - i by omega) input[i]! _ hin fun V =>
      input_gep h hi (i - pos) (by omega) V
  refine ⟨k1 + k2 + 1, by omega, (r1.trans r2).trans ?_⟩
  have r3 := K.back (vals (aieOf (expectOf s) (i - pos)) (addCharToBlock r input[i]!)
    (.mem L.ib ((L.io + (i - pos + 1) : Nat) : Int)) (input.size - i - 1) (T + (i - pos) + 1))
    (i - pos) rfl hX
  have hv : at_ L s input pos T (addCharToBlock r input[i]!) (i + 1) =
      { vals (aieOf (expectOf s) (i - pos)) (addCharToBlock r input[i]!)
          (.mem L.ib ((L.io + (i - pos + 1) : Nat) : Int)) (input.size - i - 1)
          (T + (i - pos) + 1) with aie := aieOf (expectOf s) (i - pos + 1) } := by
    simp only [at_, vals, show i + 1 - pos = i - pos + 1 by omega, Nat.sub_sub, Nat.add_assoc]
  rw [hv]
  exact r3

/-- The loop of `copyInput` at a byte it takes. -/
theorem loop_go (r : State) (i : Nat) (h1 : i < stopOf s input pos)
    (h2 : r.block.size < nblockMax s.level) :
    forIn Lean.Loop.mk (({ s with rl := r } : Stream.Compress.State), i) (copyBody s input pos) =
      forIn Lean.Loop.mk (({ s with rl := addCharToBlock r input[i]! } : Stream.Compress.State),
        i + 1) (copyBody s input pos) := by
  rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
  simp [copyBody, h1, h2]

/-- The loop of `copyInput` where it ends. -/
theorem loop_stop (r : State) (i : Nat)
    (h : ¬ (i < stopOf s input pos ∧ r.block.size < nblockMax s.level)) :
    forIn Lean.Loop.mk (({ s with rl := r } : Stream.Compress.State), i) (copyBody s input pos) =
      (({ s with rl := r } : Stream.Compress.State), i) := by
  rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
  simp only [copyBody]
  rw [ite_neg (by simpa using h)]

/-- Where the Oracle's loop ends, so does the C's. -/
theorem stop_cond (r : State) (i : Nat) (hpi : pos ≤ i)
    (h : ¬ (i < stopOf s input pos ∧ r.block.size < nblockMax s.level)) :
    nblockMax s.level ≤ r.block.size ∨ input.size - i = 0 ∨
      left (expectOf s) (i - pos) = some 0 := by
  rw [lt_stop i hpi] at h
  by_cases h1 : nblockMax s.level ≤ r.block.size
  · exact Or.inl h1
  by_cases h2 : input.size - i = 0
  · exact Or.inr (Or.inl h2)
  by_cases h3 : left (expectOf s) (i - pos) = some 0
  · exact Or.inr (Or.inr h3)
  · exact absurd ⟨⟨h2, h3⟩, by omega⟩ h

/-- **The loop**, once it has taken a byte (`progress_in` is `True`), is the loop of the Oracle's
`copyInput`, by induction on the bytes left. -/
theorem loop_from (K : Machine E m L (expectOf s) head l18 l112)
    (h : Hyps E.glob m L s input pos T)
    (hi : Input m L (nblockMax s.level) input pos) (hs : StackRoom E m 0)
    (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block")) :
    ∀ d (r : State) (i : Nat), stopOf s input pos - i = d → pos ≤ i → i ≤ stopOf s input pos →
      Good L r → r.block.size < 2 ^ 31 →
      ∃ rl n, forIn Lean.Loop.mk (({ s with rl := r } : Stream.Compress.State), i)
          (copyBody s input pos) = (({ s with rl := rl } : Stream.Compress.State), n) ∧
        i ≤ n ∧ n ≤ stopOf s input pos ∧ ∃ k ≤ 12 * d + 4, ∀ fuel,
          (Step.run (step E) (fuel + k) (head (1 : BitVec 8))).run
            (cur m L (at_ L s input pos T r i)) =
            .ok (Bits.ofBitVec (1 : BitVec 8), cur m L (at_ L s input pos T rl n)) := by
  have hm := h.room.lt
  intro d
  induction d with
  | zero =>
    intro r i hd hpi his _ hr
    have hn : ¬ (i < stopOf s input pos ∧ r.block.size < nblockMax s.level) := by omega
    exact ⟨r, i, loop_stop r i hn, Nat.le_refl _, his, 4, by omega, fun fuel =>
      K.stop _ _ _ _ _ _ (headR_cur h r i hpi hr) (stop_cond r i hpi hn) fuel⟩
  | succ d ih =>
    intro r i hd hpi his hg hr
    by_cases hf : r.block.size < nblockMax s.level
    · obtain ⟨k1, hk1, r1⟩ := iterate K h hi hs hc r i hpi (by omega) hg hf 1
      obtain ⟨hg', hr'⟩ := good_add hg input[i]!
      obtain ⟨rl, n, e, h1, h2, k, hk, hrun⟩ := ih (addCharToBlock r input[i]!) (i + 1) (by omega)
        (by omega) (by omega) hg' (by omega)
      refine ⟨rl, n, (loop_go r i (by omega) hf).trans e, by omega, h2, k + k1, by omega,
        fun fuel => ?_⟩
      rw [← Nat.add_assoc, r1 (fuel + k), hrun]
    · have hn : ¬ (i < stopOf s input pos ∧ r.block.size < nblockMax s.level) := by omega
      exact ⟨r, i, loop_stop r i hn, Nat.le_refl _, his, 4, by omega, fun fuel =>
        K.stop _ _ _ _ _ _ (headR_cur h r i hpi hr) (stop_cond r i hpi hn) fuel⟩

/-! ## The function -/

/-- The test of the mode (`bzlib.c:293`) picks the loop. -/
theorem enter (h : Hyps E.glob m L s input pos T) :
    ∃ head l18 l112, Machine E m L (expectOf s) head l18 l112 ∧
      Reach E 1 (.bb (.mem L.sb (L.so : Int))) m (head (0 : BitVec 8)) m := by
  have hs := h.wf.s_size
  have ha := h.wf.s_align
  have g := gep_field h.wf.s_obj h.wf.s_live (o := L.so) 8 (by omega)
  have l := load_field (al := 8) h.wf.s_obj h.wf.s_live (by omega) (by omega) h.mode_bytes
  simp only [Nat.cast_ofNat] at g
  have hb : (step E (.bb (.mem L.sb (L.so : Int)))).run m = .ok (.jump
      (if (BitVec.ofNat 32 (modeVal s.mode) == (2 : BitVec 32)) = true
        then .bb4 (0 : BitVec 8) (.mem L.sb (L.so : Int))
        else .bb115 (0 : BitVec 8) (.mem L.sb (L.so : Int))), m) := by
    simp only [step, bb, run_bind, g, l, bits_simp, Bits.run_branch, run_jump_ite]
  by_cases e : s.mode = .running
  · refine ⟨_, _, _, by simp only [expectOf, e, ↓reduceIte]; exact machine_run h.wf, .one ?_⟩
    rw [hb, e]
    rfl
  · refine ⟨_, _, _, by
      simp only [expectOf, e, ↓reduceIte]
      exact machine_other h.wf _, .one ?_⟩
    rw [hb]
    cases hm : s.mode with
    | running => exact absurd hm e
    | _ => rfl

/-- What `copyInput` returns for the run-length state `rl` after `n` bytes. -/
def final (s : Stream.Compress.State) (rl : State) (n : Nat) : Stream.Compress.State :=
  if s.mode = .running then { s with rl := rl }
  else { s with rl := rl, availInExpect := s.availInExpect - n }

theorem stop_le : stopOf s input pos ≤ input.size := by
  unfold stopOf
  split <;> omega

/-- **`copy_input_until_stop` refines the Oracle's `copyInput`** (L3). In any `Env` where the
call of `add_pair_to_block` meets its `Spec`, for a memory `m` that holds the Oracle's stream
state `s`, the input `input` from `pos` on and `total_in = T` (`Hyps`), the lifted function returns
without undefined behaviour, within `12 * avail_in + 5` blocks: it returns `True` if
`s.copyInput input pos` takes at least one byte and `False` otherwise, and leaves exactly
`after`: the state `copyInput` returns, with the stream moved on by the bytes it takes. -/
theorem copy_input_until_stop_refines (E : Env)
    (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block")) (m : Mem) (L : Lay)
    (s : Stream.Compress.State) (input : ByteArray) (pos T : Nat) (hs : StackRoom E m 0)
    (h : Hyps E.glob m L s input pos T) :
    ∃ k ≤ 12 * (input.size - pos) + 5, ∀ fuel,
      (lifted E (fuel + k) (.mem L.sb (L.so : Int))).run m =
        .ok (Bits.ofBitVec (if 0 < (s.copyInput input pos).1 then (1 : BitVec 8) else 0),
          after m L (input.size - pos) T (s.copyInput input pos).2 (s.copyInput input pos).1) := by
  have hm := h.room.lt
  have hle := stop_le (s := s) (input := input) (pos := pos)
  obtain ⟨head, l18, l112, K, r0⟩ := enter h
  by_cases hgo : pos < stopOf s input pos ∧ s.rl.block.size < nblockMax s.level
  · -- At least one byte.
    obtain ⟨hp, hf⟩ := hgo
    have hi := h.input (by omega)
    have hg : Good L s.rl := ⟨h.run, h.inUse_size, h.n0.le⟩
    obtain ⟨k1, hk1, r1⟩ := iterate K h hi hs hc s.rl pos (Nat.le_refl _) hp hg hf 0
    rw [cur_start h hi] at r1
    obtain ⟨hg', hr'⟩ := good_add hg input[pos]!
    obtain ⟨rl, n, e, h1, h2, k, hk, hrun⟩ := loop_from K h hi hs hc _
      (addCharToBlock s.rl input[pos]!) (pos + 1) rfl (by omega) (by omega) hg' (by omega)
    have e' : forIn Lean.Loop.mk (s, pos) (copyBody s input pos) =
        (({ s with rl := rl } : Stream.Compress.State), n) := (loop_go s.rl pos hp hf).trans e
    have hcopy : s.copyInput input pos = (n - pos, final s rl (n - pos)) := by
      rw [copyInput_eq, e']
      unfold final
      by_cases em : s.mode = .running
      · simp only [mode_bne, em, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
      · simp only [mode_bne, em, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine ⟨k + k1 + 1, by omega, fun fuel => ?_⟩
    unfold lifted
    rw [show fuel + (k + k1 + 1) = fuel + k + k1 + 1 by omega, r0, r1, hrun, hcopy]
    dsimp only
    rw [ite_pos (by omega), after, ite_neg (by omega)]
    congr 3
    have hx : aieOf (expectOf s) (n - pos) =
        (expectOf (final s rl (n - pos))).map (BitVec.ofNat 32) := by
      unfold aieOf left expectOf final
      by_cases em : s.mode = .running <;> simp [em]
    have hrl : (final s rl (n - pos)).rl = rl := by unfold final; split <;> rfl
    rw [at_, hx, hrl, show input.size - pos - (n - pos) = input.size - n by omega]
  · -- None.
    have e' : forIn Lean.Loop.mk (s, pos) (copyBody s input pos) = (s, pos) :=
      loop_stop s.rl pos hgo
    have hz : (s.copyInput input pos).1 = 0 := by
      rw [copyInput_eq, e']
      split <;> simp
    refine ⟨5, by omega, fun fuel => ?_⟩
    unfold lifted
    have hst := stop_cond (s := s) (input := input) s.rl pos (Nat.le_refl _) hgo
    rw [Nat.sub_self] at hst
    rw [show fuel + 5 = fuel + 4 + 1 by rfl, r0, K.stop _ _ _ _ 0 _ (headR_start h) hst fuel,
      hz]
    simp [after]

/-! ## In the Spec's terms -/

open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (RInv)
open Bzip2.Proofs.Rle.Split (pendingOf)

/-- A conditional consequence in the Spec's terms. As `copy_input_until_stop_refines`, for a
state `s` whose run-length part comes from the input: `RInv s.level bs s.rl P`, the invariant of
`Bzip2.Proofs` that the closed blocks `bs`, the block being filled and the pending run hold the
bytes `P`. The function takes `n` bytes of the input and leaves, in memory (`after`), the state
`s'`, of which:
* the closed blocks, the block and the pending run now hold `P` and the `n` bytes: the Spec's
  RLE1 decoder (`Spec.Rle1.decodeRle1`) gives them back;
* `blockCRC` is the Spec's bitwise CRC (`Spec.Crc.crcUpdate`) of the bytes the block decodes to;
* `inUse` marks exactly the block's bytes;
* it stopped because it took all it may (all of `avail_in`, or as far as `avail_in_expect`
  allows), or because the block is full.
It chains `copy_input_until_stop_refines` with the theorem about `copyInput`'s loop
(`Proofs.StreamInvariance.Roundtrip.CopyInput.copy_loop`) and `Proofs.Crc.updateByte_eq_spec`. -/
theorem copy_input_until_stop_spec (E : Env)
    (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block")) (m : Mem) (L : Lay)
    (s : Stream.Compress.State) (input : ByteArray) (pos T : Nat) (hs : StackRoom E m 0)
    (h : Hyps E.glob m L s input pos T) (bs : List Block) (P : List UInt8)
    (hP : RInv s.level bs s.rl P) :
    ∃ n s', s.copyInput input pos = (n, s') ∧
      (∃ k ≤ 12 * (input.size - pos) + 5, ∀ fuel,
        (lifted E (fuel + k) (.mem L.sb (L.so : Int))).run m =
          .ok (Bits.ofBitVec (if 0 < n then (1 : BitVec 8) else 0),
            after m L (input.size - pos) T s' n)) ∧
      (bs.map fun b => Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).flatten ++
          Bzip2.Spec.Rle1.decodeRle1 s'.rl.block.data.toList ++ pendingOf s'.rl =
        P ++ (input.data.toList.drop pos).take n ∧
      s'.rl.crc.toBitVec = ((Bzip2.Spec.Rle1.decodeRle1 s'.rl.block.data.toList).map
        UInt8.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate 0xFFFFFFFF#32 ∧
      (∀ x : UInt8, s'.rl.inUse[x.toNat]! = true ↔ x ∈ s'.rl.block.data.toList) ∧
      (pos + n = (if s.mode = .running then input.size
          else min input.size (pos + s.availInExpect)) ∨
        nblockMax s.level ≤ s'.rl.block.size) := by
  refine ⟨(s.copyInput input pos).1, (s.copyInput input pos).2, rfl,
    copy_input_until_stop_refines E hc m L s input pos T hs h, ?_⟩
  have hle := stop_le (s := s) (input := input) (pos := pos)
  have hpl : pos ≤ stopOf s input pos := by
    have := h.pos_le
    unfold stopOf
    split <;> omega
  obtain ⟨-, h1, -, hR, hend, -⟩ :=
    Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput.copy_loop s.level input bs P pos
      (stopOf s input pos) hle (copyBody s input pos) (fun _ _ => rfl) _ s pos rfl (Nat.le_refl _)
      hpl (by simpa using hP)
  have hn : (s.copyInput input pos).1 =
      (forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).2 - pos := by
    rw [copyInput_eq]
    split <;> rfl
  have hrl : (s.copyInput input pos).2.rl =
      (forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).1.rl := by
    rw [copyInput_eq]
    split <;> rfl
  rw [hn, hrl]
  obtain ⟨⟨hdec, -, -⟩, ⟨-, hcrc, -, hin, -⟩, -⟩ := hR
  refine ⟨by simpa using hdec, ?_, hin, ?_⟩
  · dsimp only at hcrc
    rw [hcrc, add_pair_to_block.foldl_updateByte]
    rfl
  · have hso : (if s.mode = .running then input.size
        else min input.size (pos + s.availInExpect)) = stopOf s input pos := by
      unfold stopOf
      by_cases e : s.mode = .running <;> simp [mode_beq, e]
    rw [hso]
    rcases hend with h2 | h2
    · left; omega
    · exact Or.inr h2

end

end Bzip2.Bridge.Fn.copy_input_until_stop

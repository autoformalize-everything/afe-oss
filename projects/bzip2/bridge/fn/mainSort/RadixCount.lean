import fn.mainSort.RadixMem
import Bzip2.Bridge.Proofs.Stack

/-!
# `mainSort`: from the entry to the counts of the buckets

The blocks of `mainSort` from the entry to the running sums (`blocksort.c:769-803`): the four
`alloca`s, `ftab` cleared (`blocksort.c:770`), the two loops that count the rotations of each
two-byte bucket and clear `quadrant` (`blocksort.c:772-792`), the 34 bytes of the overshoot
(`blocksort.c:795-798`) and the running sums (`blocksort.c:803`).
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Radix (countEq countLt countLe)

/-! ## Words -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ite_eq_left (by omega)]

theorem sle_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

theorem slt_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

/-- A loop counter that is not negative. -/
theorem ofInt_pred (t : Nat) (ht : 1 ≤ t) :
    BitVec.ofInt 32 ((t : Int) - 1) = BitVec.ofNat 32 (t - 1) := by
  rw [show (t : Int) - 1 = ((t - 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]

/-- `0 <= i` for the counter of a loop that goes down, `t` trips before its end. -/
theorem sle_zero_pred (t : Nat) (ht : t < 2 ^ 31) :
    BitVec.sle (0 : BitVec 32) (BitVec.ofInt 32 ((t : Int) - 1)) = decide (1 ≤ t) := by
  cases t with
  | zero => decide
  | succ t =>
    rw [ofInt_pred _ (by omega), Nat.add_sub_cancel,
      show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
      sle_ofNat32 0 t (by omega) (by omega)]
    simp

/-- `3 <= i`, for the unrolled loops. -/
theorem sle_three_pred (t : Nat) (ht : t < 2 ^ 31) :
    BitVec.sle (3 : BitVec 32) (BitVec.ofInt 32 ((t : Int) - 1)) = decide (4 ≤ t) := by
  cases t with
  | zero => decide
  | succ t =>
    rw [ofInt_pred _ (by omega), Nat.add_sub_cancel,
      show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
      sle_ofNat32 3 t (by omega) (by omega)]
    simp

theorem run_addN (a b : Nat) (h : a + b < 2 ^ 31) (nsw : Bool) (mm : Mem) :
    (add nsw false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run
        mm = .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), mm) := by
  rw [run_add _ (by simp), BitVec.ofNat_add]
  intro _
  rw [BitVec.saddOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
  simp
  omega

theorem run_subN (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 31) (nsw : Bool) (mm : Mem) :
    (sub nsw false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run
        mm = .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - b)), mm) := by
  have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show a - b < 2 ^ 32 by omega)]
    omega
  rw [run_sub _ (by simp), e]
  intro _
  rw [BitVec.ssubOverflow, toInt_ofNat32 a ha, toInt_ofNat32 b (by omega)]
  simp
  omega

/-- `i--`: an add `nsw` of `-1` in the IR. -/
theorem run_decr (s : Nat) (hs : s < 2 ^ 31) (mm : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 s))
        (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((s : Int) - 1)), mm) := by
  have h1 : (BitVec.ofInt 32 (-1)).toInt = -1 := rfl
  have e : BitVec.ofNat 32 s + BitVec.ofInt 32 (-1) = BitVec.ofInt 32 ((s : Int) - 1) := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    rfl
  rw [run_add _ (by simp), e]
  intro _
  rw [BitVec.saddOverflow, toInt_ofNat32 s hs, h1]
  simp
  omega

/-- `i -= 4`. -/
theorem run_sub_four (s : Nat) (hs : s + 3 < 2 ^ 31) (mm : Mem) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 (s + 3)))
        (Bits.ofBitVec (4 : BitVec 32))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((s : Int) - 1)), mm) := by
  have h3 : (BitVec.ofNat 32 (s + 3)).toInt = (s + 3 : Nat) := toInt_ofNat32 _ hs
  have h4 : (4 : BitVec 32).toInt = 4 := rfl
  have e : BitVec.ofNat 32 (s + 3) - (4 : BitVec 32) = BitVec.ofInt 32 ((s : Int) - 1) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, h3, h4, BitVec.toInt_ofInt]
    congr 1
    omega
  rw [run_sub _ (by simp), e]
  intro _
  rw [BitVec.ssubOverflow, h3, h4]
  simp
  omega

/-! ## The block and the buckets -/

/-- The byte of the block at `x`, read cyclically. -/
abbrev byte (w : ByteArray) (x : Nat) : Nat := Basic.byte w x

/-- The two-byte bucket of the rotation at `x`. -/
abbrev key2 (w : ByteArray) (x : Nat) : Nat := Basic.key2 w x

theorem byte_lt (w : ByteArray) (x : Nat) : byte w x < 256 := (w.get! (x % w.size)).toNat_lt

theorem key2_lt (w : ByteArray) (x : Nat) : key2 w x < 65536 := by
  have := byte_lt w x
  have := byte_lt w (x + 1)
  unfold key2 Basic.key2
  unfold byte at *
  omega

theorem byte_of_lt {w : ByteArray} {x : Nat} (h : x < w.size) : byte w x = (w.get! x).toNat := by
  unfold byte Basic.byte
  rw [Nat.mod_eq_of_lt h]

/-- The block and the 34 bytes after it, as numbers. -/
def blockArr (w : ByteArray) : Array Nat :=
  Array.ofFn (n := w.size + 34) fun i => (w.get! (i.1 % w.size)).toNat

theorem blockArr_get (w : ByteArray) {j : Nat} (hj : j < w.size + 34) :
    (blockArr w)[j]! = byte w j := by
  unfold blockArr byte Basic.byte
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_ofFn]

/-- `j = (j >> 8) | (block[i] << 8)`: the bucket of the rotation at `i` from the one of the
rotation after it (`blocksort.c:776-786`). -/
theorem word_step (j b : Nat) (hj : j < 65536) (hb : b < 256) :
    (BitVec.ofNat 32 j).sshiftRight 8 |||
        ((((BitVec.ofNat 8 b).setWidth 16).setWidth 32) <<< 8) =
      BitVec.ofNat 32 (b * 256 + j / 256) := by
  have h1 : (BitVec.ofNat 32 j).sshiftRight 8 = BitVec.ofNat 32 (j / 256) := by
    rw [BitVec.sshiftRight_eq_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp; omega
  have h2 : (((BitVec.ofNat 8 b).setWidth 16).setWidth 32) <<< 8 = BitVec.ofNat 32 (b * 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.or_comm, show b * 256 = 2 ^ 8 * b by omega,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- The number of rotations in the bucket `b` among those from `t` on. -/
def cnt (w : ByteArray) (t b : Nat) : Nat :=
  (List.range' t (w.size - t)).countP fun x => decide (key2 w x = b)

theorem cnt_end (w : ByteArray) (b : Nat) : cnt w w.size b = 0 := by
  simp [cnt]

theorem cnt_cons (w : ByteArray) (t b : Nat) (ht : t < w.size) :
    cnt w t b = cnt w (t + 1) b + if key2 w t = b then 1 else 0 := by
  unfold cnt
  rw [show w.size - t = (w.size - (t + 1)) + 1 by omega, List.range'_succ, List.countP_cons]
  simp

theorem cnt_le (w : ByteArray) (t b : Nat) : cnt w t b ≤ w.size - t := by
  unfold cnt
  exact Nat.le_trans List.countP_le_length (by simp)

theorem cnt_zero (w : ByteArray) (b : Nat) : cnt w 0 b = countEq w b w.size := by
  unfold cnt countEq key2
  rw [Nat.sub_zero, ← List.range_eq_range']

/-! ## The entry -/

/-- The bytes at the start: the objects' and the undefined local arrays. -/
def X0 (O : Objs) : Bytes :=
  { P := O.ptr.bytes, K := O.block.bytes, F := O.ftab.bytes, B := O.budget.bytes,
    I := Array.replicate 1024 .undef, J := Array.replicate 256 .undef,
    C := Array.replicate 1024 .undef, D := Array.replicate 1024 .undef }

theorem sizes_X0 (O : Objs) : Sizes O (X0 O) := by
  constructor <;> simp [X0]

theorem upd_self {mm : Mem} {b : Nat} {B : Array Byte} (h : Has mm b B) : upd mm b B = mm := by
  obtain ⟨o, ho, _, _, hb⟩ := h
  apply Array.ext_getElem?
  intro c
  rw [upd_getElem?]
  split
  · subst c; rw [ho]; subst B; rfl
  · rfl

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

theorem mem_X0 (h : Hyps E m A O w wf) : mem E m A (X0 O) = allocs E m := by
  have d := h.distinct
  unfold mem X0
  dsimp only
  rw [upd_self (has_allocs_old h.ptr_obj h.ptr_live h.ptr_writable),
    upd_self (has_allocs_old h.block_obj h.block_live h.block_writable),
    upd_self (has_allocs_old h.ftab_obj h.ftab_live h.ftab_writable),
    upd_self (has_allocs_old h.budget_obj h.budget_live h.budget_writable),
    show upd (allocs E m) m.size (Array.replicate 1024 .undef) = allocs E m from
      upd_self (has_allocs_local E m 0 (by omega)),
    show upd (allocs E m) (m.size + 1) (Array.replicate 256 .undef) = allocs E m from
      upd_self (has_allocs_local E m 1 (by omega)),
    show upd (allocs E m) (m.size + 2) (Array.replicate 1024 .undef) = allocs E m from
      upd_self (has_allocs_local E m 2 (by omega)),
    show upd (allocs E m) (m.size + 3) (Array.replicate 1024 .undef) = allocs E m from
      upd_self (has_allocs_local E m 3 (by omega))]

/-- The arguments of a block after the entry: the arguments of the call and the local arrays. -/
abbrev lbl {α : Sort _}
    (f : Ptr → Ptr → Ptr → Ptr → Bits 32 → Bits 32 → Ptr → Ptr → Ptr → Ptr → Ptr → α)
    (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32) : α :=
  f (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
    (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0) (.mem (m.size + 1) 0)
    (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)

/-- The label of the entry block. -/
def entryLabel (A : Args) (w : ByteArray) (verb : BitVec 32) : Label :=
  .bb (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
    (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)

macro_rules
  | `(tactic| rank_lt) => `(tactic| (unfold entryLabel; rank_lt))

/-- The entry block: the four local arrays, and `verbosity < 4` skips the message. -/
theorem reach_entry (h : Hyps E m A O w wf) (verb : BitVec 32) (hv : verb.toInt < 4) :
    Reach E (entryLabel A w verb) m
      (.bb37 (BitVec.ofNat 32 65536) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0))
      (mem E m A (X0 O)) := by
  rw [mem_X0 h]
  have hs : Mem.stackUse m + 3392 ≤ E.stack := h.stack
  have r1 : Mem.reserve 1024 = 1040 := rfl
  have r2 : Mem.reserve 256 = 272 := rfl
  have u : ∀ (mm : Mem) (n : Nat),
      Mem.stackUse (mm.push (local_ E mm n)) = Mem.stackUse mm + Mem.reserve n := by
    intro mm n
    rw [Mem.stackUse_push_stack _ _ rfl rfl]
    simp [local_]
  have al : ∀ (mm : Mem) (n : Nat), Mem.stackUse mm + Mem.reserve n ≤ E.stack →
      (alloca E n).run mm = .ok (.mem mm.size 0, mm.push (local_ E mm n)) :=
    fun mm n hn => run_alloca E n mm hn
  have hbr : BitVec.sle (4 : BitVec 32) verb = false := by
    have : (4 : BitVec 32).toInt = 4 := rfl
    rw [BitVec.sle, this]
    simp; omega
  refine Reach.head (l' := .bb36 (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int))
        (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0) (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0))
    (m2 := allocs E m) ?_ (Reach.one ?_)
  · show (bb E _ _ _ _ _ _ _).run m = _
    unfold bb
    rw [run_bind, al m 1024 (by omega)]
    dsimp only
    rw [run_bind, al _ 256 (by rw [u]; omega)]
    dsimp only
    rw [run_bind, al _ 1024 (by rw [u, u]; omega)]
    dsimp only
    rw [run_bind, al _ 1024 (by rw [u, u, u]; omega)]
    dsimp only
    rw [Bits.sle_ofBitVec, hbr, run_bind, Bits.run_branch]
    simp [allocs]; rfl
  · rfl

/-! ## `ftab` cleared -/

/-- The bytes while `ftab` is cleared: the entries `t ≤ b < 65537` are 0. -/
structure Cleared (O : Objs) (t : Nat) (F : Array Byte) : Prop where
  cells : ∀ b, t ≤ b → b < 65537 → Cell 32 F 0 b 0
  outside : Outside F O.ftab.bytes 0 (4 * 65537)

theorem reach_clear (h : Hyps E m A O w wf) (verb : BitVec 32) (t : Nat) (ht : t ≤ 65537)
    (F : Array Byte) (hF : Cleared O t F) :
    ∃ F', Cleared O 0 F' ∧
      Reach E (lbl (.bb37 (BitVec.ofInt 32 ((t : Int) - 1))) m A w verb)
        (mem E m A { X0 O with F := F })
        (lbl .bb44 m A w verb) (mem E m A { X0 O with F := F' }) := by
  induction t generalizing F with
  | zero =>
    refine ⟨F, hF, Reach.one ?_⟩
    show (bb37 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb37
    rw [Bits.sle_ofBitVec, sle_zero_pred 0 (by omega), run_bind, Bits.run_branch]
    rfl
  | succ s ih =>
    have hs : Sizes O { X0 O with F := F } := by
      have := sizes_X0 O
      exact { this with F := by simpa using hF.outside.1 }
    have hsz : 4 * 65537 ≤ F.size := by rw [hF.outside.1]; exact h.ftab_size
    have hF' : Cleared O s (wr 32 F 0 s 0) := by
      refine ⟨fun b hb hb' => ?_, outside_wr hF.outside (by omega) (by omega)⟩
      by_cases e : b = s
      · subst e; exact cell_wr_same (by omega)
      · rw [cell_wr_ne e]; exact hF.cells b (by omega) hb'
    obtain ⟨F'', h'', hr⟩ := ih (by omega) _ hF'
    refine ⟨F'', h'', Reach.head (l' := lbl (.bb39 · · · · · · · · · · · (BitVec.ofNat 32 s))
        m A w verb) (m2 := mem E m A { X0 O with F := F }) ?_
      (Reach.head (m2 := mem E m A { X0 O with F := wr 32 F 0 s 0 }) ?_ hr)⟩
    · show (bb37 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb37
      rw [Bits.sle_ofBitVec, sle_zero_pred _ (by omega), run_bind, Bits.run_branch,
        ofInt_pred (s + 1) (by omega), Nat.add_sub_cancel]
      simp; rfl
    · show (bb39 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb39
      rw [run_bind, run_index_sext s (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs s (by omega)]
      dsimp only
      rw [run_bind, show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        store_F h hs s 0 (by omega)]
      dsimp only
      rw [run_bind, run_decr s (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec]

/-! ## The counts -/

/-- The index `i` of one of the four rotations of a trip of an unrolled loop, as the IR computes
it: `sub nsw` from the counter. -/
theorem run_ix (x k : Nat) (hk : k ≤ x) (hx : x < 2 ^ 31) (mm : Mem) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 x)) (Bits.ofBitVec (BitVec.ofNat 32 k))).run
        mm = .ok (Bits.ofBitVec (BitVec.ofNat 32 (x - k)), mm) :=
  run_subN x k hk hx true mm

/-- One rotation of the counting loops (`blocksort.c:775-777`), with the index `ix`: the
quadrant value cleared and the bucket counted. -/
def countOne (arg23 arg24 arg25 : Ptr) (ix : M (Bits 32)) (j : Bits 32) : M (Bits 32) := do
  let a ← ix
  let a0 ← (a.signExtend 64).index
  let q ← gep arg24 [a0 * 2]
  store (Bits.ofBitVec (0 : BitVec 16)) q 2
  let hi ← ashr j (Bits.ofBitVec (8 : BitVec 32))
  let b ← ix
  let b0 ← (b.signExtend 64).index
  let p ← gep arg23 [b0]
  let c ← load 8 p 1
  let lo ← shl false false ((c.setWidth 16).setWidth 32) (Bits.ofBitVec (8 : BitVec 32))
  let v := (hi ||| lo)
  let v0 ← (v.signExtend 64).index
  let f ← gep arg25 [v0 * 4]
  let n ← load 32 f 4
  let n' ← add false false n (Bits.ofBitVec (1 : BitVec 32))
  store n' f 4
  pure v

/-- The bytes while the rotations are counted: those from `t` on are done. -/
structure Counting (O : Objs) (w : ByteArray) (A : Args) (t : Nat) (K F : Array Byte) :
    Prop where
  block : Words 8 K 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat)
  quad : ∀ j, t ≤ j → j < w.size → Cell 16 K A.qo j 0
  block_outside : K.size = O.block.bytes.size ∧ ∀ k,
    (k < A.qo ∨ A.qo + 2 * (w.size + 34) ≤ k) → K[k]! = O.block.bytes[k]!
  ftab : ∀ b, b < 65537 → Cell 32 F 0 b (cnt w t b)
  ftab_outside : Outside F O.ftab.bytes 0 (4 * 65537)

theorem countOne_run (h : Hyps E m A O w wf) (t j : Nat) (ht : t < w.size) (hj : j < 65536)
    (hj' : j / 256 = byte w (t + 1)) (X : Bytes) (hs : Sizes O X)
    (hc : Counting O w A (t + 1) X.K X.F) (ix : M (Bits 32))
    (hix : ∀ mm : Mem, ix.run mm = .ok (Bits.ofBitVec (BitVec.ofNat 32 t), mm)) :
    ∃ K' F', Counting O w A t K' F' ∧ Sizes O { X with K := K', F := F' } ∧
      (countOne (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0) ix
          (BitVec.ofNat 32 j)).run (mem E m A X) =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (key2 w t)),
          mem E m A { X with K := K', F := F' }) := by
  have hn := h.n_le
  have hqa := h.quad_after
  have hqs := h.quad_size
  have hfs := h.ftab_size
  have hKs : X.K.size = O.block.bytes.size := hs.K
  have hFs : X.F.size = O.ftab.bytes.size := hs.F
  let K' := wr 16 X.K A.qo t 0
  let k := key2 w t
  have hk : k < 65536 := key2_lt w t
  let F' := wr 32 X.F 0 k (cnt w (t + 1) k + 1)
  have hsK : Sizes O { X with K := K' } := { hs with K := by simp [K', hKs] }
  have hsKF : Sizes O { X with K := K', F := F' } :=
    { hsK with F := by simp [F', hFs] }
  have hblock : Words 8 K' 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat) :=
    words_wr_disjoint hc.block (Or.inl (by simp; omega))
  have hb : Cell 8 K' 0 t (byte w t) := by
    have := hblock.2 t (by simpa using ht)
    rwa [getElem!_pos _ t (by simpa using ht), Array.getElem_ofFn, ← byte_of_lt ht] at this
  have hv : byte w t * 256 + j / 256 = k := by
    rw [hj']
    rfl
  refine ⟨K', F', ?_, hsKF, ?_⟩
  · refine ⟨hblock, fun x hx hxn => ?_, ⟨by simp [K', hc.block_outside.1], fun i hi => ?_⟩,
      fun b hb' => ?_, outside_wr hc.ftab_outside (by omega) (by omega)⟩
    · by_cases e : x = t
      · subst e; exact cell_wr_same (by omega)
      · rw [show K' = wr 16 X.K A.qo t 0 from rfl, cell_wr_ne e]
        exact hc.quad x (by omega) hxn
    · rw [show K' = wr 16 X.K A.qo t 0 from rfl]
      unfold wr
      rw [writeBytes_get!_outside _ _ _ _ (by simp; omega)]
      exact hc.block_outside.2 i hi
    · by_cases e : b = k
      · subst e
        have : cnt w t k = cnt w (t + 1) k + 1 := by
          rw [cnt_cons w t k ht]; simp [k]
        rw [this]
        exact cell_wr_same (by omega)
      · rw [show F' = wr 32 X.F 0 k (cnt w (t + 1) k + 1) from rfl, cell_wr_ne e]
        have : cnt w t b = cnt w (t + 1) b := by
          rw [cnt_cons w t b ht, ite_eq_right (Ne.symm e)]
          rfl
        rw [this]
        exact hc.ftab b hb'
  · have hcnt := cnt_le w (t + 1) k
    unfold countOne
    rw [run_bind, hix]
    dsimp only
    rw [run_bind, run_index_sext t (by omega)]
    dsimp only
    rw [run_bind, gep_quad h hs t (by omega)]
    dsimp only
    rw [run_bind, show (0 : BitVec 16) = BitVec.ofNat 16 0 from rfl,
      store_quad h hs t 0 (by omega)]
    dsimp only
    rw [run_bind, run_ashr (by decide)]
    dsimp only
    rw [run_bind, hix]
    dsimp only
    rw [run_bind, run_index_sext t (by omega)]
    dsimp only
    rw [run_bind, gep_blk h hsK t (by omega)]
    dsimp only
    rw [run_bind, load_blk h hsK t (byte w t) (by omega) hb]
    dsimp only
    rw [run_bind]
    simp only [Bits.setWidth_ofBitVec]
    rw [run_shl (by decide)]
    dsimp only
    rw [Bits.or_ofBitVec,
      show (8 : BitVec 32).toNat = 8 from rfl,
      word_step j (byte w t) hj (byte_lt w t), hv, run_bind, run_index_sext k (by omega)]
    dsimp only
    rw [run_bind, gep_F h hsK k (by omega)]
    dsimp only
    rw [run_bind, load_F h hsK k (cnt w (t + 1) k) (by omega) (hc.ftab k (by omega))]
    dsimp only
    rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_addN _ 1 (by omega)]
    dsimp only
    rw [run_bind, store_F h hsK k _ (by omega)]
    rfl

theorem bb52_eq (arg : Ptr) (arg23 : Ptr) (arg24 : Ptr) (arg25 : Ptr) (arg26 arg27 : Bits 32)
    (arg28 i i29 i30 i31 : Ptr) (x j : Bits 32) :
    bb52 E arg arg23 arg24 arg25 arg26 arg27 arg28 i i29 i30 i31 x j = (do
      let j1 ← countOne arg23 arg24 arg25 (pure x) j
      let j2 ← countOne arg23 arg24 arg25 (sub true false x (Bits.ofBitVec (1 : BitVec 32))) j1
      let j3 ← countOne arg23 arg24 arg25 (sub true false x (Bits.ofBitVec (2 : BitVec 32))) j2
      let j4 ← countOne arg23 arg24 arg25 (sub true false x (Bits.ofBitVec (3 : BitVec 32))) j3
      let x' ← sub true false x (Bits.ofBitVec (4 : BitVec 32))
      pure (.jump (.bb50 (Bits.phi x') (Bits.phi j4) arg arg23 arg24 arg25 arg26 arg27 arg28 i i29
        i30 i31))) := by
  unfold bb52 countOne
  simp only [bind_assoc, pure_bind]

theorem bb120_eq (arg : Ptr) (arg23 : Ptr) (arg24 : Ptr) (arg25 : Ptr) (arg26 arg27 : Bits 32)
    (arg28 i i29 i30 i31 : Ptr) (x j : Bits 32) :
    bb120 E arg arg23 arg24 arg25 arg26 arg27 arg28 i i29 i30 i31 x j = (do
      let j1 ← countOne arg23 arg24 arg25 (pure x) j
      let x' ← add true false x (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
      pure (.jump (.bb118 (Bits.phi x') (Bits.phi j1) arg arg23 arg24 arg25 arg26 arg27 arg28 i i29
        i30 i31))) := by
  unfold bb120 countOne
  simp only [bind_assoc, pure_bind]

theorem key2_div (w : ByteArray) (t : Nat) : key2 w t / 256 = byte w t := by
  have := byte_lt w (t + 1)
  unfold key2 Basic.key2
  unfold byte at *
  omega

/-- The loop that counts one rotation at a time (`blocksort.c:788-792`). -/
theorem reach_count1 (h : Hyps E m A O w wf) (verb : BitVec 32) (t j : Nat) (ht : t ≤ w.size)
    (hj : j < 65536) (hj' : j / 256 = byte w t) (X : Bytes) (hs : Sizes O X)
    (hc : Counting O w A t X.K X.F) :
    ∃ K' F', Counting O w A 0 K' F' ∧
      Reach E (lbl (.bb118 (BitVec.ofInt 32 ((t : Int) - 1)) (BitVec.ofNat 32 j)) m A w verb)
        (mem E m A X)
        (lbl (.bb138 (BitVec.ofNat 32 0)) m A w verb)
        (mem E m A { X with K := K', F := F' }) := by
  have hn := h.n_le
  induction t generalizing j X with
  | zero =>
    refine ⟨X.K, X.F, hc, Reach.one ?_⟩
    show (bb118 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb118
    rw [Bits.sle_ofBitVec, sle_zero_pred 0 (by omega), run_bind, Bits.run_branch]
    rfl
  | succ s ih =>
    obtain ⟨K1, F1, hc1, hs1, hr1⟩ := countOne_run h s j (by omega) hj hj' X hs hc
      (pure (BitVec.ofNat 32 s)) (fun _ => rfl)
    obtain ⟨K2, F2, hc2, hr2⟩ := ih (key2 w s) (by omega) (key2_lt w s) (key2_div w s)
      { X with K := K1, F := F1 } hs1 hc1
    refine ⟨K2, F2, hc2, Reach.head (l' := lbl (.bb120 · · · · · · · · · · ·
        (BitVec.ofNat 32 s) (BitVec.ofNat 32 j)) m A w verb) (m2 := mem E m A X) ?_
      (Reach.head (m2 := mem E m A { X with K := K1, F := F1 }) ?_ hr2)⟩
    · show (bb118 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb118
      rw [Bits.sle_ofBitVec, sle_zero_pred _ (by omega), run_bind, Bits.run_branch,
        ofInt_pred (s + 1) (by omega), Nat.add_sub_cancel]
      simp; rfl
    · show (bb120 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      rw [bb120_eq, run_bind, hr1]
      dsimp only
      rw [run_bind, run_decr s (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec, Bits.phi_ofBitVec]

/-- The unrolled loop (`blocksort.c:774-787`), then the one that finishes it. -/
theorem reach_count4 (h : Hyps E m A O w wf) (verb : BitVec 32) (t j : Nat) (ht : t ≤ w.size)
    (hj : j < 65536) (hj' : j / 256 = byte w t) (X : Bytes) (hs : Sizes O X)
    (hc : Counting O w A t X.K X.F) :
    ∃ K' F', Counting O w A 0 K' F' ∧
      Reach E (lbl (.bb50 (BitVec.ofInt 32 ((t : Int) - 1)) (BitVec.ofNat 32 j)) m A w verb)
        (mem E m A X)
        (lbl (.bb138 (BitVec.ofNat 32 0)) m A w verb)
        (mem E m A { X with K := K', F := F' }) := by
  have hn := h.n_le
  induction t using Nat.strong_induction_on generalizing j X with
  | _ t ih =>
    by_cases h4 : 4 ≤ t
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
      have hx : ∀ (k : Nat), k ≤ s + 3 → ∀ mm : Mem,
          (sub true false (Bits.ofBitVec (BitVec.ofNat 32 (s + 3)))
            (Bits.ofBitVec (BitVec.ofNat 32 k))).run mm =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (s + 3 - k)), mm) :=
        fun k hk mm => run_ix (s + 3) k hk (by omega) mm
      obtain ⟨K1, F1, hc1, hs1, hr1⟩ := countOne_run h (s + 3) j (by omega) hj hj' X hs hc
        (pure (BitVec.ofNat 32 (s + 3))) (fun _ => rfl)
      obtain ⟨K2, F2, hc2, hs2, hr2⟩ := countOne_run h (s + 2) (key2 w (s + 3)) (by omega)
        (key2_lt w _) (key2_div w _) _ hs1 hc1 _ (hx 1 (by omega))
      obtain ⟨K3, F3, hc3, hs3, hr3⟩ := countOne_run h (s + 1) (key2 w (s + 2)) (by omega)
        (key2_lt w _) (key2_div w _) _ hs2 hc2 _ (hx 2 (by omega))
      obtain ⟨K4, F4, hc4, hs4, hr4⟩ := countOne_run h s (key2 w (s + 1)) (by omega)
        (key2_lt w _) (key2_div w _) _ hs3 hc3 _ (hx 3 (by omega))
      obtain ⟨K5, F5, hc5, hr5⟩ := ih s (by omega) (key2 w s) (by omega) (key2_lt w _)
        (key2_div w _) _ hs4 hc4
      refine ⟨K5, F5, hc5, Reach.head (l' := lbl (.bb52 · · · · · · · · · · ·
          (BitVec.ofNat 32 (s + 3)) (BitVec.ofNat 32 j)) m A w verb) (m2 := mem E m A X) ?_
        (Reach.head (m2 := mem E m A { X with K := K4, F := F4 }) ?_ hr5)⟩
      · show (bb50 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        unfold bb50
        rw [Bits.sle_ofBitVec, sle_three_pred _ (by omega), run_bind, Bits.run_branch,
          ofInt_pred (s + 4) (by omega), show s + 4 - 1 = s + 3 by omega]
        simp; rfl
      · show (bb52 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        rw [bb52_eq, run_bind, hr1]
        dsimp only
        rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hr2]
        dsimp only
        rw [run_bind, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl, hr3]
        dsimp only
        rw [run_bind, show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl, hr4]
        dsimp only
        rw [run_bind, run_sub_four s (by omega)]
        dsimp only
        rw [run_pure, Bits.phi_ofBitVec, Bits.phi_ofBitVec]
    · obtain ⟨K', F', hc', hr⟩ := reach_count1 h verb t j ht hj hj' X hs hc
      refine ⟨K', F', hc', Reach.head (m2 := mem E m A X) ?_ hr⟩
      show (bb50 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb50
      rw [Bits.sle_ofBitVec, sle_three_pred _ (by omega), run_bind, Bits.run_branch,
        decide_eq_false h4]
      simp; rfl

/-! ## The overshoot -/

/-- The bytes while the 34 bytes of the overshoot are written: `t` of them are. -/
structure Copying (O : Objs) (w : ByteArray) (A : Args) (t : Nat) (K : Array Byte) : Prop where
  block : ∀ j, j < w.size + t → Cell 8 K 0 j (byte w j)
  quad : ∀ j, j < w.size + t → Cell 16 K A.qo j 0
  block_outside : K.size = O.block.bytes.size ∧ ∀ k, w.size + 34 ≤ k →
    (k < A.qo ∨ A.qo + 2 * (w.size + 34) ≤ k) → K[k]! = O.block.bytes[k]!

theorem byte_add_size (w : ByteArray) (t : Nat) : byte w (w.size + t) = byte w t := by
  unfold byte Basic.byte
  rw [Nat.add_mod_left]

theorem reach_copy (h : Hyps E m A O w wf) (verb : BitVec 32) (t : Nat) (ht : t ≤ 34)
    (X : Bytes) (hs : Sizes O X) (hc : Copying O w A t X.K) :
    ∃ K', Copying O w A 34 K' ∧
      Reach E (lbl (.bb138 (BitVec.ofNat 32 t)) m A w verb) (mem E m A X)
        (lbl .bb152 m A w verb) (mem E m A { X with K := K' }) := by
  have hn := h.n_le
  have hn' := h.n_ge
  have hqa := h.quad_after
  have hqs := h.quad_size
  induction hk : 34 - t generalizing t X with
  | zero =>
    have : t = 34 := by omega
    subst this
    refine ⟨X.K, hc, Reach.one ?_⟩
    show (bb138 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb138
    rw [Bits.slt_ofBitVec, show (34 : BitVec 32) = BitVec.ofNat 32 34 from rfl,
      slt_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch]
    rfl
  | succ d ih =>
    have htlt : t < 34 := by omega
    have hKs : X.K.size = O.block.bytes.size := hs.K
    let K1 := wr 8 X.K 0 (w.size + t) (byte w t)
    let K2 := wr 16 K1 A.qo (w.size + t) 0
    have hs1 : Sizes O { X with K := K1 } := { hs with K := by simp [K1, hKs] }
    have hs2 : Sizes O { X with K := K2 } := { hs with K := by simp [K2, K1, hKs] }
    have hc2 : Copying O w A (t + 1) K2 := by
      refine ⟨fun j hj => ?_, fun j hj => ?_, ⟨by simp [K2, K1, hc.block_outside.1],
        fun k hk1 hk2 => ?_⟩⟩
      · rw [show K2 = wr 16 K1 A.qo (w.size + t) 0 from rfl, cell_wr_disjoint (by omega)]
        by_cases e : j = w.size + t
        · subst e
          rw [byte_add_size]
          exact cell_wr_same (by omega)
        · rw [show K1 = wr 8 X.K 0 (w.size + t) (byte w t) from rfl, cell_wr_ne e]
          exact hc.block j (by omega)
      · by_cases e : j = w.size + t
        · subst e
          exact cell_wr_same (by simp [K1]; omega)
        · rw [show K2 = wr 16 K1 A.qo (w.size + t) 0 from rfl, cell_wr_ne e,
            show K1 = wr 8 X.K 0 (w.size + t) (byte w t) from rfl, cell_wr_disjoint (by omega)]
          exact hc.quad j (by omega)
      · rw [show K2 = wr 16 K1 A.qo (w.size + t) 0 from rfl]
        unfold wr
        rw [writeBytes_get!_outside _ _ _ _ (by simp; omega),
          show K1 = wr 8 X.K 0 (w.size + t) (byte w t) from rfl]
        unfold wr
        rw [writeBytes_get!_outside _ _ _ _ (by simp; omega)]
        exact hc.block_outside.2 k hk1 hk2
    obtain ⟨K', hc', hr⟩ := ih (t + 1) (by omega) { X with K := K2 } hs2 hc2 (by omega)
    refine ⟨K', hc', Reach.head (l' := lbl (.bb140 · · · · · · · · · · · (BitVec.ofNat 32 t))
        m A w verb) (m2 := mem E m A X) ?_
      (Reach.head (m2 := mem E m A { X with K := K2 }) ?_ hr)⟩
    · show (bb138 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb138
      rw [Bits.slt_ofBitVec, show (34 : BitVec 32) = BitVec.ofNat 32 34 from rfl,
        slt_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch, decide_eq_true htlt]
      simp; rfl
    · show (bb140 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb140
      have hadd := run_addN w.size t (by omega) true
      rw [run_bind, run_index_sext t (by omega)]
      dsimp only
      rw [run_bind, gep_blk h hs t (by omega)]
      dsimp only
      rw [run_bind, loadByte_blk h hs t (byte w t) (by omega) (hc.block t (by omega))]
      dsimp only
      rw [run_bind, hadd]
      dsimp only
      rw [run_bind, run_index_sext (w.size + t) (by omega)]
      dsimp only
      rw [run_bind, gep_blk h hs (w.size + t) (by omega)]
      dsimp only
      rw [run_bind, storeByte_blk h hs (w.size + t) (byte w t) (by omega)]
      dsimp only
      rw [run_bind, hadd]
      dsimp only
      rw [run_bind, run_index_sext (w.size + t) (by omega)]
      dsimp only
      rw [run_bind, gep_quad h hs1 (w.size + t) (by omega)]
      dsimp only
      rw [run_bind, show (0 : BitVec 16) = BitVec.ofNat 16 0 from rfl,
        store_quad h hs1 (w.size + t) 0 (by omega)]
      dsimp only
      rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        run_addN t 1 (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec]

/-! ## The running sums -/

/-- The bytes while the counts are added up: the entries below `i` are sums. -/
structure Summing (O : Objs) (w : ByteArray) (i : Nat) (F : Array Byte) : Prop where
  sums : ∀ b, b < i → b < 65537 → Cell 32 F 0 b (countLe w b)
  counts : ∀ b, i ≤ b → b < 65537 → Cell 32 F 0 b (countEq w b w.size)
  outside : Outside F O.ftab.bytes 0 (4 * 65537)

theorem countLe_le (w : ByteArray) (b : Nat) : countLe w b ≤ w.size :=
  Nat.le_trans List.countP_le_length (by simp)

theorem reach_sums (h : Hyps E m A O w wf) (verb : BitVec 32) (i : Nat) (hi : 1 ≤ i)
    (hi' : i ≤ 65537) (X : Bytes) (hs : Sizes O X) (hc : Summing O w i X.F) :
    ∃ F', Summing O w 65537 F' ∧
      Reach E (lbl (.bb158 (BitVec.ofNat 32 i)) m A w verb) (mem E m A X)
        (lbl .bb171 m A w verb) (mem E m A { X with F := F' }) := by
  have hn := h.n_le
  have hfs := h.ftab_size
  induction hk : 65537 - i generalizing i X with
  | zero =>
    have : i = 65537 := by omega
    subst this
    refine ⟨X.F, hc, Reach.one ?_⟩
    show (bb158 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb158
    rw [Bits.sle_ofBitVec, show (65536 : BitVec 32) = BitVec.ofNat 32 65536 from rfl,
      sle_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch]
    rfl
  | succ d ih =>
    have hilt : i < 65537 := by omega
    have hFs : X.F.size = O.ftab.bytes.size := hs.F
    let F1 := wr 32 X.F 0 i (countLe w i)
    have hs1 : Sizes O { X with F := F1 } := { hs with F := by simp [F1, hFs] }
    have hc1 : Summing O w (i + 1) F1 := by
      refine ⟨fun b hb hb' => ?_, fun b hb hb' => ?_,
        outside_wr hc.outside (by omega) (by omega)⟩
      · by_cases e : b = i
        · subst e; exact cell_wr_same (by omega)
        · rw [show F1 = wr 32 X.F 0 i (countLe w i) from rfl, cell_wr_ne e]
          exact hc.sums b (by omega) hb'
      · rw [show F1 = wr 32 X.F 0 i (countLe w i) from rfl, cell_wr_ne (by omega)]
        exact hc.counts b (by omega) hb'
    obtain ⟨F', hc', hr⟩ := ih (i + 1) (by omega) (by omega) { X with F := F1 } hs1 hc1 (by omega)
    refine ⟨F', hc', Reach.head (l' := lbl (.bb160 · · · · · · · · · · · (BitVec.ofNat 32 i))
        m A w verb) (m2 := mem E m A X) ?_
      (Reach.head (m2 := mem E m A { X with F := F1 }) ?_ hr)⟩
    · show (bb158 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb158
      rw [Bits.sle_ofBitVec, show (65536 : BitVec 32) = BitVec.ofNat 32 65536 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega), run_bind, Bits.run_branch,
        decide_eq_true (by omega : i ≤ 65536)]
      simp; rfl
    · show (bb160 E _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      unfold bb160
      have hsum : countEq w i w.size + countLe w (i - 1) = countLe w i := by
        have h5 := Radix.countLe_eq w i
        have h6 := Radix.countLt_succ w (i - 1)
        rw [show i - 1 + 1 = i by omega] at h6
        omega
      rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        run_subN i 1 hi (by omega)]
      dsimp only
      rw [run_bind, run_index_sext (i - 1) (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs (i - 1) (by omega)]
      dsimp only
      rw [run_bind, load_F h hs (i - 1) (countLe w (i - 1)) (by omega)
        (hc.sums _ (by omega) (by omega))]
      dsimp only
      rw [run_bind, run_index_sext i (by omega)]
      dsimp only
      rw [run_bind, gep_F h hs i (by omega)]
      dsimp only
      rw [run_bind, load_F h hs i (countEq w i w.size) hilt (hc.counts _ (by omega) hilt)]
      dsimp only
      rw [run_bind, run_add (by simp) (by simp)]
      dsimp only
      rw [← BitVec.ofNat_add, hsum, run_bind, store_F h hs i _ hilt]
      dsimp only
      rw [run_bind, run_addN i 1 (by omega)]
      dsimp only
      rw [run_pure, Bits.phi_ofBitVec]

/-! ## The phase -/

/-- What the counting phase leaves. -/
structure Counted (O : Objs) (w : ByteArray) (A : Args) (X : Bytes) : Prop where
  sizes : Sizes O X
  p : X.P = O.ptr.bytes
  b : X.B = O.budget.bytes
  block : Copying O w A 34 X.K
  ftab : ∀ b, b < 65537 → Cell 32 X.F 0 b (countLe w b)
  ftab_outside : Outside X.F O.ftab.bytes 0 (4 * 65537)

theorem reach_counted (h : Hyps E m A O w wf) (verb : BitVec 32) (hv : verb.toInt < 4) :
    ∃ X, Counted O w A X ∧
      Reach E (entryLabel A w verb) m (lbl .bb171 m A w verb) (mem E m A X) := by
  have hn := h.n_le
  have hn' := h.n_ge
  have hqa := h.quad_after
  have hqs := h.quad_size
  obtain ⟨F1, hF1, r1⟩ := reach_clear h verb 65537 (by omega) O.ftab.bytes
    ⟨fun b hb hb' => absurd hb' (by omega), outside_refl _ _ _⟩
  have hs1 : Sizes O { X0 O with F := F1 } :=
    { sizes_X0 O with F := by simpa using hF1.outside.1 }
  -- `j = block[0] << 8`
  have hb0 : Cell 8 O.block.bytes 0 0 (byte w 0) := by
    have := h.block_bytes.2 0 (by simp; omega)
    rwa [getElem!_pos _ 0 (by simp; omega), Array.getElem_ofFn, ← byte_of_lt (by omega)] at this
  have hb0lt := byte_lt w 0
  have hshl : (((BitVec.ofNat 8 (byte w 0)).setWidth 32) <<< 8) =
      BitVec.ofNat 32 (byte w 0 * 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have r2 : Reach E (lbl .bb44 m A w verb) (mem E m A { X0 O with F := F1 })
      (lbl (.bb50 (BitVec.ofInt 32 ((w.size : Int) - 1)) (BitVec.ofNat 32 (byte w 0 * 256)))
        m A w verb) (mem E m A { X0 O with F := F1 }) := by
    refine Reach.one ?_
    show (bb44 E _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb44
    rw [run_bind, gep_blk0 h hs1]
    dsimp only
    rw [run_bind, load_blk0 h hs1 (byte w 0) hb0]
    dsimp only
    rw [run_bind]
    simp only [Bits.setWidth_ofBitVec]
    rw [run_shl (by decide)]
    dsimp only
    rw [run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_subN _ 1 (by omega) (by omega)]
    dsimp only
    rw [run_pure, Bits.phi_ofBitVec, Bits.phi_ofBitVec,
      show (8 : BitVec 32).toNat = 8 from rfl, hshl, ofInt_pred _ (by omega)]
  have hcount : Counting O w A w.size O.block.bytes F1 := by
    refine ⟨h.block_bytes, fun j hj hj' => absurd hj' (by omega), ⟨rfl, fun _ _ => rfl⟩,
      fun b hb => ?_, hF1.outside⟩
    rw [cnt_end]
    exact hF1.cells b (by omega) hb
  obtain ⟨K2, F2, hc2, r3⟩ := reach_count4 h verb w.size (byte w 0 * 256) (Nat.le_refl _)
    (by omega) (by
      have : byte w w.size = byte w 0 := by simpa using byte_add_size w 0
      omega) { X0 O with F := F1 } hs1 hcount
  have hs2 : Sizes O { X0 O with K := K2, F := F2 } :=
    { sizes_X0 O with K := hc2.block_outside.1, F := by simpa using hc2.ftab_outside.1 }
  have hcopy : Copying O w A 0 K2 := by
    refine ⟨fun j hj => ?_, fun j hj => hc2.quad j (by omega) hj,
      ⟨hc2.block_outside.1, fun k _ hk => hc2.block_outside.2 k hk⟩⟩
    have hj' : j < w.size := by omega
    have := hc2.block.2 j (by simpa using hj')
    rwa [getElem!_pos _ j (by simpa using hj'), Array.getElem_ofFn, ← byte_of_lt hj'] at this
  obtain ⟨K3, hc3, r4⟩ := reach_copy h verb 0 (by omega) { X0 O with K := K2, F := F2 } hs2 hcopy
  have hs3 : Sizes O { X0 O with K := K3, F := F2 } :=
    { hs2 with K := hc3.block_outside.1 }
  have r5 : Reach E (lbl .bb152 m A w verb) (mem E m A { X0 O with K := K3, F := F2 })
      (lbl (.bb158 (BitVec.ofNat 32 1)) m A w verb)
      (mem E m A { X0 O with K := K3, F := F2 }) := by
    have hbr : BitVec.sle (4 : BitVec 32) verb = false := by
      have : (4 : BitVec 32).toInt = 4 := rfl
      rw [BitVec.sle, this]
      simp; omega
    refine Reach.head (l' := lbl .bb157 m A w verb)
      (m2 := mem E m A { X0 O with K := K3, F := F2 }) ?_ (Reach.one rfl)
    show (bb152 E _ _ _ _ _ _ _ _ _ _ _).run _ = _
    unfold bb152
    rw [Bits.sle_ofBitVec, hbr, run_bind, Bits.run_branch]
    rfl
  have hsum : Summing O w 1 F2 := by
    refine ⟨fun b hb _ => ?_, fun b _ hb' => ?_, hc2.ftab_outside⟩
    · have : b = 0 := by omega
      subst this
      have e : countLe w 0 = cnt w 0 0 := by
        rw [cnt_zero, Radix.countLe_eq, Radix.countLt_zero, Nat.zero_add]
      rw [e]
      exact hc2.ftab 0 (by omega)
    · rw [← cnt_zero]
      exact hc2.ftab b hb'
  obtain ⟨F4, hc4, r6⟩ := reach_sums h verb 1 (by omega) (by omega)
    { X0 O with K := K3, F := F2 } hs3 hsum
  refine ⟨{ X0 O with K := K3, F := F4 }, ?_, ?_⟩
  · exact ⟨{ hs3 with F := by simpa using hc4.outside.1 }, rfl, rfl, hc3,
      fun b hb => hc4.sums b hb hb, hc4.outside⟩
  · have r0 := reach_entry h verb hv
    have r01 : Reach E (entryLabel A w verb) m (lbl .bb44 m A w verb)
        (mem E m A { X0 O with F := F1 }) := by
      refine r0.trans ?_
      have e : BitVec.ofNat 32 65536 = BitVec.ofInt 32 ((65537 : Nat) - 1 : Int) := by decide
      rw [e]
      exact r1
    exact r01.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))

end

end Bzip2.Bridge.Fn.mainSort

import fn.mainSort.BucketsMem
import fn.mainQSort3.Spec
import fn.mainSimpleSort.Mem
import Bzip2.Proofs.Compress.MainSort.Quick
import Bzip2.Proofs.Compress.MainSort.Step2

/-!
# The main bucket loop: the call of `mainQSort3`

Step 1 of a trip calls `mainQSort3` on an unsorted small bucket (`blocksort.c:897-900`).
`Callee` says what the caller of `mainSort` gives for these calls: `mainQSort3` meets its `Spec`,
the stack has room for its frame below `mainSort`'s, and the global `incs`, which
`mainSimpleSort` reads, holds the gaps. `sort_call` runs the call: it leaves the rotation map and
the budget of the Oracle's `quickSort`, and its six arrays as dead stack objects.

The budget can be negative after the call, which `Holds` cannot say (its budget is a natural
number); `Left` is `Holds` with the budget as an `Int32`.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Bridge.Fn.mainSimpleSort (Lay putWords putWords_size putWords_get! readBytes_putWords)
open private quickSort gaps from Bzip2.Oracle.Compress.MainSort

/-- What the calls of `mainQSort3` need beyond `Hyps`. -/
structure Callee (E : Env) (m : Mem) (A : Args) : Prop where
  /-- `mainQSort3` meets its `Spec` (`fn/mainQSort3/Proof.lean`, `entry_spec`) -/
  spec : mainQSort3.Spec E (E.call "mainQSort3")
  /-- room for `mainSort`'s local arrays and `mainQSort3`'s frame below them -/
  room : StackRoom E m (frameBytes + 1296)
  /-- the table `incs` (`blocksort.c:479-482`) is an object of its own and holds the gaps -/
  incs : ∃ (kg : Nat) (obg : Obj), E.glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    A.pb ≠ kg ∧ A.bb ≠ kg ∧ A.fb ≠ kg ∧ A.kb ≠ kg

/-- The values of `quadrant` are `UInt16`s. -/
def QuadLt (w : ByteArray) (q : Array Nat) : Prop := ∀ i < w.size + 34, q[i]! < 2 ^ 16

/-- `Holds`, with the budget as the `Int32` it is. -/
structure Left (O : Objs) (w : ByteArray) (A : Args) (s : Model.MainState) (X : Bytes) :
    Prop where
  p : Words 32 X.P 0 s.2.2.1
  p_outside : Outside X.P O.ptr.bytes 0 (4 * w.size)
  block : Words 8 X.K 0 (Array.ofFn (n := w.size + 34) fun i => (w.get! (i.1 % w.size)).toNat)
  quad : Words 16 X.K A.qo s.2.1
  block_outside : X.K.size = O.block.bytes.size ∧ ∀ k, w.size + 34 ≤ k →
    (k < A.qo ∨ A.qo + 2 * (w.size + 34) ≤ k) → X.K[k]! = O.block.bytes[k]!
  ftab : Words 32 X.F 0 (ftabWords (Model.counts w) s.2.2.2.2.1)
  ftab_outside : Outside X.F O.ftab.bytes 0 (4 * 65537)
  /-- `*budget` -/
  budget : readBytes X.B 0 4 = encode 32 (BitVec.ofInt 32 s.2.2.2.2.2)
  budget_outside : Outside X.B O.budget.bytes 0 4
  order : Words 32 X.I 0 (order w)
  order_size : X.I.size = 1024
  bigDone : Words 8 X.J 0 (s.2.2.2.1.map Bool.toNat)
  bigDone_size : X.J.size = 256
  copyStart_size : X.C.size = 1024
  copyEnd_size : X.D.size = 1024

theorem Left.holds {O : Objs} {w : ByteArray} {A : Args} {s : Model.MainState} {X : Bytes}
    (H : Left O w A s X) (hb : 0 ≤ s.2.2.2.2.2) : Holds O w A s X :=
  { H with
    budget := by
      show readBytes X.B 0 4 = encode 32 (BitVec.ofNat 32 s.2.2.2.2.2.toNat)
      rw [H.budget, ofInt_toNat hb] }

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

/-- `upd` and `set!` with the bytes replaced, for an object that `mm` has. -/
theorem set!_upd {mm : Mem} {b : Nat} {obj : Obj} (h : mm[b]? = some obj) (B : Array Byte) :
    mm.set! b { obj with bytes := B } = upd mm b B := set!_eq_upd h B

/-- An object the function does not write is as in the call's memory. -/
theorem mem_other (X : Bytes) (dead : Mem) {k : Nat} {o : Obj} (hk : m[k]? = some o)
    (h1 : A.pb ≠ k) (h2 : A.bb ≠ k) (h3 : A.fb ≠ k) (h4 : A.kb ≠ k) :
    (MM E m A X dead)[k]? = some o := by
  have hlt : k < m.size := lt_size_of_get? hk
  unfold MM
  rw [Array.getElem?_append_left (by rw [mem_size]; omega)]
  unfold mem
  simp only [upd_getElem?]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1,
    allocs_old E m hlt, hk]

/-- The words of `putWords`. -/
theorem words_putWords {B : Array Byte} {p : Array Nat} (h : 4 * p.size ≤ B.size) :
    Words 32 (putWords B 0 p) 0 p := by
  refine ⟨by rw [putWords_size]; omega, fun j hj => ?_⟩
  exact readBytes_putWords B 0 p (by omega) j hj

theorem outside_putWords {B B0 : Array Byte} {p : Array Nat} {hi : Nat}
    (h : Outside B B0 0 hi) (hp : 4 * p.size ≤ hi) : Outside (putWords B 0 p) B0 0 hi := by
  refine ⟨by rw [putWords_size]; exact h.1, fun k hk => ?_⟩
  rw [← h.2 k hk]
  by_cases hks : k < B.size
  · rw [putWords_get! _ _ _ _ hks, ite_eq_right (by omega)]
  · rw [getElem!_neg _ k (by rw [putWords_size]; exact hks), getElem!_neg _ k hks]

theorem dead_deadStack (E : Env) (mm : Mem) (S : Nat → Nat → Option (BitVec 32)) :
    DeadStack (mainQSort3.dead E mm S) := by
  intro o ho
  unfold mainQSort3.dead at ho
  obtain ⟨k, rfl⟩ := Array.mem_ofFn.mp ho
  exact ⟨rfl, rfl⟩

theorem DeadStack.append {d d' : Mem} (h : DeadStack d) (h' : DeadStack d') :
    DeadStack (d ++ d') := fun o ho =>
  (Array.mem_append.mp ho).elim (h o) (h' o)

/-- The memory `mainQSort3` leaves is `MM` again. -/
theorem after_MM (h : Hyps E m A O w wf) {X : Bytes} {dead : Mem} {op ob : Obj}
    (op1 : (MM E m A X dead)[A.pb]? = some op) (op4 : op.bytes = X.P)
    (ob1 : (MM E m A X dead)[A.kb]? = some ob) (ob4 : ob.bytes = X.B) (r : Array Nat × Int)
    (d : Mem) :
    mainSimpleSort.after (MM E m A X dead) A.pb 0 A.kb 0 op ob r ++ d =
      MM E m A { X with P := putWords X.P 0 r.1
                        B := writeBytes X.B 0 (encode 32 (BitVec.ofInt 32 r.2)) } (dead ++ d) := by
  unfold mainSimpleSort.after mainGtU.withBudget
  rw [set!_eq_upd op1, set!_eq_upd (by rw [upd_getElem?, ite_eq_right h.pb_ne_kb]; exact ob1),
    op4, ob4, MM_P h, MM_B h]
  unfold MM
  rw [Array.append_assoc]

/-- **The call of `mainQSort3`** on the places `lo .. hi` of a small bucket
(`blocksort.c:897-900`): it returns, and leaves what the Oracle's `quickSort` returns. -/
theorem sort_call (h : Hyps E m A O w wf) (hc : Callee E m A) {x : Option (Option (Array Nat))}
    {q p : Array Nat} {bd sd : Array Bool} {b : Int} {X : Bytes} {dead : Mem}
    (H : Holds O w A (x, q, p, bd, sd, b) X) (hd : DeadStack dead) (hq : QuadOk w q)
    (hql : QuadLt w q) (hp : KeySorted w p) (hb0 : 0 ≤ b) (hb : b < 2 ^ 31) {lo hi : Nat}
    (hlo : lo ≤ hi) (hhi : hi < w.size) (hag : Agree w p lo (hi + 1) 2)
    (hge : -2 ^ 31 ≤ (quickSort p (Model.extend w) q w.size lo hi 2 b).2) :
    ∃ X' dead', DeadStack dead' ∧
      (E.call "mainQSort3" [.ptr (.mem A.pb 0), .ptr (.mem A.bb 0), .ptr (.mem A.bb (A.qo : Int)),
        .int 32 (BitVec.ofNat 32 w.size), .int 32 (BitVec.ofNat 32 lo),
        .int 32 (BitVec.ofNat 32 hi), .int 32 (Bits.ofBitVec (2 : BitVec 32)),
        .ptr (.mem A.kb 0)]).run (MM E m A X dead) = .ok (.void, MM E m A X' dead') ∧
      Left O w A (x, q, (quickSort p (Model.extend w) q w.size lo hi 2 b).1, bd, sd,
        (quickSort p (Model.extend w) q w.size lo hi 2 b).2) X' := by
  have hn := h.n_ge
  have hn' := h.n_le
  have hqs := h.quad_size
  have hqa := h.quad_after
  obtain ⟨hP, hK, -, hB, -, -, -⟩ := hasMM h X dead
  obtain ⟨op, op1, op2, op3, op4⟩ := hP
  obtain ⟨ok, ok1, ok2, ok3, ok4⟩ := hK
  obtain ⟨ob, ob1, ob2, ob3, ob4⟩ := hB
  obtain ⟨kg, obg, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hc.incs
  have hext := Radix.ext_extend w (by omega)
  have hPs : X.P.size = O.ptr.bytes.size := H.p_outside.1
  have hKs : X.K.size = O.block.bytes.size := H.block_outside.1
  have hBs : X.B.size = O.budget.bytes.size := H.budget_outside.1
  have hpsz := h.ptr_size
  have hbsz := h.budget_size
  let L : Lay := { kp := A.pb, op := 0, kb := A.bb, ob := 0, kq := A.bb, oq := A.qo, kd := A.kb
                   od := 0, kg := kg, obp := op, obk := ok, obq := ok, obd := ob, obg := obg }
  have hH : mainQSort3.Hyps E.glob (MM E m A X dead) L p (Model.extend w) q w.size lo hi 2 b :=
    { ptr_obj := op1
      ptr_live := op2
      ptr_writable := op3
      ptr_align := rfl
      ptr_size := by show 0 + 4 * p.size ≤ op.bytes.size; rw [op4, hp.1]; omega
      ptr_words := by
        intro i hi'
        show readBytes op.bytes (0 + 4 * i) 4 = _
        rw [op4]
        exact H.p.2 i hi'
      blk_obj := ok1
      blk_live := ok2
      blk_size := by show 0 + (w.size + 34) ≤ ok.bytes.size; rw [ok4]; omega
      blk_bytes := by
        intro i hi'
        show ok.bytes[0 + i]! = _
        rw [ok4, hext.2 i hi']
        have hc8 : Cell 8 X.K 0 i (w.get! (i % w.size)).toNat := H.cellK hi'
        have hr := readBytes_getElem? X.K (0 + 8 / 8 * i) (8 / 8) 0
        unfold Cell at hc8
        rw [hc8] at hr
        have hr' : some (Byte.val (w.get! (i % w.size)).toBitVec) = X.K[0 + i]? := by
          simpa [encode] using hr
        rw [getElem!_def, ← hr']
      quad_obj := ok1
      quad_live := ok2
      quad_align := h.quad_align
      quad_size := by show A.qo + 2 * (w.size + 34) ≤ ok.bytes.size; rw [ok4]; omega
      quad_bytes := by
        intro i hi'
        show readBytes ok.bytes (A.qo + 2 * i) 2 = _
        rw [ok4]
        exact H.quad.2 i (by rw [hq.1]; exact hi')
      quad_lt := hql
      bud_obj := ob1
      bud_live := ob2
      bud_writable := ob3
      bud_align := rfl
      bud_size := by show 0 + 4 ≤ ob.bytes.size; rw [ob4]; omega
      bud_bytes := by
        show readBytes ob.bytes 0 4 = _
        rw [ob4, ofInt_toNat hb0]
        exact H.budget
      incs_glob := g1
      incs_obj := mem_other X dead g2 g6 g7 g8 g9
      incs_live := g3
      incs_size := g4
      incs_words := g5
      ptr_ne_blk := h.pb_ne_bb
      ptr_ne_quad := h.pb_ne_bb
      ptr_ne_bud := h.pb_ne_kb
      ptr_ne_incs := g6
      bud_ne_blk := h.bb_ne_kb.symm
      bud_ne_quad := h.bb_ne_kb.symm
      bud_ne_incs := g9
      n_ge := by omega
      n_lt := by omega
      lo_le := by omega
      hi_lt := by rw [hp.1]; exact hhi
      hi_lt30 := by omega
      size_le := by omega
      ptr_lt := fun i h1 h2 => hag.1 i h1 (by omega)
      d_le := by omega
      budget_lt := hb
      budget_ge := hge }
  have hroom : StackRoom E (MM E m A X dead) 1296 := by
    show Mem.stackUse (mem E m A X ++ dead) + 1296 ≤ E.stack
    rw [stackUse_mem h H hd, Nat.add_assoc]
    exact hc.room
  obtain ⟨r, m', hrun, hpost⟩ := hc.spec _ _ hroom ⟨L, p, _, q, _, lo, hi, 2, b, rfl, hH⟩
  obtain ⟨rfl, S, rfl⟩ := hpost L p _ q _ lo hi 2 b rfl hH
  have hqs := Quick.quickSort_spec w (Model.extend w) q p lo hi 2 b hn hext hq (by omega) hlo
    (by rw [hp.1]; exact hhi) (by rw [hp.1]; exact hn') hag
  generalize quickSort p (Model.extend w) q w.size lo hi 2 b = r at *
  have hr1 : r.1.size = w.size := hqs.1.trans hp.1
  refine ⟨{ X with P := putWords X.P 0 r.1
                   B := writeBytes X.B 0 (encode 32 (BitVec.ofInt 32 r.2)) },
    dead ++ mainQSort3.dead E (MM E m A X dead) S, hd.append (dead_deadStack _ _ _), ?_, ?_⟩
  · exact hrun.trans (congrArg (fun M => Except.ok (Val.void, M)) (after_MM h op1 op4 ob1 ob4 r _))
  · exact { H with
      p := words_putWords (by omega)
      p_outside := outside_putWords H.p_outside (by omega)
      budget := by
        have := readBytes_writeBytes_same X.B 0 (encode 32 (BitVec.ofInt 32 r.2))
          (by rw [encode_length]; omega)
        rwa [encode_length] at this
      budget_outside := by
        refine ⟨(writeBytes_size _ _ _).trans hBs, fun k hk => ?_⟩
        show (writeBytes X.B 0 _)[k]! = _
        rw [writeBytes_get!_outside _ _ _ _ (by rw [encode_length]; omega)]
        exact H.budget_outside.2 k hk }

end

end Bzip2.Bridge.Fn.mainSort

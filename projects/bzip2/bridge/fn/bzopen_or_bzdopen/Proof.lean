import fn.bzopen_or_bzdopen.Inner

/-!
# `bzopen_or_bzdopen` refines the Oracle's `openMode`

* `goes_inner`: from the test of `fp` to the inner open (`bzlib.c:1437-1448`), with the level
  brought into 1 to 9.
* `goes_failed`: after a null from the inner open the stream is closed, unless it is `stdin` or
  `stdout` (`bzlib.c:1449-1452`).
* `post_some`: what the return leaves, for the memory the calls left.
* `refines`: the theorem, from the clauses of the contract that the function uses.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape AgreeOn Dir)
open Bzip2.Oracle.Stdio (File Handle Host Mode Reply)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)

variable {E : Env} {L : Lib}

/-! ## The blocks -/

/-- `bzlib.c:1441-1442`, for a level from 0 to 9, all that the loop can give. -/
theorem clamp : ∀ k < 10,
    (if (9 : BitVec 32).slt (if (BitVec.ofNat 32 k).slt 1 then 1 else BitVec.ofNat 32 k) then
      (9 : BitVec 32) else if (BitVec.ofNat 32 k).slt 1 then 1 else BitVec.ofNat 32 k) =
      BitVec.ofNat 32 (min (max k 1) 9) := by
  decide

theorem goes_inner (a : Args) (hb : a.parsed.blockSize100k ≤ 9) {n : Nat} {f : Ptr} {m2 : Mem}
    (uf : Usable m2 f) (nf : f ≠ .null) (un : Local m2 (n + 1) 5000) {p : Ptr} {m3 : Mem}
    (run : (innerOpen E a n f).run m2 = .ok (.ptr p, m3)) :
    Goes E 3 (.bb75 f (.mem n 0) (.mem (n + 1) 0) (Bits.ofBitVec (flag a.parsed.writing))
        (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
        (Bits.ofBitVec (flag a.parsed.small))) m2 (.bb91 p f) m3 := by
  have g1 : Goes E 1 (.bb75 f (.mem n 0) (.mem (n + 1) 0) (Bits.ofBitVec (flag a.parsed.writing))
        (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
        (Bits.ofBitVec (flag a.parsed.small))) m2 (.bb78 (.mem n 0) (.mem (n + 1) 0)
          (Bits.ofBitVec (flag a.parsed.writing))
          (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
          (Bits.ofBitVec (flag a.parsed.small)) f) m2 := Goes.one (by
    simp only [step, bb75, run_bind, run_ptrEq uf (show Usable m2 .null from trivial),
      beq_eq_false_iff_ne.mpr nf, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure])
  unfold innerOpen at run
  cases w : a.parsed.writing with
  | true =>
    rw [w] at g1
    rw [w, ite_eq_left rfl] at run
    refine (g1.trans (n' := 1) (Goes.one (m' := m2) (l' := .bb80 (.mem n 0)
      (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k)) f) ?_)).trans (n' := 1)
      (Goes.one ?_)
    · simp only [step, bb78, run_bind, bits_simp, flag_ne, Bits.run_branch, ↓reduceIte, run_pure]
    · have c := clamp _ (Nat.lt_succ_of_le hb)
      have run : (E.call "BZ2_bzWriteOpen" [.ptr (.mem n 0), .ptr f,
          .int 32 (Bits.ofBitVec (BitVec.ofNat 32 (min (max a.parsed.blockSize100k 1) 9))),
          .int 32 (Bits.ofBitVec (0 : BitVec 32)),
          .int 32 (Bits.ofBitVec (30 : BitVec 32))]).run m2 = .ok (.ptr p, m3) := run
      simp only [step, bb80, run_bind, bits_simp, Bits.run_select, c, run, Val.run_asPtr, run_pure]
  | false =>
    rw [w] at g1
    rw [w, ite_eq_right Bool.false_ne_true] at run
    refine (g1.trans (n' := 1) (Goes.one (m' := m2) (l' := .bb88 (.mem n 0) (.mem (n + 1) 0)
      (Bits.ofBitVec (flag a.parsed.small)) f) ?_)).trans (n' := 1) (Goes.one ?_)
    · simp only [step, bb78, run_bind, bits_simp, flag_ne, Bits.run_branch, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · obtain ⟨x, hx, hl, -⟩ := un
      have run : (E.call "BZ2_bzReadOpen" [.ptr (.mem n 0), .ptr f,
          .int 32 (Bits.ofBitVec (0 : BitVec 32)), .int 32 (Bits.ofBitVec (flag a.parsed.small)),
          .ptr (.mem (n + 1) 0), .int 32 (Bits.ofBitVec (0 : BitVec 32))]).run m2 =
            .ok (.ptr p, m3) := run
      simp only [step, bb88, run_bind, gep_start hx hl, run, Val.run_asPtr, run_pure]

/-- The inner open returned a handle: so does the function. -/
theorem goes_handle {p f : Ptr} {m : Mem} (up : Usable m p) (np : p ≠ .null) :
    Goes E 1 (.bb91 p f) m (.bb103 p) m := Goes.one (by
  simp only [step, bb91, run_bind, run_ptrEq up (show Usable m .null from trivial),
    beq_eq_false_iff_ne.mpr np, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure])

/-- **`bzlib.c:1449-1452`**: the inner open returned null. The stream is closed exactly if it is
neither `stdin` nor `stdout`. -/
theorem goes_failed (hc : Callees E L) {d : Dir} {f : Ptr} {F : File} {m : Mem} {i o : Ptr}
    (hi : L.Std .read i m) (ho : L.Std .write o m) (hold : L.Holds d f F m)
    (open_ : F.closed = false) :
    ∃ m', Goes E 3 (.bb91 .null f) m (.bb103 .null) m' ∧ L.Step .none m m' ∧ L.Others f m m' ∧
      L.Holds d f (if F.std then F else F.fclose) m' := by
  have uf := (hc.holds_usable hold open_).1
  obtain ⟨li, ui⟩ := hc.std_load hi
  obtain ⟨lo, uo⟩ := hc.std_load ho
  simp only [Dir.stdName] at li lo
  have g1 : Goes E 1 (.bb91 .null f) m (.bb93 f) m := Goes.one (by
    simp only [step, bb91, run_bind,
      run_ptrEq (show Usable m .null from trivial) (show Usable m .null from trivial),
      beq_self_eq_true, Bits.run_branch, ↓reduceIte, run_pure])
  have test : (if (f != i) then (f != o) else false) = !F.std := by
    cases s : F.std with
    | true =>
      obtain ⟨e, he⟩ := (hc.std_iff hold open_).mp s
      have l := (hc.std_load he).1
      cases e with
      | read =>
        have : f = i := congrArg Prod.fst (Except.ok.inj (l.symm.trans li))
        simp [this]
      | write =>
        have : f = o := congrArg Prod.fst (Except.ok.inj (l.symm.trans lo))
        simp [this]
    | false =>
      have no : ∀ e g, L.Std e g m → f ≠ g := fun e g h c => by
        have := (hc.std_iff hold open_).mpr ⟨e, c ▸ h⟩
        rw [s] at this
        cases this
      simp [no _ _ hi, no _ _ ho]
  have block : (step E (.bb93 f)).run m =
      .ok (if (!F.std) then .jump (.bb99 f) else .jump (.bb103 .null), m) := by
    simp only [step, bb93, run_bind, li, lo, run_ptrNe uf ui, run_ptrNe uf uo,
      Bits.run_select_bits]
    rw [show (if (f != i) = true then Bits.ofBool (f != o) else Bits.ofBool false) =
      Bits.ofBool (!F.std) by rw [← test]; split <;> rfl]
    simp only [Bits.run_branch]
    split <;> simp only [run_pure]
  cases s : F.std with
  | true =>
    rw [s] at block
    exact ⟨m, (g1.trans (Goes.one block)).mono (by omega), step_refl (hc.holds_ready hold),
      fun _ _ _ _ h => h, hold⟩
  | false =>
    rw [s] at block
    obtain ⟨r, m', run, hold', st, oth⟩ := hc.fclose d f F m hold open_ s
    refine ⟨m', (g1.trans (n' := 1) (Goes.one block)).trans (n' := 1) (Goes.one ?_), st, oth,
      hold'⟩
    simp only [step, bb99, run_bind, run, Val.run_asInt, run_pure]

/-! ## After the return -/

/-- **What the return leaves**, when there was a stream to open. `m4` is the memory at the return:
the inner open's `m3`, or what `fclose` made of it. -/
theorem post_some {a : Args} {m m1 m2 m3 m4 m' : Mem} {F F' : File} {f p : Ptr} {own : List Nat}
    (run : (opening E a).run m = .ok (f, m2)) (ch : Chosen L a m m1 f m2) (hF : a.file = some F)
    (rd : Ready L m m2) (inn : Inner E L a m F f m2 p own m3) (T : L.Step .none m3 m4)
    (oth : L.Others f m3 m4) (hold : L.Holds a.dir f F' m4) (lf : Left L m m4 m')
    (hh : HandleAt E L f p own m' (inner a F).handle) (keep : ∀ b ∈ own, Alive m4 b) :
    Post E L m a { code := none, value := (), handle := (inner a F).handle, file := some F',
                   alloc := (inner a F).alloc } p m' := by
  obtain ⟨-, -, -, oth2, place⟩ := ch.some F hF
  have rsize := rd.size
  have s23 := inn.step.size_le
  refine ⟨⟨f, own, ⟨lf.holds _ _ _ hold, fun d g G ne h =>
      lf.holds _ _ _ (oth _ _ _ ne (inn.others _ _ _ ne (oth2 _ _ _ ne h))), place⟩, hh,
      inn.count, fun b hb => ?_, fun b hb al => ?_⟩, lf.step⟩
  · obtain ⟨le, -⟩ := inn.new b hb
    obtain ⟨x, hx, hl⟩ := keep b hb
    exact ⟨by omega, x, (lf.keeps (by omega)).trans hx, hl⟩
  · obtain ⟨-, x, hx, hl⟩ := lf.alive al
    by_cases c : b < m2.size
    · exact .inr ⟨f, m2, run, .inl c⟩
    by_cases c3 : m3.size ≤ b
    · exact .inr ⟨f, m2, run, .inr (.inr ⟨_, m3, inn.run, .inl c3⟩)⟩
    by_cases o : L.Own m3 b 0
    · exact .inr ⟨f, m2, run, .inr (.inr ⟨_, m3, inn.run, .inr ⟨0, o⟩⟩)⟩
    · have hy : m3[b]? = some m3[b] := Array.getElem?_eq_getElem (by omega)
      obtain ⟨x', hx', sh, -⟩ := T.keeps b 0 _ hy o
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact (inn.rest b (by omega) ⟨_, hy, sh.live.symm.trans hl⟩).imp id
        fun r => ⟨f, m2, run, .inr (.inl r)⟩

/-! ## The theorem -/

/-- Blocks enough for any call: five for each character of the mode string and 13 more. -/
def fuelBound (a : Args) : Nat := 5 * (a.mode.getD []).length + 13

/-- `*path`, `fd`, `*mode` and `open_mode`, as the lifted function takes them. -/
theorem refines (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n))
    (re : BZ2_bzReadOpen.Spec E (E.call "BZ2_bzReadOpen"))
    (wr : BZ2_bzWriteOpen.Spec E (E.call "BZ2_bzWriteOpen")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5040) (pre : Pre E L ok place m a) :
    ∃ p m', (∃ k ≤ fuelBound a, ∀ fuel, (lifted E (fuel + k) a.pathPtr (Bits.ofBitVec a.fd)
        a.modePtr (Bits.ofBitVec a.openMode)).run m = .ok (p, m')) ∧
      Post E L m a (answer a) p m' := by
  obtain ⟨m1, en, room1, entry⟩ := run_entry E m hs
  obtain ⟨ready1, own1, holds1, std1⟩ := hc.frame pre.ready (en.agree _)
  -- The end of a run is the end of the function.
  have finish {n : Nat} {p : Ptr} {m4 : Mem} (hn : n + 1 ≤ fuelBound a)
      (g : Goes E n (.bb a.pathPtr (Bits.ofBitVec a.fd) a.modePtr (Bits.ofBitVec a.openMode)) m
        (.bb103 p) m4) : ∃ k ≤ fuelBound a, ∀ fuel, (lifted E (fuel + k) a.pathPtr
          (Bits.ofBitVec a.fd) a.modePtr (Bits.ofBitVec a.openMode)).run m =
            .ok (p, killStack m.size m4) := by
    obtain ⟨k, hk, run⟩ := g.ret
    exact ⟨k, by omega, fun fuel => run_frame _ _ _ _ (run fuel)⟩
  cases hm : a.mode with
  | none =>
    have np : a.modePtr = .null := by
      have := pre.mode
      rw [hm] at this
      exact this
    have g : Goes E 1 (.bb a.pathPtr (Bits.ofBitVec a.fd) a.modePtr (Bits.ofBitVec a.openMode)) m
        (.bb103 .null) m1 := Goes.one ((entry _).trans (by
      simp only [run_bind, np,
        run_ptrEq (show Usable m1 .null from trivial) (show Usable m1 .null from trivial),
        beq_self_eq_true, Bits.run_branch, ↓reduceIte, run_pure]))
    have lf := left hc pre.ready en (W := .none) (fun _ _ c => c.elim) (step_refl ready1)
    refine ⟨_, _, finish (by unfold fuelBound; omega) g, ?_⟩
    rw [answer_null hm]
    refine ⟨⟨.null, [], fun d g G h => lf.holds _ _ _ (holds1 _ _ _ h), ⟨rfl, rfl⟩, rfl,
      fun b hb => absurd hb List.not_mem_nil, fun b hb al => ?_⟩, lf.step⟩
    obtain ⟨no, x, hx, -⟩ := lf.alive al
    have := Stdio.lt_size hx
    have := en.size
    unfold Ours at no
    omega
  | some s =>
    have mn : a.mode ≠ none := by rw [hm]; exact Option.some_ne_none _
    obtain ⟨b, o, x, hp, hx⟩ : ∃ (b o : Nat) (x : Obj), a.modePtr = .mem b (o : Int) ∧
        L.CStr m b o x s := by
      have := pre.mode
      rw [hm] at this
      exact this
    have g1 : Goes E 1 (.bb a.pathPtr (Bits.ofBitVec a.fd) a.modePtr (Bits.ofBitVec a.openMode)) m
        (head a m.size {} a.modePtr) m1 := Goes.one ((entry _).trans (by
      have u : Usable m1 (.mem b (o : Int)) :=
        ⟨x, (en.old b (Stdio.lt_size hx.buf.object_at)).trans hx.buf.object_at, hx.buf.live⟩
      have ne : ((Ptr.mem b (o : Int)) == .null) = false := by
        rw [beq_eq_false_iff_ne]; exact Ptr.noConfusion
      simp only [run_bind, hp, run_ptrEq u (show Usable m1 .null from trivial), ne,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, bits_simp]
      rfl))
    obtain ⟨f, m2, g2, run2, ch⟩ := goes_open hc hm pre en
    have run : (opening E a).run m = .ok (f, m2) := by
      have : opening E a = (do
          let i ← alloca E 4
          let i13 ← alloca E 5000
          let i14 ← alloca E 10
          let _ ← memset i14 (Bits.ofBitVec (0 : BitVec 8)) (Bits.ofBitVec (10 : BitVec 64))
          (fun _ _ mode2 => do
            scan E s
            let _ ← callExt E "strcat" [.ptr mode2, .ptr (letter E a.parsed.writing)]
            let _ ← callExt E "strcat" [.ptr mode2, .ptr (E.glob "bzlib.c:.str.8")]
            choosing E a mode2) i i13 i14) := by
        unfold opening building
        rw [hm]
        simp only [Option.getD_some, bind_assoc, pure_bind]
      rw [this, entry]
      exact run2
    have g := g1.trans g2
    have bound : fuelBound a = 5 * s.length + 13 := by unfold fuelBound; rw [hm]; rfl
    rw [answer_eq hm]
    cases hF : a.file with
    | none =>
      obtain ⟨rfl, holds⟩ := ch.none hF
      have lf := left hc pre.ready en (fun _ _ c => c) ch.step
      refine ⟨_, _, finish (by omega) (g.trans (n' := 1) (Goes.one (l' := .bb103 .null)
        (m' := m2) ?_)), ?_⟩
      · simp only [step, bb75, run_bind,
          run_ptrEq (show Usable m2 .null from trivial) (show Usable m2 .null from trivial),
          beq_self_eq_true, Bits.run_branch, ↓reduceIte, run_pure]
      · refine ⟨⟨.null, [], fun d g G h => lf.holds _ _ _ (holds _ _ _ h), ⟨rfl, rfl⟩, rfl,
          fun b hb => absurd hb List.not_mem_nil, fun b hb al => .inr ⟨.null, m2, run, .inl ?_⟩⟩,
          lf.step⟩
        obtain ⟨-, x, hx, -⟩ := lf.alive al
        exact Stdio.lt_size hx
    | some F =>
      obtain ⟨hold, open_, fstd, -⟩ := ch.some F hF
      obtain ⟨uf, nf⟩ := hc.holds_usable hold open_
      have rd := ready_of hc pre.ready en ch.step
      have own_new : ∀ b, m.size ≤ b → ∀ i, ¬ L.Own m1 b i := fun b hb i h => by
        rw [own1] at h
        have := hc.own_lt pre.ready h
        omega
      obtain ⟨p, own, m3, inn⟩ := inner_open hc heap re wr pre mn hF rd
        (room1.of_same ch.step.stack) hold open_ run fun b x hx ap =>
          ch.step.object ((en.old b (Stdio.lt_size hx)).trans hx) (by rw [own1]; exact ap)
            fun _ c => by have := Stdio.lt_size hx; omega
      have hb : a.parsed.blockSize100k ≤ 9 := by
        unfold Args.parsed
        rw [hm, Option.getD_some, parseMode_text hx.nonzero]
        exact foldl_digit s {} (by decide)
      have g3 := g.trans (goes_inner a hb uf nf rd.unused inn.run)
      have S3 := (ch.step.trans inn.step).mono (W' := fun b _ => m.size ≤ b)
        fun _ _ c => c.elim id id
      by_cases h : (inner a F).handle = none
      · obtain ⟨rfl, rfl⟩ := inn.null h
        obtain ⟨⟨i, hi⟩, w, hw⟩ := pre.std mn
        obtain ⟨m4, g4, T, oth, hold4⟩ := goes_failed hc (S3.std _ _ (std1 _ _ hi))
          (S3.std _ _ (std1 _ _ hw)) inn.file open_
        have lf := left hc pre.ready en (W := fun b _ => m.size ≤ b) (fun _ _ c => c)
          ((S3.trans T).mono fun _ _ c => c.elim id False.elim)
        have e : (if (inner a F).handle.isNone && !F.std then F.fclose else F) =
            if F.std then F else F.fclose := by
          rw [h]
          cases F.std <;> rfl
        refine ⟨_, _, finish (by omega) (g3.trans g4), ?_⟩
        dsimp only
        rw [e]
        exact post_some run ch hF rd inn T oth hold4 lf (by rw [h]; exact ⟨rfl, rfl⟩)
          fun b hb => absurd hb List.not_mem_nil
      · obtain ⟨up, np⟩ := inn.good h
        have lf := left hc pre.ready en (W := fun b _ => m.size ≤ b) (fun _ _ c => c) S3
        have e : (if (inner a F).handle.isNone && !F.std then F.fclose else F) = F := by
          cases c : (inner a F).handle with
          | none => exact absurd c h
          | some _ => rfl
        refine ⟨_, _, finish (by omega) (g3.trans (goes_handle up np)), ?_⟩
        dsimp only
        rw [e]
        exact post_some run ch hF rd inn (step_refl inn.step.ready) (fun _ _ _ _ h => h) inn.file
          lf (inn.handle _ lf) fun b hb => (inn.new b hb).2

end Bzip2.Bridge.Fn.bzopen_or_bzdopen

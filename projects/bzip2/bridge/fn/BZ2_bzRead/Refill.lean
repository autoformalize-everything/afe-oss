import fn.BZ2_bzRead.State

/-!
# `BZ2_bzRead`: the first half of a pass (`bzlib.c:1189-1200`)

`refill_run`: `ferror`; and when no input is left and `myfeof` says that there is more, `fread` and
`ferror` again. It is `refill` of the Oracle: either the call ends with `BZ_IO_ERROR`, or the
invariant holds with the input for the decompressor.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract BytesAt)
open Bzip2.Oracle.Stdio (File Code Handle ReadState maxUnused refill readLoop)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame GrowingFrame frame_put at_put enc32_length
  encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState at_enc32_inj')
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes setErr Unread)

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState}
  {σ : ReadState} {m m' : Mem}

theorem isEmpty_iff (u : ByteArray) : u.isEmpty = true ↔ u.size = 0 := by
  simp [ByteArray.isEmpty]

/-- No input is left: `fread` may write into `buf`. -/
theorem unread_none {hb : Nat} {u : ByteArray} (h : Unread hb u m) {W : Region}
    (S : L.Step W m m') (own : ∀ k, ¬ L.Own m hb k) (free : ∀ k, 5008 ≤ k → k < 5028 → ¬ W hb k)
    (e : u.size = 0) : Unread hb u m' := by
  obtain ⟨off, n, h1, h2, h3, h4, h5, -⟩ := h
  have keep : ∀ {o : Nat} {bs : List Byte}, At m hb o bs → 0 < bs.length → 5008 ≤ o →
      o + bs.length ≤ 5028 → At m' hb o bs := fun ha hne h0 h1 =>
    step_at' S ha hne (fun k _ _ => own k) fun k k1 k2 => free k (by omega) (by omega)
  exact ⟨off, n, h1, h2,
    keep h3 (by rw [enc32_length]; omega) (by omega) (by rw [enc32_length]; omega),
    keep h4 (by rw [encodePtr_length]; omega) (by omega) (by rw [encodePtr_length]; omega),
    keep h5 (by rw [enc32_length]; omega) (by omega) (by rw [enc32_length]),
    fun k hk => by omega⟩

/-- The stores of `bzlib.c:1197-1199`, as a frame, with what they leave. -/
theorem refilled_frame {hb : Nat} (r : Reg m hb 0 5104) (v : BitVec 32) :
    Frame (fun b k => b = hb ∧ 5008 ≤ k ∧ k < 5028 ∧ ¬ (5012 ≤ k ∧ k < 5016)) m
      (refilled hb m v) ∧
    At (refilled hb m v) hb 5008 (encode 32 v) ∧ At (refilled hb m v) hb 5024 (encode 32 v) ∧
    At (refilled hb m v) hb 5016 (encodePtr (.mem hb ((8 : Nat) : Int))) := by
  have r1 : Reg (putBytes m hb 5008 (encode 32 v)) hb 0 5104 := r.put
  have r2 : Reg (putBytes (putBytes m hb 5008 (encode 32 v)) hb 5024 (encode 32 v)) hb 0 5104 :=
    r1.put
  have w1 : At (putBytes m hb 5008 (encode 32 v)) hb 5008 (encode 32 v) :=
    at_put (r.sub (o' := 5008) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have w2 : At (putBytes (putBytes m hb 5008 (encode 32 v)) hb 5024 (encode 32 v)) hb 5024
      (encode 32 v) :=
    at_put (r1.sub (o' := 5024) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Frame.trans (Frame.trans ((frame_put ..).mono ?_) ((frame_put ..).mono ?_))
      ((frame_put ..).mono ?_)
    all_goals
      rintro b k ⟨rfl, h1, h2⟩
      first | rw [enc32_length] at h2 | rw [encodePtr_length] at h2
      exact ⟨rfl, by omega, by omega, by omega⟩
  · refine (w1.put ?_).put ?_
    · exact Or.inr (Or.inl (by rw [enc32_length]; omega))
    · exact Or.inr (Or.inl (by rw [enc32_length]; omega))
  · exact w2.put (Or.inr (Or.inr (by rw [encodePtr_length])))
  · exact at_put (r2.sub (o' := 5016) (n' := 8) (by omega) (by omega)) (by rw [encodePtr_length])

/-! ## `Refill` is one run -/

theorem int_inj {n : Nat} {u v : BitVec n} {m1 m2 : Mem}
    (h : (Except.ok (Val.int n (Bits.ofBitVec u), m1) : Except Stop (Val × Mem)) =
      .ok (.int n (Bits.ofBitVec v), m2)) : u = v ∧ m1 = m2 := by
  simp only [Except.ok.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and] at h
  exact ⟨Bits.ofBitVec_inj.mp h.1, h.2⟩

/-- The way to the next call of `BZ2_bzDecompress` leaves one memory. -/
theorem Refill.unique {f : Ptr} {hb : Nat} {m1 m2 : Mem} (h : Refill E f hb m m1)
    (k : Refill E f hb m m2) : m1 = m2 := by
  cases h with
  | input a b c =>
    cases k with
    | input a' b' c' => exact (int_inj (a.symm.trans a')).2
    | atEnd a' b' _ _ =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact absurd (at_enc32_inj' b b') c
    | read a' b' _ _ _ _ =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact absurd (at_enc32_inj' b b') c
  | atEnd a b c d =>
    cases k with
    | input a' b' c' =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact absurd (at_enc32_inj' b' b) c'
    | atEnd a' b' c' d' =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact (int_inj (c.symm.trans c')).2
    | read a' b' c' _ _ _ =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact absurd (int_inj (c.symm.trans c')).1 d
  | read a b c d e g =>
    cases k with
    | input a' b' c' =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact absurd (at_enc32_inj' b' b) c'
    | atEnd a' b' c' d' =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      exact absurd (int_inj (c'.symm.trans c)).1 d'
    | read a' b' c' d' e' g' =>
      obtain rfl := (int_inj (a.symm.trans a')).2
      obtain rfl := (int_inj (c.symm.trans c')).2
      obtain ⟨n, rfl⟩ := int_inj (d.symm.trans d')
      obtain rfl := (int_inj (g.symm.trans g')).2
      have n' := congrArg BitVec.toNat n
      have m5 : maxUnused = 5000 := rfl
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at n'
      rw [n']

/-- `BZ_SETERR(BZ_IO_ERROR); return 0`. -/
abbrev ioBits : BitVec 32 := BitVec.ofInt 32 (-6)

/-- **The first half of a pass.** -/
theorem refill_run (F : Fixed E L m0 a h0 s0) (I : Inv L m0 a h0 s0 σ m)
    (len : Bits 32) :
    (∃ σ' m', (∀ m2, ¬ Refill E a.f a.hb m m2) ∧ Inv L m0 a h0 s0 σ' m' ∧
      (∀ n fuel, readLoop n (fuel + 1) σ = { σ' with code := .ioError }) ∧
      Goes E 9 (.bb51 (errPtr a.err) len (.mem a.hb 0)) m (.bb171 (Bits.ofBitVec (0 : BitVec 32)))
        (setBoth m' a.err a.hb ioBits)) ∨
    ∃ u F' m', σ.file.ferror = false ∧ refill σ.unused σ.file = (some u, F') ∧
      Inv L m0 a h0 s0 { σ with file := F', unused := u } m' ∧ Refill E a.f a.hb m m' ∧
      Goes E 5 (.bb51 (errPtr a.err) len (.mem a.hb 0)) m
        (.bb103 (errPtr a.err) len (.mem a.hb 0)) m' := by
  obtain ⟨r0, hf0, own0⟩ := I.reg
  obtain ⟨file0, open0⟩ := I.file
  -- `ferror`
  obtain ⟨v1, m1, c1, iff1, file1, S1, O1⟩ := F.hc.ferror .read a.f σ.file m file0 open0
  have I1 : Inv L m0 a h0 s0 σ m1 := I.quiet F S1 O1 file1 ⟨rfl, rfl, rfl⟩
  obtain ⟨r1, hf1, own1⟩ := I1.reg
  have g1 := goes_ferror r0 hf0 (errPtr a.err) len c1
  by_cases err : σ.file.ferror = true
  · refine Or.inl ⟨σ, m1, fun m2 R => ?_, I1, fun n fuel => readLoop_error err, ?_⟩
    · have no : ∀ {m3}, (callExt E "ferror" [.ptr a.f]).run m =
          .ok (.int 32 (Bits.ofBitVec 0), m3) → False := fun c =>
        iff1.mpr err (int_inj (c1.symm.trans c)).1
      cases R with
      | input c | atEnd c | read c => exact no c
    rw [ite_eq_left (by simpa using iff1.mpr err)] at g1
    exact (g1.trans (goes_exit (err_step F.pre I1.step) r1 ioBits
      (t := .bb58 (errPtr a.err) (.mem a.hb 0)) (l1 := .bb59 (.mem a.hb 0))
      (t1 := .bb61 (.mem a.hb 0)) rfl rfl rfl rfl)).mono (by omega)
  have err' : σ.file.ferror = false := by simpa using err
  have v10 : v1 = 0 := by
    by_contra c
    exact err (iff1.mp c)
  rw [ite_eq_right (by simp [v10])] at g1
  subst v10
  -- `avail_in`
  obtain ⟨off, n, u1, u2, -, -, hav, -⟩ := I1.unread
  have m5 : maxUnused = 5000 := rfl
  have g2 := goes_avail (E := E) r1 _ hav (errPtr a.err) len
  by_cases em : σ.unused.isEmpty = true
  swap
  · refine Or.inr ⟨σ.unused, σ.file, m1, err', ?_, I1, .input c1 hav fun z => ?_, ?_⟩
    · unfold refill
      rw [ite_eq_left (by simp [em])]
    · rw [isEmpty_iff] at em
      have := congrArg BitVec.toNat z
      simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.zero_mod] at this
      omega
    · rw [ite_eq_right] at g2
      · exact (g1.trans g2).mono (by omega)
      · rw [isEmpty_iff] at em
        rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
        simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
        omega
  have e0 : σ.unused.size = 0 := (isEmpty_iff _).mp em
  rw [e0, ite_eq_left (by decide)] at g2
  rw [e0] at hav
  -- `myfeof`
  obtain ⟨v2, m2, c2, e2, file2, S2, O2⟩ := F.feof L F.hc.feof a.f σ.file
    m1 (StackRoom.of_same (by have := F.room; unfold StackRoom at this ⊢; omega) I1.step.stack)
    file1 open0
  have I2 : Inv L m0 a h0 s0 { σ with file := σ.file.atEof.2 } m2 :=
    I1.quiet F S2 O2 file2 (atEof_same _)
  have g3 := goes_feof r1 hf1 (errPtr a.err) len c2
  by_cases more : σ.file.pos < σ.file.readLimit
  swap
  · refine Or.inr ⟨σ.unused, σ.file.atEof.2, m2, err', ?_, I2, .atEnd c1 hav c2 ?_, ?_⟩
    · unfold refill
      rw [ite_eq_right (by simp [em]), atEof_end more]
      rfl
    · rw [e2, atEof_end more, ite_eq_left rfl]
      decide
    · rw [e2, atEof_end more, ite_eq_left rfl, ite_eq_left (by decide)] at g3
      exact ((g1.trans g2).trans g3).mono (by omega)
  rw [atEof_more more] at e2 file2 I2
  replace e2 : v2 = 0 := e2
  rw [e2, ite_eq_right (by decide)] at g3
  rw [e2] at c2
  replace I2 : Inv L m0 a h0 s0 σ m2 := I2
  obtain ⟨r2, hf2, own2⟩ := I2.reg
  -- `fread`
  obtain ⟨x, hx, xl, xw, xs⟩ := id r2
  obtain ⟨m3, x', c3, hx', by3, file3, S3, O3⟩ := F.hc.fread a.f σ.file a.hb 8 x
    (5000 : BitVec 64) m2 file2 open0
    ⟨hx, xl, by show 8 + 5000 ≤ _; omega, fun k _ _ => own2 k⟩ xw
  have n5 : (5000 : BitVec 64).toNat = maxUnused := rfl
  rw [n5] at c3 by3 file3 S3
  have sz := fread_size σ.file maxUnused
  have szle : (σ.file.fread maxUnused).1.size ≤ 5000 := by omega
  obtain ⟨fd, fc, fp⟩ := fread_same σ.file maxUnused
  have rl := readLimit_le σ.file
  have hdata := I.data
  have fpos : (σ.file.fread maxUnused).2.pos ≤ max h0.file.pos h0.file.data.size := by
    rw [fp, ← hdata]
    omega
  generalize eq : σ.file.fread maxUnused = q at *
  obtain ⟨got, F3⟩ := q
  dsimp only at *
  have in3 : ∀ b k, Region.range a.hb 8 got.size b k → InFields a.hb b k := by
    rintro b k ⟨rfl, h1, h2⟩
    exact ⟨rfl, by omega⟩
  have I3 : Inv L m0 a h0 s0 { σ with file := F3 } m3 :=
    I2.lib F S3 in3 O3 file3 (fc.trans open0) fd fpos
      (unread_none I2.unread S3 own2 (fun k k1 _ w => by have := w.2.2; omega) e0) (by omega)
  obtain ⟨r3, hf3, own3⟩ := I3.reg
  -- `ferror` again
  obtain ⟨v4, m4, c4, iff4, file4, S4, O4⟩ := F.hc.ferror .read a.f F3 m3 file3 (fc.trans open0)
  have I4 : Inv L m0 a h0 s0 { σ with file := F3 } m4 := I3.quiet F S4 O4 file4 ⟨rfl, rfl, rfl⟩
  obtain ⟨r4, hf4, own4⟩ := I4.reg
  have g4 := goes_fread r2 hf2 r3 hf3 (errPtr a.err) len c3 c4
  have rf : refill σ.unused σ.file = (if F3.ferror then none else some got, F3) := by
    unfold refill
    rw [ite_eq_right (by simp [em]), atEof_more more]
    dsimp only
    rw [ite_eq_right Bool.false_ne_true, eq]
  by_cases err4 : F3.ferror = true
  · refine Or.inl ⟨{ σ with file := F3 }, m4, fun m5 R => ?_, I4, fun n fuel => ?_, ?_⟩
    · cases R with
      | input a' b' c' =>
        obtain rfl := (int_inj (c1.symm.trans a')).2
        exact c' (at_enc32_inj' b' hav)
      | atEnd a' b' c' d' =>
        obtain rfl := (int_inj (c1.symm.trans a')).2
        exact d' (int_inj (c'.symm.trans c2)).1
      | read a' b' c' d' e' g' =>
        obtain rfl := (int_inj (c1.symm.trans a')).2
        obtain rfl := (int_inj (c2.symm.trans c')).2
        obtain rfl := (int_inj (c3.symm.trans d')).2
        exact iff4.mpr err4 (int_inj (c4.symm.trans g')).1
    · rw [err4, ite_eq_left rfl] at rf
      exact readLoop_unread err' rf
    · rw [ite_eq_left (by simpa using iff4.mpr err4)] at g4
      exact (((g1.trans g2).trans g3).trans (g4.trans (goes_exit (err_step F.pre I4.step) r4 ioBits
        (t := .bb87 (errPtr a.err) (.mem a.hb 0)) (l1 := .bb88 (.mem a.hb 0))
        (t1 := .bb90 (.mem a.hb 0)) rfl rfl rfl rfl))).mono (by omega)
  have err4' : F3.ferror = false := by simpa using err4
  have v40 : v4 = 0 := by
    by_contra c
    exact err4 (iff4.mp c)
  rw [ite_eq_right (by simp [v40])] at g4
  subst v40
  rw [err4', ite_eq_right Bool.false_ne_true] at rf
  -- the stores
  obtain ⟨Fr, w1, w2, w3⟩ := refilled_frame r4 (BitVec.ofNat 32 got.size)
  obtain ⟨S5, -, holds5⟩ := step_of_growing F.hc (F.hc.holds_ready file4)
    (by rintro b k - ⟨rfl, -⟩; exact own4 k) Fr.growing
  have g5 := goes_refilled (E := E) r4 (errPtr a.err) len (BitVec.ofNat 32 got.size)
  refine Or.inr ⟨got, F3, refilled a.hb m4 (BitVec.ofNat 32 got.size), err', rf, ?_,
    .read c1 hav c2 c3 szle c4, (((g1.trans g2).trans g3).trans (g4.trans g5)).mono (by omega)⟩
  refine I2.lib F ((S3.trans S4).trans S5) ?_ ((O3.trans O4).trans fun d g G _ h =>
    holds5 d g G h) (holds5 _ _ _ file4) (fc.trans open0) fd fpos ?_ (by omega)
  · rintro b k ((w | w) | ⟨rfl, w⟩)
    · exact in3 b k w
    · exact w.elim
    · exact ⟨rfl, by omega⟩
  · refine ⟨0, got.size, by omega, by omega, w1, w3, w2, fun k hk => ?_⟩
    have a3 : At m3 a.hb (8 + 0 + k) [.val (got.get! k).toBitVec] := by
      have hk' : k < (Stdio.bytesOf got).length := by rw [Stdio.length_bytesOf]; exact hk
      have b3 := by3 k hk'
      have val : (Stdio.bytesOf got)[k] = (got.get! k).toBitVec := by
        simp only [Stdio.bytesOf, List.getElem_map, Array.getElem_toList]
        congr 1
        exact (getElem!_pos got.data k hk).symm
      rw [val] at b3
      have lt := (Array.getElem?_eq_some_iff.mp b3).1
      refine ⟨x', hx', by simp only [List.length_singleton]; omega, fun j hj => ?_⟩
      have : j = 0 := by simp only [List.length_singleton] at hj; omega
      subst j
      simpa using b3
    have a4 := step_at' S4 a3 (by simp) (fun k _ _ => own3 k) fun _ _ _ w => w
    refine Fr.at_ a4 fun j j1 j2 w => ?_
    simp only [List.length_singleton] at j2
    have := w.2
    omega

end

end Bzip2.Bridge.Fn.BZ2_bzRead

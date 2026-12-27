import fn.BZ2_decompress.HeaderInputs

/-!
# The common shape of the header arms after their input loop

An arm of the header reads its bits (`label_bits`, the `_bits` lemmas), returns for more input,
or runs the byte-taking block and what follows it. `arm_take` joins the two ends.
`Core.frame_field` and `Reader.frame_field` say what a write of a header field of the `DState`
keeps: `blockRandomised`, `origPtr` and the two stored CRCs (`decompress.c:238-261`,
`decompress.c:601-609`). `shiftStore_run` is the statement that shifts a byte into such a field.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- Join the input loop of a label to what runs once the bits are there. -/
theorem arm_take {E : Env} {pc : Pc} {L : Layout} {g : Ghost} {x : Locals} {s : PState}
    {m : Mem} {nn K N : Nat} {take : Label} {R : Except Ret Next × PState}
    (hpc : pc ≠ .magic4)
    (bits : ∃ k, k ≤ K ∧ ∃ m',
      Filled L g pc x s (fill { s with pc := pc } nn) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel
          (if nn ≤ (fill { s with pc := pc } nn).bsLive then take else exitBlock L x 0)).run m')
    (harm : (armF pc).run.run s =
      if nn ≤ (fill { s with pc := pc } nn).bsLive then R
      else (.error .needInput, fill { s with pc := pc } nn))
    (htake : nn ≤ (fill { s with pc := pc } nn).bsLive → ∀ m',
      Filled L g pc x s (fill { s with pc := pc } nn) m m' →
      ∃ n, n ≤ N ∧ ∃ l m'',
        (∀ fuel, (Step.run (step E) (fuel + n) take).run m' =
          (Step.run (step E) fuel l).run m'') ∧
        Frame (Own L s) m' m'' ∧ Post pc L g R.1 R.2 l m'') :
    ∃ k ≤ K + N, ∃ l m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel l).run m') ∧
      ArmPost E pc L g s m ((armF pc).run.run s).1 ((armF pc).run.run s).2 l m' := by
  have post : ∀ (r : Except Ret Next) (s' : PState) (l : Label) (m' : Mem),
      Frame (Own L s) m m' → Post pc L g r s' l m' → ArmPost E pc L g s m r s' l m' := by
    intro r s' l m' F P
    unfold ArmPost
    split
    · exact absurd rfl hpc
    · exact ⟨F, P⟩
  obtain ⟨k, hk, m', hf, run⟩ := bits
  by_cases h : nn ≤ (fill { s with pc := pc } nn).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, post _ _ _ _ ?_ ?_⟩
    · rw [run, ite_eq_right h]
    · exact hf.frame.mono (scratch_own L s)
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  obtain ⟨n, hn, l, m'', go, F, P⟩ := htake h m' hf
  refine ⟨k + n, by omega, l, m'', fun fuel => ?_,
    post _ _ _ _ ((hf.frame.mono (scratch_own L s)).trans F) ?_⟩
  · rw [show fuel + (k + n) = fuel + n + k by omega, run, ite_eq_left h, go]
  · rw [harm, ite_eq_left h]
    exact P

/-! ## Writes of the header fields -/

/-- `blockRandomised`, `origPtr`, `storedBlockCRC` and `storedCombinedCRC`. -/
def HdrFieldW (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 20) 1 b k ∨ Bytes L.db (L.d + 56) 4 b k ∨ Bytes L.db (L.d + 3176) 8 b k

theorem HdrFieldW_own (L : Layout) (s : PState) : ∀ b k, HdrFieldW L b k → Own L s b k := by
  intro b k h
  refine Or.inl ?_
  unfold HdrFieldW Bytes at h
  unfold Bytes
  omega

theorem Core.frame_field {L g s m m'} (h : Core L g s m) (F : Frame (HdrFieldW L) m m') :
    Core L g s m' := by
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o →
      (o + bs.length ≤ L.d + 20 ∨ (L.d + 21 ≤ o ∧ o + bs.length ≤ L.d + 56) ∨
        (L.d + 60 ≤ o ∧ o + bs.length ≤ L.d + 3176) ∨ L.d + 3184 ≤ o) →
      At m' L.db o bs := by
    intro o bs ha h0 h1
    refine F.at_ ha fun k k1 k2 c => ?_
    unfold HdrFieldW Bytes at c
    omega
  have keep4 : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) → L.d ≤ o →
      (o + 4 ≤ L.d + 20 ∨ (L.d + 21 ≤ o ∧ o + 4 ≤ L.d + 56) ∨
        (L.d + 60 ≤ o ∧ o + 4 ≤ L.d + 3176) ∨ L.d + 3184 ≤ o) →
      At m' L.db o (encode 32 v) := fun o v ha h0 h1 =>
    keep o _ ha h0 (by rw [enc32_length]; exact h1)
  have keepP : ∀ o (p : Ptr), At m L.db o (encodePtr p) → L.d ≤ o →
      (o + 8 ≤ L.d + 20 ∨ (L.d + 21 ≤ o ∧ o + 8 ≤ L.d + 56) ∨
        (L.d + 60 ≤ o ∧ o + 8 ≤ L.d + 3176) ∨ L.d + 3184 ≤ o) →
      At m' L.db o (encodePtr p) := fun o p ha h0 h1 =>
    keep o _ ha h0 (by rw [encodePtr_length]; exact h1)
  refine
    { dreg := F.reg h.dreg, sreg := F.reg h.sreg, preg := F.reg h.preg, dalign := h.dalign,
      salign := h.salign, talign := h.talign, ds := h.ds, pd := h.pd, ps := h.ps,
      ttReg := fun a => ⟨F.reg (h.ttReg a).1, (h.ttReg a).2⟩,
      llReg := fun a => ⟨F.reg (h.llReg a).1, (h.llReg a).2⟩,
      ll4Reg := fun a => ⟨F.reg (h.ll4Reg a).1, (h.ll4Reg a).2⟩,
      ll4Bits := fun a => ?_,
      strm := keepP _ _ h.strm (by omega) (by omega),
      currBlockNo := keep4 _ _ h.currBlockNo (by omega) (by omega),
      verbosity := keep4 _ _ h.verbosity (by omega) (by omega),
      combinedCRC := keep4 _ _ h.combinedCRC (by omega) (by omega),
      small := keep _ _ h.small (by omega) (by simp only [List.length_singleton]; omega),
      tt := keepP _ _ h.tt (by omega) (by omega),
      ll16 := keepP _ _ h.ll16 (by omega) (by omega),
      ll4 := keepP _ _ h.ll4 (by omega) (by omega) }
  refine h.frame_ll4 F (fun b k c => Or.inl ?_) a
  unfold HdrFieldW Bytes at c
  unfold Bytes
  omega

theorem Reader.frame_field {L g s m m'} (h : Reader L g s m) (hc : Core L g s m)
    (F : Frame (HdrFieldW L) m m') : Reader L g s m' := by
  have hds := hc.ds
  unfold Disj at hds
  have keepD : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) → L.d + 32 ≤ o → o + 4 ≤ L.d + 40 →
      At m' L.db o (encode 32 v) := by
    intro o v ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    rw [enc32_length] at k2
    unfold HdrFieldW Bytes at c
    omega
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 →
      At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    unfold HdrFieldW Bytes at c
    omega
  refine
    { buff := keepD _ _ h.buff (by omega) (by omega),
      live := keepD _ _ h.live (by omega) (by omega),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  have := hi.d
  simp only [Disj, List.length_singleton] at this j2
  unfold HdrFieldW Bytes at c
  omega

/-- A write of header fields keeps `s->state`. -/
theorem state_field {L m m' v} (h : At m L.db (L.d + 8) (encode 32 v))
    (F : Frame (HdrFieldW L) m m') : At m' L.db (L.d + 8) (encode 32 v) := by
  refine F.at_ h fun k k1 k2 c => ?_
  rw [enc32_length] at k2
  unfold HdrFieldW Bytes at c
  omega

/-- `field = (field << 8) | uc` for a 32-bit field of the `DState` (`decompress.c:244-249`,
`decompress.c:256-260`, `decompress.c:604-610`). -/
theorem shiftStore_run {L : Layout} {m : Mem} (hd : Reg m L.db L.d 64144) (ha : L.d % 8 = 0)
    (off al : Nat) (w c : BitVec 32) (ho : off + 4 ≤ 64144) (h4 : off % 4 = 0)
    (hal : al = 4 ∨ al = 8 ∧ off % 8 = 0)
    (hv : At m L.db (L.d + off) (encode 32 w)) (nxt : Label) :
    (do
      let a ← gep L.dp [(off : Int)]
      let v ← load 32 a al
      let sh ← shl false false v (Bits.ofBitVec (8 : BitVec 32))
      let b ← gep L.dp [(off : Int)]
      store (sh ||| Bits.ofBitVec c) b al
      pure (.jump nxt) : M (Step Label (Bits 32))).run m =
      .ok (.jump nxt, putBytes m L.db (L.d + off) (encode 32 ((w <<< 8) ||| c))) := by
  have hg : (gep L.dp [(off : Int)]).run m = .ok (.mem L.db ((L.d : Int) + off), m) :=
    run_gep1 hd off (by omega) (by omega) (by omega) (by omega)
  have halpos : 0 < al := by omega
  have hdiv : (L.d + off) % al = 0 := by
    rcases hal with rfl | ⟨rfl, h8⟩ <;> omega
  have hl : (load 32 (.mem L.db ((L.d : Int) + off)) al).run m = .ok (Bits.ofBitVec w, m) :=
    run_load32 (z := (L.d : Int) + off) (k := L.d + off) (a := al) hd (by omega) hv (by omega)
  have hsh : (shl false false (Bits.ofBitVec w) (Bits.ofBitVec (8 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (w <<< 8), m) := by
    rw [run_shl (by decide)]
    rfl
  have hst : (store (Bits.ofBitVec ((w <<< 8) ||| c)) (.mem L.db ((L.d : Int) + off)) al).run m =
      .ok ((), putBytes m L.db (L.d + off) (encode 32 ((w <<< 8) ||| c))) :=
    run_store32 (z := (L.d : Int) + off) (k := L.d + off) (a := al) hd (by omega) (by omega)
      (by omega) (by omega)
  simp only [run_bind, hg, hl, hsh, hst, ok_bind, Bits.or_ofBitVec, run_pure]

/-- The frame of such a write. -/
theorem field_put {L : Layout} {m : Mem} (off : Nat) (bs : List Byte)
    (h : off = 20 ∧ bs.length ≤ 1 ∨ off = 56 ∧ bs.length ≤ 4 ∨
      3176 ≤ off ∧ off + bs.length ≤ 3184) :
    Frame (HdrFieldW L) m (putBytes m L.db (L.d + off) bs) := by
  refine (frame_put m L.db (L.d + off) bs).mono fun b k ⟨h1, h2, h3⟩ => ?_
  unfold HdrFieldW Bytes
  omega

end Bzip2.Bridge.Fn.BZ2_decompress

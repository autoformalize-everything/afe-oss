import fn.BZ2_bzclose.Spec
import fn.BZ2_bzReadClose.After
import fn.BZ2_bzWrite.Spec
import fn.BZ2_bzWrite.Open
import fn.BZ2_bzWriteOpen.Spec

/-!
# `BZ2_bzclose`: the other functions leave what it takes

**A handle opened for reading.** `reading_of_close` gives `Reading` from the precondition of
`BZ2_bzReadClose`, which holds after `BZ2_bzReadOpen` and after any call of `BZ2_bzRead`, a decoding
error included (`fn/BZ2_bzReadClose/After.lean`).

**A handle opened for writing.** `WriteRep` and `Able` are what `BZ2_bzWriteOpen` and `BZ2_bzWrite`
leave. `Finish.empty` is about the history: `Tidy` says that unless the file is in error, no
input is left over and the compressor is running. `tidy_open` and `tidy_write` prove that every
open makes it so and every write keeps it, whatever the write answers.

* `pre_after_read`, `pre_after_write`: `Pre` after any call of `BZ2_bzRead` or `BZ2_bzWrite`.
  After a write that fails nothing is asked of the placement or of the block number.
* `pre_after_read_open`, `pre_after_write_open`: `Pre` for a handle just opened.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Handle Writer Code Reply maxUnused outputFuel writeLoop writeOpen
  write)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Proofs.Stdio.Potential (potRun)
open BZ2_bzWriteOpen (WriteRep)
open private gaps from Bzip2.Oracle.Compress.MainSort
open BZ2_bzWrite (Able Runs pass next left writeLoop_status writeLoop_error writeLoop_written
  left_size)

variable {E : Env} {Lb : Lib} {m m' : Mem}

/-! ## Reading -/

/-- What `BZ2_bzReadClose` takes, `BZ2_bzclose` takes. -/
theorem reading_of_close {b : BZ2_bzReadClose.Args} (p : BZ2_bzReadClose.Pre Lb m b) {h : Handle}
    {s : BZ2_bzDecompress.OState} (e : b.handle = some h) (hs : h.strm = .decompress s) :
    Reading Lb b.hb b.f h s m := by
  obtain ⟨Y, s', hs', c, -⟩ := p.read h s e hs
  rw [hs] at hs'
  obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs'
  exact ⟨p.placed (by rw [e]; nofun), Y, c, p.apart h s Y e hs c⟩

/-- **After any call of `BZ2_bzRead` on a handle opened for reading, a failed one included, the
handle can be closed.** The two postconditions are those of its `Spec` for `whole Lb`
(`fn/BZ2_bzReadClose/Whole.lean`). `L` is any layout with the handle's object. -/
theorem pre_after_read {b : BZ2_bzRead.Args} {r : Bits 32}
    (pre : BZ2_bzRead.Pre E (BZ2_bzReadClose.whole Lb) m b)
    (post : BZ2_bzRead.Post (BZ2_bzReadClose.whole Lb) m b
      (Bzip2.Oracle.Stdio.read b.handle (b.buf != .null) b.len.toInt b.alloc) r m')
    (std : ∃ i o, Lb.Std .read i m ∧ Lb.Std .write o m)
    {h : Handle} (eh : (Bzip2.Oracle.Stdio.read b.handle (b.buf != .null) b.len.toInt
      b.alloc).handle = some h) (hr : h.writing = false)
    (L : BZ2_compressBlock.Layout) (hL : L.stream.block = b.hb) :
    Pre E Lb m' ⟨some h, L, b.f, (Bzip2.Oracle.Stdio.read b.handle (b.buf != .null) b.len.toInt
      b.alloc).alloc⟩ := by
  have p := BZ2_bzReadClose.pre_after_read pre post none nofun
  obtain ⟨i, o, hi, ho⟩ := std
  refine ⟨post.step.ready, fun _ => ⟨i, o, post.step.std _ _ hi, post.step.std _ _ ho⟩, ?_, ?_, ?_⟩
  · rintro _ s ⟨⟩ hs
    have := reading_of_close p eh hs
    show Reading Lb L.stream.block b.f h s m'
    rw [hL]
    exact this
  · rintro _ w ⟨⟩ hs
    simp [Handle.writing, hs] at hr
  · rintro _ w ⟨⟩ hs
    simp [Handle.writing, hs] at hr

/-- **A handle that `BZ2_bzReadOpen` has just made can be closed.** `placed` is what C says of the
address that `malloc` gives. -/
theorem pre_after_read_open {b : BZ2_bzReadOpen.Args} {R : Reply Unit} {p : Ptr}
    (open_ : BZ2_bzReadOpen.Pre E (BZ2_bzReadClose.whole Lb) m b)
    (post : BZ2_bzReadOpen.Post E (BZ2_bzReadClose.whole Lb) m b R p m') {h : Handle}
    (e : R.handle = some h) (placed : ∀ hb, p = .mem hb 0 → BZ2_bzRead.Placed hb m')
    (std : ∃ i o, Lb.Std .read i m ∧ Lb.Std .write o m)
    (L : BZ2_compressBlock.Layout) (hL : p = .mem L.stream.block 0) :
    Pre E Lb m' ⟨some h, L, b.file, R.alloc⟩ := by
  obtain ⟨hb, ep, c⟩ := BZ2_bzReadClose.pre_after_open open_ post e placed
  obtain ⟨_, _, _, _, ⟨_, _, s, r, -⟩, -⟩ := post.handleIn h e
  obtain ⟨i, o, hi, ho⟩ := std
  have hb' : L.stream.block = hb := by
    rw [hL] at ep
    injection ep
  refine ⟨post.step.ready, fun _ => ⟨i, o, post.step.std _ _ hi, post.step.std _ _ ho⟩, ?_, ?_, ?_⟩
  · rintro _ s' ⟨⟩ hs
    show Reading Lb L.stream.block b.file h s' m'
    rw [hb']
    exact reading_of_close c rfl hs
  · rintro _ w ⟨⟩ hs
    rw [r.strm] at hs
    cases hs
  · rintro _ w ⟨⟩ hs
    rw [r.strm] at hs
    cases hs

/-! ## Writing -/

/-- **Unless its file is in error, a handle opened for writing has no input left over and its
compressor is running.** -/
def Tidy (h : Handle) : Prop :=
  ∀ w, h.strm = .compress w → h.file.ferror = false → h.unused = .empty ∧ w.state.mode = .running

/-- A handle just opened. -/
theorem tidy_open {f : Option File} {level verbosity factor : Int} {al : Alloc} {h : Handle}
    (e : (writeOpen f level verbosity factor al).handle = some h) : Tidy h := by
  have key : ∃ F st, h = ⟨F, .compress { state := st }, .empty, .ok⟩ ∧
      st.mode = .running := by
    unfold writeOpen at e
    split at e
    · cases e
    split at e
    · cases e
    split at e
    · cases e
    split at e
    · cases e
    dsimp only at e
    split at e
    · rename_i hi
      obtain ⟨-, wf, hst⟩ := Bzip2.Proofs.Stdio.Write.init_some _ _ _ _ _ _ hi
      cases e
      exact ⟨_, _, rfl, by rw [hst]⟩
    · cases e
  obtain ⟨F, st, rfl, hm⟩ := key
  rintro w ⟨⟩ -
  exact ⟨rfl, hm⟩

/-- What is written short sets the error indicator. -/
theorem fwrite_short {F : File} {bs : ByteArray} (h : (F.fwrite bs).1 ≠ bs.size) :
    (F.fwrite bs).2.ferror = true := by
  unfold File.fwrite at h ⊢
  by_cases e : bs.isEmpty = true
  · rw [ite_eq_left e] at h
    simp only [ByteArray.isEmpty, beq_iff_eq] at e
    exact absurd e.symm h
  · rw [ite_eq_right e] at h ⊢
    split at h
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl

/-- The loop of a write: it uses up the input, or the file is in error. -/
theorem tidy_loop {al : Alloc} : ∀ (n : Nat) (w : Writer) (input : ByteArray) (F : File),
    Runs w.state → w.state.mode = .running → 0 < input.size →
    potRun w.state input.size < n * maxUnused →
    (writeLoop n w input F al).2.2.2.ferror = false →
    (writeLoop n w input F al).2.2.1 = .empty ∧
      (writeLoop n w input F al).2.1.state.mode = .running := by
  intro n
  induction n with
  | zero => intro w input F _ _ _ h; omega
  | succ n ih =>
    intro w input F hr hm hi hp hf
    obtain ⟨status, mode, pot, out⟩ := hr.measure hm hi al
    by_cases e : (F.fwrite (pass w.state input al).1.produced).1 ≠
        (pass w.state input al).1.produced.size ∨
        (F.fwrite (pass w.state input al).1.produced).2.ferror = true
    · rw [writeLoop_error status e] at hf
      have := e.elim fwrite_short id
      rw [this] at hf
      cases hf
    · rw [not_or, not_not, Bool.not_eq_true] at e
      rw [writeLoop_written status e.1 e.2] at hf ⊢
      by_cases z : (left w input al).size = 0
      · rw [ite_eq_left z] at hf ⊢
        exact ⟨ByteArray.size_eq_zero_iff.mp z, mode⟩
      · rw [ite_eq_right z] at hf ⊢
        have full := out.resolve_left z
        refine ih _ _ _ (hr.after input al) mode (Nat.pos_of_ne_zero z) ?_ hf
        rw [full] at pot
        have : (n + 1) * maxUnused = n * maxUnused + maxUnused := Nat.succ_mul _ _
        omega

/-- **Every write keeps it**, whatever it answers. -/
theorem tidy_write {h h' : Handle} {w : Writer} (hw : h.strm = .compress w) (hr : Runs w.state)
    (t : Tidy h) (buf : Option ByteArray) (len : BitVec 32) (al : Alloc)
    (enough : ∀ c, buf = some c → 0 < len.toInt → h.file.ferror = false → len.toNat ≤ c.size)
    (e : (write (some h) buf len.toInt al).handle = some h') : Tidy h' := by
  -- a refusal changes the last code only
  have same : ∀ c : Code, Tidy { h with lastErr := c } := fun c w' e' ok => t w' e' ok
  unfold write at e
  cases buf with
  | none => cases e; exact same _
  | some buf =>
    dsimp only at e
    by_cases neg : len.toInt < 0
    · rw [ite_eq_left neg] at e
      cases e; exact same _
    rw [ite_eq_right neg, hw] at e
    dsimp only at e
    split_ifs at e with err zero
    · cases e; exact same _
    · cases e; exact same _
    have ok := Bool.eq_false_iff.mpr err
    obtain ⟨un, mode⟩ := t w hw ok
    obtain rfl := (Option.some.inj e).symm
    rintro w' hw' ok'
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj hw'
    dsimp only at ok' ⊢
    have lt := len.isLt
    have sz : (buf.extract 0 len.toInt.toNat).size ≤ len.toInt.toNat := by
      rw [ByteArray.size_extract]; omega
    have ub : len.toInt < 2 ^ 31 := by have := BitVec.toInt_lt (x := len); simpa using this
    by_cases hz : 0 < (buf.extract 0 len.toInt.toNat).size
    · refine tidy_loop outputFuel w _ h.file hr mode hz ?_ ok'
      have := hr.enough mode (input := buf.extract 0 len.toInt.toNat) (by omega)
      refine this.trans_le (Nat.mul_le_mul_right _ ?_)
      unfold BZ2_bzWrite.passes outputFuel
      decide
    · have pos : 0 < len.toInt := by
        have : len.toInt ≠ 0 := by simpa using zero
        omega
      have le := enough buf rfl pos ok
      rw [ByteArray.size_extract] at hz
      have := BitVec.toInt_eq_toNat_cond len
      split at this <;> omega

/-- **After any call of `BZ2_bzWrite` on a handle opened for writing, a failed one included, the
handle can be closed.** `pre`, `post` and `able` are of that call, and `tidy` of the handle before
it. The last two hypotheses are `Finish.number` and `Finish.fits`: they are asked only if the write
left `BZ_OK` and no file error. -/
theorem pre_after_write {b : BZ2_bzWrite.Args} (pre : BZ2_bzWrite.Pre E Lb m b)
    (post : BZ2_bzWrite.Post E Lb b m b.reply m')
    (std : ∃ i o, Lb.Std .read i m ∧ Lb.Std .write o m)
    {h : Handle} {w : Writer} (eh : b.handle = some h) (hw : h.strm = .compress w)
    (able : Able E b.L w m)
    (incs : ∀ e o, b.err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o)
    (tidy : Tidy h)
    (last : ∀ h' w', b.reply.handle = some h' → h'.strm = .compress w' →
      h'.file.ferror = false → h'.lastErr = .ok →
      BZ2_bzWriteClose64.Numbers w' b.reply.alloc ∧
        BZ2_bzWriteClose64.Fits E b.f b.hb noCounters (BZ2_bzwrite.inside E m')) :
    ∃ h' n k, b.reply.handle = some h' ∧ Tidy h' ∧
      Pre E Lb m' ⟨some h', b.L.moved n k, b.f, b.reply.alloc⟩ := by
  obtain ⟨h', w', n, k, e, -, rep, -, ab⟩ := post.write h w eh hw
  have ti : Tidy h' := tidy_write hw able.runs tidy b.buf b.len b.alloc
    (fun c hb pos ok => (pre.loop h w c ⟨eh, hw, hb, pos, ok⟩).size) (by rw [← eh]; exact e)
  obtain ⟨i, o, hi, ho⟩ := std
  refine ⟨h', n, k, e, ti, post.step.ready,
    fun _ => ⟨i, o, post.step.std _ _ hi, post.step.std _ _ ho⟩, ?_, ?_, ?_⟩
  · rintro _ s ⟨⟩ hs
    rw [rep.strm] at hs
    cases hs
  · rintro _ w2 ⟨⟩ hs
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (rep.strm.symm.trans hs)
    exact rep
  · rintro _ w2 ⟨⟩ hs ok code
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (rep.strm.symm.trans hs)
    obtain ⟨num, fits⟩ := last h' w' e hs ok code
    exact ⟨(ti _ hs ok).1, ab able incs, num, fits⟩

/-- **A handle that `BZ2_bzWriteOpen` has just made can be closed.** The hypotheses are those of
`BZ2_bzWrite.able_open` (`fn/BZ2_bzWrite/Open.lean`), and the last two are `Finish.number` and
`Finish.fits`. -/
theorem pre_after_write_open {err : Option BZ2_bzDecompressInit.Address} {f p : Ptr} {F : File}
    {t : BZ2_bzDecompressInit.Address} {al : Alloc} {level v wf : BitVec 32} {ok : Mem → Nat → Bool}
    {place : Mem → Nat → Option Nat} {h : Handle}
    (hc : BZ2_bzWriteOpen.Callees E Lb) (hs : StackRoom E m 0)
    (pre : BZ2_bzWriteOpen.Pre E Lb m err f (some F) t)
    (pend : BZ2_bzWriteOpen.Pending al (BZ2_bzWriteOpen.mallocFailure E ok place err f level m))
    (ho : (writeOpen (some F) level.toInt v.toInt wf.toInt al).handle = some h)
    (post : BZ2_bzWriteOpen.FullPost E Lb ok place err f level v wf al.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt al) p m')
    (quiet : v.toInt < 2)
    (valid : ∀ m₁ k, ok m₁ k = true → ∃ ad, place m₁ k = some ad ∧ 0 < ad ∧ ad + k < 2 ^ 64)
    {kg : Nat} {obg : Obj} (hg : E.glob "blocksort.c:incs" = .mem kg 0) (hk : m[kg]? = some obg)
    (alive : obg.live = true) (size : 56 ≤ obg.bytes.size)
    (table : ∀ k < 14, readBytes obg.bytes (4 * k) 4 =
      encode 32 (BitVec.ofNat 32 gaps[k]!))
    (herr : ∀ e, err = some e → e.block ≠ kg)
    (std : ∃ i o, Lb.Std .read i m ∧ Lb.Std .write o m)
    (last : ∀ L w, WriteRep E Lb L f h w m' →
      BZ2_bzWriteClose64.Numbers w (writeOpen (some F) level.toInt v.toInt wf.toInt al).alloc ∧
        BZ2_bzWriteClose64.Fits E f L.stream.block noCounters (BZ2_bzwrite.inside E m')) :
    ∃ L, p = .mem L.stream.block 0 ∧ Tidy h ∧
      Pre E Lb m' ⟨some h, L, f,
        (writeOpen (some F) level.toInt v.toInt wf.toInt al).alloc⟩ := by
  obtain ⟨L, w, e, rep, able, -⟩ := BZ2_bzWrite.able_open hc hs pre pend ho post quiet valid hg hk
    alive size table herr
  have ti : Tidy h := tidy_open ho
  obtain ⟨i, o, hi, ho'⟩ := std
  refine ⟨L, e, ti, post.post.step.ready,
    fun _ => ⟨i, o, post.post.step.std _ _ hi, post.post.step.std _ _ ho'⟩, ?_, ?_, ?_⟩
  · rintro _ s ⟨⟩ hs
    rw [rep.strm] at hs
    cases hs
  · rintro _ w2 ⟨⟩ hs
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (rep.strm.symm.trans hs)
    exact rep
  · rintro _ w2 ⟨⟩ hs ok _
    obtain rfl := Bzip2.Oracle.Stdio.Strm.compress.inj (rep.strm.symm.trans hs)
    obtain ⟨num, fits⟩ := last L w rep
    exact ⟨(ti _ hs ok).1, able, num, fits⟩

end Bzip2.Bridge.Fn.BZ2_bzclose

import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Stdio
import Bzip2.Proofs.Stdio.Potential
import Bzip2.Proofs.StreamInvariance.Roundtrip.Step

/-!
# Stdio proofs: writing a file

A write handle holds a compressor. Between calls it is in the invariant of the roundtrip proof
of the resumable compressor (`Bzip2.Proofs.StreamInvariance.Roundtrip.Inv.SInv`) for the bytes
it has been given and the bytes it has written to the file (`Holds`). `write_ok` says that a
`BZ2_bzWrite` (`bzlib.c:964-1005`) that answers `BZ_OK` has consumed all its bytes and written
all the compressor put out (`bzlib.c:994-999`), and `write_succeeds` that it does answer
`BZ_OK` when no output call fails. `close_ok` and `close_succeeds` say the same of
`BZ2_bzWriteClose64` with `abandon` 0 (`bzlib.c:1021-1086`), after which the bytes written are
one whole stream.

The loops end within `outputFuel` passes because every pass that goes on fills the buffer
(`bzlib.c:1002`, `bzlib.c:1064`) and lowers the potential of `Bzip2.Proofs.Stdio.Potential` by
as much. That needs `len` in the range of `int`.
-/

open private allocate from Bzip2.Oracle.Stream.Compress

namespace Bzip2.Proofs.Stdio.Write

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Compress Bzip2.Oracle.Stdio
  Bzip2.Proofs.Compress.Writer Bzip2.Proofs.StreamInvariance.Roundtrip.Inv
  Bzip2.Proofs.StreamInvariance.Roundtrip.Ops Bzip2.Proofs.StreamInvariance.Roundtrip.Step
  Bzip2.Proofs.StreamInvariance.Roundtrip.Handle Bzip2.Proofs.Stdio.Potential
  Bzip2.Proofs.Stdio.Bound

/-- No output call of the file is to fail, and its error indicator is clear. -/
def NoFail (f : File) : Prop := f.error = false ∧ ∀ o ∈ f.script, o = Outcome.ok

/-- With no failure to come, `fwrite` takes every byte. -/
theorem fwrite_noFail (f : File) (b : ByteArray) (h : NoFail f) :
    (f.fwrite b).1 = b.size ∧ NoFail (f.fwrite b).2 ∧
      (f.fwrite b).2.written = f.written ++ b := by
  obtain ⟨he, hs⟩ := h
  unfold File.fwrite
  split
  · rename_i hb
    have hb0 : b.size = 0 := by simpa [ByteArray.isEmpty] using hb
    have : b = .empty := ByteArray.size_eq_zero_iff.mp hb0
    exact ⟨hb0.symm, ⟨he, hs⟩, by simp [this]⟩
  · split
    · rename_i h0
      exact ⟨rfl, ⟨he, hs⟩, rfl⟩
    · rename_i script h0
      exact ⟨rfl, ⟨he, fun o ho => hs o (by rw [h0]; exact List.mem_cons_of_mem _ ho)⟩, rfl⟩
    · rename_i accepted script h0
      have := hs (.fail accepted) (by rw [h0]; exact List.mem_cons_self)
      cases this

/-- An `fwrite` that leaves the error indicator clear took every byte. -/
theorem fwrite_noError (f : File) (b : ByteArray) (h : (f.fwrite b).2.error = false) :
    (f.fwrite b).2.written = f.written ++ b := by
  revert h
  unfold File.fwrite
  split
  · rename_i hb
    have hb0 : b.size = 0 := by simpa [ByteArray.isEmpty] using hb
    have : b = .empty := ByteArray.size_eq_zero_iff.mp hb0
    simp [this]
  · split
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact fun h => by cases h

/-- With no failure to come, `fflush` sets no error and writes nothing. -/
theorem fflush_noFail (f : File) (h : NoFail f) :
    NoFail f.fflush ∧ f.fflush.written = f.written := by
  obtain ⟨he, hs⟩ := h
  unfold File.fflush
  split
  · exact ⟨⟨he, hs⟩, rfl⟩
  · rename_i script h0
    exact ⟨⟨he, fun o ho => hs o (by rw [h0]; exact List.mem_cons_of_mem _ ho)⟩, rfl⟩
  · rename_i accepted script h0
    have := hs (.fail accepted) (by rw [h0]; exact List.mem_cons_self)
    cases this

/-- `fflush` writes nothing. -/
theorem fflush_written (f : File) : f.fflush.written = f.written := by
  unfold File.fflush
  split <;> rfl

/-- A compressor between `BZ2_bzWrite` calls: the invariant for the bytes consumed `P` and put
out `O`, still running, with the block not full while input is taken, and of bounded size. -/
structure Ready (wf lv : Nat) (s : State) (P O : List UInt8) : Prop where
  /-- The compressor's invariant. -/
  sinv : ∃ bs fin, SInv wf lv s bs P O fin
  /-- No finish has been asked for. -/
  mode : s.mode = .running
  /-- While input is taken, the block is not full. -/
  notFull : s.outputting = false → s.rl.block.size < Oracle.Compress.Blocks.nblockMax lv
  /-- The sizes of `Potential`. -/
  bnd : Bnd s

/-- The potential of a ready compressor, with `rest` bytes of input to take. -/
theorem potRun_le {wf lv : Nat} {s : State} {P O : List UInt8} (h : Ready wf lv s P O)
    (rest : Nat) : potRun s rest ≤ zmax + 64 * 900000 + 320 * rest := by
  obtain ⟨bs, fin, hs⟩ := h.sinv
  have hz := h.bnd.2
  have hl := hs.levelOk.2
  have hfill : fill s ≤ 900000 := by
    unfold fill
    split
    · exact Nat.zero_le _
    · rename_i ho
      have := h.notFull (by simpa using ho)
      unfold Oracle.Compress.Blocks.nblockMax at this
      omega
  unfold potRun pending
  omega

/-- A `BZ_RUN` call with input and a buffer of room (`bzlib.c:988-990`): the compressor stays ready,
consumes input and reports bytes; it answers `BZ_RUN_OK`, and unless it takes all the input it
fills the buffer, lowering the potential by as much. -/
theorem step_run {wf lv : Nat} {s : State} {P O : List UInt8} (h : Ready wf lv s P O)
    (input : ByteArray) (alloc : Alloc) :
    let r := Compress.step s .run input maxUnused alloc
    Ready wf lv r.2.1 (P ++ input.data.toList.take r.1.consumed)
        (O ++ r.1.produced.data.toList) ∧
      r.1.consumed ≤ input.size ∧ r.1.status ≠ .ok ∧
      (0 < input.size → r.1.status = .runOk ∧
        potRun r.2.1 (input.size - r.1.consumed) + r.1.produced.size ≤ potRun s input.size ∧
        (r.1.consumed = input.size ∨ r.1.produced.size = maxUnused)) := by
  obtain ⟨bs, fin, hs⟩ := h.sinv
  have hm := h.mode
  have hstep := step_eq s .run input maxUnused alloc
  have hcall : callOf s .run input maxUnused =
      (if (s.handleCompress input maxUnused).1 then .runOk else .paramError,
        (s.handleCompress input maxUnused).2.1, (s.handleCompress input maxUnused).2.2.1,
        (s.handleCompress input maxUnused).2.2.2) := by
    unfold callOf
    rw [hm]
  rw [hcall] at hstep
  simp only [Prod.mk.injEq] at hstep
  obtain ⟨h1, h2, h3, h4⟩ := hstep
  have hsp := (handle_spec hs (by rw [hm]; decide) input maxUnused (fun hc => absurd hm hc)
    h.notFull).1
  have hbd := handle_bound hs (Or.inl hm) input maxUnused
    (fun hc => absurd (hm.symm.trans hc) (by decide)) (fun hc => absurd hm hc) h.notFull h.bnd
    (fun hc => absurd (hm.symm.trans hc) (by decide)) (potRun s input.size) (fun _ => le_rfl)
    (fun hc => absurd (hm.symm.trans hc) (by decide))
  dsimp only at hbd ⊢
  rw [h1, h2, h3, h4]
  rw [hm] at hbd hsp
  obtain ⟨hx, he⟩ := hbd
  obtain ⟨bs', fin', hs'⟩ := hsp.sinv
  have hno : (if (s.handleCompress input maxUnused).1 then Status.runOk else .paramError) ≠
      .ok := by
    split <;> decide
  refine ⟨⟨⟨bs', fin', hs'⟩, hsp.mode, hsp.notFull, hx.bnd⟩, hsp.used, hno, fun hpos => ?_⟩
  obtain ⟨hpot, hprog⟩ := hx.run rfl
  have hex := he.1 rfl
  have hp : (s.handleCompress input maxUnused).1 = true := by
    rcases hprog with hp | ⟨hu, ho⟩
    · exact hp
    · dsimp only at hu ho hex
      rcases hex with hex | hex
      · omega
      · rw [ho] at hex
        exact absurd hex (by decide)
  exact ⟨by rw [hp]; rfl, hpot, hex⟩

/-- Bytes of a list appended are the bytes appended. -/
theorem mk_append (a : List UInt8) (b : ByteArray) :
    ByteArray.mk (a ++ b.data.toList).toArray = ByteArray.mk a.toArray ++ b := by
  apply ByteArray.ext
  simp

/-- The rest of the input after a call, after what it consumed, is the input. -/
theorem take_append_extract (input : ByteArray) (n : Nat) (P : List UInt8) :
    P ++ input.data.toList.take n ++ (input.extract n input.size).data.toList =
      P ++ input.data.toList := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (l := input.data.toList.drop n), List.append_assoc,
    List.take_append_drop]
  rw [List.length_drop, Array.length_toList]
  exact Nat.le_refl _

/-- The loop of `BZ2_bzWrite` that ends with `BZ_OK` has used all the input, and the file has
taken all the compressor put out. -/
theorem writeLoop_ok {wf lv : Nat} (alloc : Alloc) :
    ∀ (fuel : Nat) (w : Writer) (input : ByteArray) (file : File) (P O : List UInt8),
      Ready wf lv w.state P O → file.written = ByteArray.mk O.toArray →
      ∀ (w' : Writer) (rest : ByteArray) (file' : File),
        writeLoop fuel w input file alloc = (.ok, w', rest, file') →
        ∃ O', Ready wf lv w'.state (P ++ input.data.toList) O' ∧
          file'.written = ByteArray.mk O'.toArray ∧ file'.error = false ∧ rest = .empty := by
  intro fuel
  induction fuel with
  | zero =>
    intro w input file P O _ _ w' rest file' h
    simp only [writeLoop, Prod.mk.injEq] at h
    exact absurd h.1 (by decide)
  | succ fuel ih =>
    intro w input file P O hr hw w' rest file' h
    have hs := step_run hr input alloc
    rcases hst : Compress.step w.state .run input maxUnused alloc with ⟨r, state, a⟩
    rw [hst] at hs
    dsimp only at hs
    obtain ⟨hr', hused, hno, -⟩ := hs
    rcases hfw : file.fwrite r.produced with ⟨n, file₁⟩
    simp only [writeLoop, hst, hfw] at h
    split at h
    · simp only [Prod.mk.injEq, Code.ok, Code.stream.injEq] at h
      exact absurd h.1 hno
    · split at h
      · simp only [Prod.mk.injEq] at h
        exact absurd h.1 (by decide)
      · rename_i hbad
        simp only [Bool.or_eq_true, not_or, File.ferror, Bool.not_eq_true] at hbad
        have herr : file₁.error = false := hbad.2
        have hw₁ : file₁.written = ByteArray.mk (O ++ r.produced.data.toList).toArray := by
          have := fwrite_noError file r.produced (by rw [hfw]; exact herr)
          rw [hfw] at this
          rw [this, hw, mk_append]
        split at h
        · rename_i hemp
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl, rfl⟩ := h
          have h0 : (input.extract r.consumed input.size).size = 0 := by
            simpa [ByteArray.isEmpty] using hemp
          have h1 : input.extract r.consumed input.size = .empty :=
            ByteArray.size_eq_zero_iff.mp h0
          have h2 := take_append_extract input r.consumed P
          rw [h1] at h2
          simp only [ByteArray.data_empty, List.append_nil] at h2
          rw [h2] at hr'
          exact ⟨_, hr', hw₁, herr, h1⟩
        · obtain ⟨O', h1, h2⟩ := ih _ _ _ _ _ hr' hw₁ _ _ _ h
          rw [take_append_extract] at h1
          exact ⟨O', h1, h2⟩

/-- With no failure to come and enough fuel, the loop of `BZ2_bzWrite` answers `BZ_OK` and no
failure is to come after it. -/
theorem writeLoop_succeeds {wf lv : Nat} (alloc : Alloc) :
    ∀ (fuel : Nat) (w : Writer) (input : ByteArray) (file : File) (P O : List UInt8),
      Ready wf lv w.state P O → NoFail file → 0 < input.size →
      potRun w.state input.size < fuel * maxUnused →
      (writeLoop fuel w input file alloc).1 = .ok ∧
        NoFail (writeLoop fuel w input file alloc).2.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro w input file P O _ _ _ h; omega
  | succ fuel ih =>
    intro w input file P O hr hf hpos hpot
    have hs := step_run hr input alloc
    rcases hst : Compress.step w.state .run input maxUnused alloc with ⟨r, state, a⟩
    rw [hst] at hs
    dsimp only at hs
    obtain ⟨hr', hused, -, hmore⟩ := hs
    obtain ⟨hstat, hdec, hfull⟩ := hmore hpos
    have hfw := fwrite_noFail file r.produced hf
    rcases hfw' : file.fwrite r.produced with ⟨n, file₁⟩
    rw [hfw'] at hfw
    dsimp only at hfw
    obtain ⟨hn, hf₁, -⟩ := hfw
    have h1 : (r.status != .runOk) = false := by rw [hstat]; rfl
    have h2 : (n != r.produced.size || file₁.ferror) = false := by
      simp [hn, File.ferror, hf₁.1]
    simp only [writeLoop, hst, hfw', h1, h2, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨rfl, hf₁⟩
    · rename_i hemp
      have hrest : (input.extract r.consumed input.size).size = input.size - r.consumed := by
        rw [ByteArray.size_extract]
        omega
      have hpos' : 0 < (input.extract r.consumed input.size).size := by
        refine Nat.pos_of_ne_zero fun h0 => hemp ?_
        simpa [ByteArray.isEmpty] using h0
      refine ih _ _ _ _ _ hr' hf₁ hpos' ?_
      have hprod : r.produced.size = maxUnused := by
        rcases hfull with h | h
        · omega
        · exact h
      rw [hrest]
      dsimp only
      rw [Nat.add_mul, Nat.one_mul] at hpot
      omega

/-- A write handle of level `lv` and work factor `wf` with no failed call so far, given the
bytes `P`: its file holds the bytes `O` the compressor has put out, and nothing else. -/
structure Holds (wf lv : Nat) (h : Handle) (P O : List UInt8) : Prop where
  /-- It is a write handle whose compressor is ready. -/
  strm : ∃ w, h.strm = .compress w ∧ Ready wf lv w.state P O
  /-- What the file has taken. -/
  written : h.file.written = ByteArray.mk O.toArray
  /-- The error indicator is clear. -/
  error : h.file.error = false
  /-- No input is left over. -/
  unused : h.unused = .empty
  /-- The last call answered `BZ_OK`. -/
  lastErr : h.lastErr = .ok

/-- A `BZ2_bzWrite` of a whole chunk that answers `BZ_OK` leaves a handle holding it. -/
theorem write_ok {wf lv : Nat} {h : Handle} {P O : List UInt8} (hh : Holds wf lv h P O)
    (c : ByteArray) (alloc : Alloc)
    (hok : (Stdio.write (some h) (some c) c.size alloc).code = some .ok) :
    ∃ h' O', (Stdio.write (some h) (some c) c.size alloc).handle = some h' ∧
      Holds wf lv h' (P ++ c.data.toList) O' := by
  obtain ⟨w, hw, hr⟩ := hh.strm
  have hneg : ¬ (c.size : Int) < 0 := by omega
  have herr : h.file.ferror = false := hh.error
  unfold Stdio.write at hok ⊢
  simp only [hneg, ↓reduceIte, hw, herr, Bool.false_eq_true] at hok ⊢
  by_cases h0 : ((c.size : Int) == 0) = true
  · simp only [h0, ↓reduceIte, setErr, Option.map_some] at hok ⊢
    have hc : c = .empty := ByteArray.size_eq_zero_iff.mp (by simpa using h0)
    refine ⟨_, O, rfl, ⟨w, hw, ?_⟩, hh.written, hh.error, hh.unused, rfl⟩
    simpa [hc] using hr
  · have hext : c.extract 0 (c.size : Int).toNat = c := by simp
    simp only [h0, Bool.false_eq_true, ↓reduceIte, hext] at hok ⊢
    rcases hl : writeLoop outputFuel w c h.file alloc with ⟨code, w', rest, file'⟩
    rw [hl] at hok
    simp only [setErr, Option.some.injEq] at hok
    subst hok
    obtain ⟨O', h1, h2, h3, h4⟩ := writeLoop_ok alloc _ _ _ _ _ _ hr hh.written _ _ _ hl
    exact ⟨_, O', rfl, ⟨w', rfl, h1⟩, h2, h3, h4, rfl⟩

/-- With no failure to come and `len` in the range of `int`, `BZ2_bzWrite` answers `BZ_OK`,
and no failure is to come after it. -/
theorem write_succeeds {wf lv : Nat} {h : Handle} {P O : List UInt8} (hh : Holds wf lv h P O)
    (c : ByteArray) (alloc : Alloc) (hf : NoFail h.file) (hc : c.size < 2 ^ 31) :
    (Stdio.write (some h) (some c) c.size alloc).code = some .ok ∧
      ∀ h', (Stdio.write (some h) (some c) c.size alloc).handle = some h' → NoFail h'.file := by
  obtain ⟨w, hw, hr⟩ := hh.strm
  have hneg : ¬ (c.size : Int) < 0 := by omega
  have herr : h.file.ferror = false := hh.error
  unfold Stdio.write
  simp only [hneg, ↓reduceIte, hw, herr, Bool.false_eq_true]
  by_cases h0 : ((c.size : Int) == 0) = true
  · simp only [h0, ↓reduceIte, setErr, Option.map_some, Option.some.injEq]
    exact ⟨trivial, fun h' e => e ▸ hf⟩
  · have hext : c.extract 0 (c.size : Int).toNat = c := by simp
    have hpos : 0 < c.size := Nat.pos_of_ne_zero fun h => h0 (by rw [h]; rfl)
    have hpot : potRun w.state c.size < outputFuel * maxUnused := by
      have := potRun_le hr c.size
      unfold zmax at this
      unfold outputFuel maxUnused
      omega
    have hs := writeLoop_succeeds alloc _ _ _ _ _ _ hr hf hpos hpot
    simp only [h0, Bool.false_eq_true, ↓reduceIte, hext]
    rcases hl : writeLoop outputFuel w c h.file alloc with ⟨code, w', rest, file'⟩
    rw [hl] at hs
    simp only [setErr, Option.map_some, Option.some.injEq]
    exact ⟨hs.1, fun h' e => e ▸ hs.2⟩

/-- A compressor `BZ2_bzWriteClose64` is finishing: ready, or finishing with all input taken and
the stream not all put out. -/
structure Closing (wf lv : Nat) (s : State) (P O : List UInt8) : Prop where
  /-- The compressor's invariant. -/
  sinv : ∃ bs fin, SInv wf lv s bs P O fin
  /-- Running, or finishing. -/
  mode : s.mode = .running ∨
    s.mode = .finishing ∧ s.availInExpect = 0 ∧ Unfinished s
  /-- While input is taken, the block is not full. -/
  notFull : s.outputting = false → s.rl.block.size < Oracle.Compress.Blocks.nblockMax lv
  /-- The sizes of `Potential`. -/
  bnd : Bnd s

/-- The compressor a `BZ_FINISH` call with no input works on: in mode finishing. -/
theorem finish_setup {wf lv : Nat} {s : State} {P O : List UInt8} (h : Closing wf lv s P O) :
    ∃ t : State, callOf s .finish .empty maxUnused = t.finishing .finish .empty maxUnused ∧
      (∃ bs fin, SInv wf lv t bs P O fin) ∧ t.mode = .finishing ∧ t.availInExpect = 0 ∧
      Unfinished t ∧ (t.outputting = false → t.rl.block.size < Oracle.Compress.Blocks.nblockMax lv)
      ∧ Bnd t ∧ potFin t = potFin s := by
  obtain ⟨bs, fin, hs⟩ := h.sinv
  rcases h.mode with hm | ⟨hm, ha, hu⟩
  · have hfin : fin = false := by
      cases fin with
      | false => rfl
      | true =>
        obtain ⟨-, -, -, -, hm', -⟩ := hs.bitsFin rfl
        rw [hm] at hm'
        exact absurd hm' (by decide)
    subst hfin
    have hnf : ¬ (s.outputting = true ∧ s.rlEmpty = true) := fun hc => by
      have := (hs.flushing hc.1 hc.2 rfl).1
      rw [hm] at this
      cases this
    refine ⟨{ s with availInExpect := 0, mode := .finishing }, ?_, ⟨bs, false, ?_⟩, rfl, rfl,
      fun hc => hnf ⟨hc.1, hc.2.1⟩, h.notFull, h.bnd, rfl⟩
    · unfold callOf
      rw [hm]
      rfl
    · exact sInv_setMode hs .finishing 0 (fun ho hr _ => absurd ⟨ho, hr⟩ hnf)
        (fun h' => by cases h') (fun h' => by cases h')
  · refine ⟨s, ?_, ⟨bs, fin, hs⟩, hm, ha, hu, h.notFull, h.bnd, rfl⟩
    unfold callOf
    rw [hm]

/-- A `BZ_FINISH` call with no input and a buffer of room (`bzlib.c:1050-1052`): it ends the stream
with all of it put out, or answers `BZ_FINISH_OK` having filled the buffer, the potential
lowered by as much. -/
theorem step_finish {wf lv : Nat} {s : State} {P O : List UInt8} (h : Closing wf lv s P O)
    (alloc : Alloc) :
    let r := Compress.step s .finish .empty maxUnused alloc
    (r.1.status = .streamEnd ∧ ∃ s' bs, SInv wf lv s' bs P (O ++ r.1.produced.data.toList) true ∧
        pend s' = []) ∨
      (r.1.status = .finishOk ∧ Closing wf lv r.2.1 P (O ++ r.1.produced.data.toList) ∧
        r.1.produced.size = maxUnused ∧ potFin r.2.1 + r.1.produced.size ≤ potFin s) := by
  obtain ⟨bs, fin, hs⟩ := h.sinv
  have hnf := h.notFull
  have hspec := step_spec hs hnf .finish .empty maxUnused alloc
  have hstep := step_eq s .finish .empty maxUnused alloc
  obtain ⟨t, hcall, ⟨bst, fint, hst⟩, htm, hta, htu, htnf, htb, htp⟩ := finish_setup h
  have hsize : ByteArray.empty.size = 0 := rfl
  have haie : t.mode ≠ .running → t.availInExpect = ByteArray.empty.size := fun _ => hta
  have hsp := (handle_spec hst (by rw [htm]; decide) .empty maxUnused haie htnf).1
  have hbd := handle_bound hst (Or.inr htm) .empty maxUnused (fun _ => rfl) haie htnf htb
    (fun _ => htu) (potFin t) (fun hc => absurd (htm.symm.trans hc) (by decide))
    (fun _ => le_rfl)
  dsimp only at hbd hsp hspec ⊢
  rw [htm] at hbd hsp
  obtain ⟨hx, he⟩ := hbd
  obtain ⟨hpot, hprog⟩ := hx.fin rfl
  have hex := he.2 rfl
  dsimp only at hpot hprog hex
  have hp : (t.handleCompress .empty maxUnused).1 = true := by
    rcases hprog with hp | ⟨ho, hu⟩
    · exact hp
    · rcases hex with hex | hex
      · rw [ho] at hex
        exact absurd hex (by decide)
      · exact absurd hu hex.1
  have haie' : (t.handleCompress .empty maxUnused).2.2.2.availInExpect = 0 := by
    have := hsp.aie (by decide)
    dsimp only at this
    rw [this, hsize, Nat.zero_sub]
  have hg : (Action.finish != Action.finish || t.availInExpect != ByteArray.empty.size) =
      false := by
    rw [hta]
    rfl
  have hfinishing : t.finishing .finish .empty maxUnused =
      if 0 < (t.handleCompress .empty maxUnused).2.2.2.availInExpect ||
          !(t.handleCompress .empty maxUnused).2.2.2.rlEmpty ||
          (t.handleCompress .empty maxUnused).2.2.2.stateOutPos <
            (t.handleCompress .empty maxUnused).2.2.2.zbits.size then
        (.finishOk, (t.handleCompress .empty maxUnused).2.1,
          (t.handleCompress .empty maxUnused).2.2.1,
          (t.handleCompress .empty maxUnused).2.2.2)
      else
        (.streamEnd, (t.handleCompress .empty maxUnused).2.1,
          (t.handleCompress .empty maxUnused).2.2.1,
          { (t.handleCompress .empty maxUnused).2.2.2 with mode := .idle }) := by
    unfold State.finishing
    simp only [hg, Bool.false_eq_true, ↓reduceIte, hp, Bool.not_true]
  have hcons : (Compress.step s .finish .empty maxUnused alloc).1.consumed = 0 := by
    have := hspec.1
    simpa using this
  obtain ⟨-, bs', fin', hs', hnf', hend⟩ := hspec
  dsimp only at hs' hnf' hend
  rw [hcons, show ByteArray.empty.data.toList.take 0 = [] from rfl, List.append_nil] at hs'
  rw [hcall, hfinishing] at hstep
  split at hstep
  · rename_i hcond
    simp only [Prod.mk.injEq] at hstep
    obtain ⟨h1, -, h3, h4⟩ := hstep
    have hun : Unfinished (t.handleCompress .empty maxUnused).2.2.2 := by
      intro hc
      simp only [haie', Nat.lt_irrefl, decide_false, Bool.false_or, hc.2.1, Bool.not_true,
        decide_eq_true_eq] at hcond
      have := hc.2.2
      omega
    have hfull : (t.handleCompress .empty maxUnused).2.2.1.size = maxUnused := by
      rcases hex with hex | hex
      · exact hex
      · exact absurd hun hex.1
    right
    refine ⟨h1, ⟨⟨bs', fin', hs'⟩, Or.inr ?_, hnf',
      by rw [h4]; exact hx.bnd⟩, by rw [h3]; exact hfull, ?_⟩
    · rw [h4]
      exact ⟨hsp.mode, haie', hun⟩
    · rw [h3, h4, ← htp]
      exact hpot
  · simp only [Prod.mk.injEq] at hstep
    obtain ⟨h1, -, -, -⟩ := hstep
    obtain ⟨hfin, hpend⟩ := hend h1
    subst hfin
    exact Or.inl ⟨h1, _, bs', hs', hpend⟩

/-- The loop of `BZ2_bzWriteClose64` that ends with `BZ_OK` has finished the stream, and the
file has taken all the compressor put out. -/
theorem finishLoop_ok {wf lv : Nat} (alloc : Alloc) :
    ∀ (fuel : Nat) (w : Writer) (file : File) (P O : List UInt8),
      Closing wf lv w.state P O → file.written = ByteArray.mk O.toArray →
      ∀ (w' : Writer) (rest : ByteArray) (file' : File),
        finishLoop fuel w .empty file alloc = (.ok, w', rest, file') →
        ∃ s' bs O', SInv wf lv s' bs P O' true ∧ pend s' = [] ∧
          file'.written = ByteArray.mk O'.toArray ∧ file'.error = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro w file P O _ _ w' rest file' h
    simp only [finishLoop, Prod.mk.injEq] at h
    exact absurd h.1 (by decide)
  | succ fuel ih =>
    intro w file P O hc hw w' rest file' h
    have hs := step_finish hc alloc
    rcases hst : Compress.step w.state .finish .empty maxUnused alloc with ⟨r, state, a⟩
    rw [hst] at hs
    dsimp only at hs
    have hrest : ByteArray.empty.extract r.consumed ByteArray.empty.size = .empty := by
      apply ByteArray.ext
      simp
    have hstat : (r.status != .finishOk && r.status != .streamEnd) = false := by
      rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> rfl
    rcases hfw : file.fwrite r.produced with ⟨n, file₁⟩
    simp only [finishLoop, hst, hfw, hstat, hrest, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp only [Prod.mk.injEq] at h
      exact absurd h.1 (by decide)
    · rename_i hbad
      simp only [Bool.or_eq_true, not_or, File.ferror, Bool.not_eq_true] at hbad
      have herr : file₁.error = false := hbad.2
      have hw₁ : file₁.written = ByteArray.mk (O ++ r.produced.data.toList).toArray := by
        have := fwrite_noError file r.produced (by rw [hfw]; exact herr)
        rw [hfw] at this
        rw [this, hw, mk_append]
      rcases hs with ⟨h1, s', bs, hsinv, hpend⟩ | ⟨h1, hc', -, -⟩
      · have he : (r.status == .streamEnd) = true := by rw [h1]; rfl
        simp only [he, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨-, -, -, rfl⟩ := h
        exact ⟨s', bs, _, hsinv, hpend, hw₁, herr⟩
      · have he : (r.status == .streamEnd) = false := by rw [h1]; rfl
        simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        exact ih _ _ _ _ hc' hw₁ _ _ _ h

/-- With no failure to come and enough fuel, the loop of `BZ2_bzWriteClose64` answers `BZ_OK`
and no failure is to come after it. -/
theorem finishLoop_succeeds {wf lv : Nat} (alloc : Alloc) :
    ∀ (fuel : Nat) (w : Writer) (file : File) (P O : List UInt8),
      Closing wf lv w.state P O → NoFail file → potFin w.state < fuel * maxUnused →
      (finishLoop fuel w .empty file alloc).1 = .ok ∧
        NoFail (finishLoop fuel w .empty file alloc).2.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro w file P O _ _ h; omega
  | succ fuel ih =>
    intro w file P O hc hf hpot
    have hs := step_finish hc alloc
    rcases hst : Compress.step w.state .finish .empty maxUnused alloc with ⟨r, state, a⟩
    rw [hst] at hs
    dsimp only at hs
    have hrest : ByteArray.empty.extract r.consumed ByteArray.empty.size = .empty := by
      apply ByteArray.ext
      simp
    have hstat : (r.status != .finishOk && r.status != .streamEnd) = false := by
      rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> rfl
    have hfw := fwrite_noFail file r.produced hf
    rcases hfw' : file.fwrite r.produced with ⟨n, file₁⟩
    rw [hfw'] at hfw
    dsimp only at hfw
    obtain ⟨hn, hf₁, -⟩ := hfw
    have h2 : (n != r.produced.size || file₁.ferror) = false := by
      simp [hn, File.ferror, hf₁.1]
    simp only [finishLoop, hst, hfw', hstat, h2, hrest, Bool.false_eq_true, ↓reduceIte]
    rcases hs with ⟨h1, -⟩ | ⟨h1, hc', hprod, hdec⟩
    · have he : (r.status == .streamEnd) = true := by rw [h1]; rfl
      simp only [he, ↓reduceIte]
      exact ⟨trivial, hf₁⟩
    · have he : (r.status == .streamEnd) = false := by rw [h1]; rfl
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      refine ih _ _ _ _ hc' hf₁ ?_
      rw [Nat.add_mul, Nat.one_mul] at hpot
      dsimp only
      omega

/-- A ready compressor can be closed. -/
theorem Ready.closing {wf lv : Nat} {s : State} {P O : List UInt8} (h : Ready wf lv s P O) :
    Closing wf lv s P O :=
  ⟨h.sinv, Or.inl h.mode, h.notFull, h.bnd⟩

/-- A code that does not differ from `BZ_OK` is `BZ_OK`. -/
theorem eq_ok_of_not_bne (c : Code) (h : ¬ (c != .ok) = true) : c = .ok := by
  revert h
  cases c with
  | stream status => cases status <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- A `BZ2_bzWriteClose64` without `abandon` that answers `BZ_OK` leaves a file that has taken a
stream of the bytes the handle was given. -/
theorem close_ok {wf lv : Nat} {h : Handle} {P O : List UInt8} (hh : Holds wf lv h P O)
    (alloc : Alloc) (hok : (writeClose64 (some h) false alloc).code = some .ok) :
    ∃ file s bs O', (writeClose64 (some h) false alloc).file = some file ∧
      SInv wf lv s bs P O' true ∧ pend s = [] ∧ file.written = ByteArray.mk O'.toArray := by
  obtain ⟨w, hw, hr⟩ := hh.strm
  have herr : h.file.ferror = false := hh.error
  have hle : (h.lastErr == .ok) = true := by rw [hh.lastErr]; rfl
  unfold writeClose64 at hok ⊢
  simp only [hw, herr, hle, hh.unused, Bool.not_false, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rcases hl : finishLoop outputFuel w .empty h.file alloc with ⟨code, w', rest, file'⟩
  rw [hl] at hok
  simp only at hok ⊢
  split at hok
  · rename_i hne
    simp only [setErr, Option.some.injEq] at hok
    rw [hok] at hne
    exact absurd hne (by decide)
  rename_i hcode
  have hcode' : code = .ok := eq_ok_of_not_bne _ hcode
  subst hcode'
  obtain ⟨s, bs, O', h1, h2, h3, h4⟩ :=
    finishLoop_ok alloc _ _ _ _ _ hr.closing hh.written _ _ _ hl
  have hfe : file'.ferror = false := h4
  have hne : (Code.ok != Code.ok) = false := by decide
  simp only [hne, hfe, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true] at hok ⊢
  by_cases hfl : file'.fflush.ferror = true
  · simp only [hfl, Bool.and_self, ↓reduceIte, setErr, Option.some.injEq] at hok
    exact absurd hok (by decide)
  · have hfl' : file'.fflush.ferror = false := by simpa using hfl
    simp only [hfl']
    exact ⟨_, s, bs, O', rfl, h1, h2, by rw [fflush_written]; exact h3⟩

/-- With no failure to come, `BZ2_bzWriteClose64` without `abandon` answers `BZ_OK`. -/
theorem close_succeeds {wf lv : Nat} {h : Handle} {P O : List UInt8} (hh : Holds wf lv h P O)
    (alloc : Alloc) (hf : NoFail h.file) :
    (writeClose64 (some h) false alloc).code = some .ok := by
  obtain ⟨w, hw, hr⟩ := hh.strm
  have herr : h.file.ferror = false := hh.error
  have hle : (h.lastErr == .ok) = true := by rw [hh.lastErr]; rfl
  have hpot : potFin w.state < outputFuel * maxUnused := by
    have h1 := hr.bnd.2
    have h2 : potFin w.state ≤ 2 * zmax := by
      unfold potFin pending
      split <;> omega
    unfold zmax at h2
    unfold outputFuel maxUnused
    omega
  have hs := finishLoop_succeeds alloc _ _ _ _ _ hr.closing hf hpot
  unfold writeClose64
  simp only [hw, herr, hle, hh.unused, Bool.not_false, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte]
  rcases hl : finishLoop outputFuel w .empty h.file alloc with ⟨code, w', rest, file'⟩
  rw [hl] at hs
  obtain ⟨h1, h2⟩ := hs
  dsimp only at h1 h2
  subst h1
  have hfe : file'.ferror = false := h2.1
  have hfl : file'.fflush.ferror = false := (fflush_noFail file' h2).1.1
  have hne : (Code.ok != Code.ok) = false := by decide
  simp only [hne, hfe, hfl, Bool.not_false, Bool.and_self, Bool.and_false, ↓reduceIte,
    Bool.false_eq_true]

/-- An Init of the compressor that gives a state had a level in range (`bzlib.c:159-162`), and
the state is the one of that level and some work factor. -/
theorem init_some (level workFactor : Nat) (alloc a : Alloc) (st : Status) (state : State)
    (h : Compress.init level workFactor alloc = (st, some state, a)) :
    (1 ≤ level ∧ level ≤ 9) ∧ ∃ wf, state = { level := level, workFactor := wf } := by
  unfold Compress.init at h
  split at h
  · cases h
  rename_i hrange
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
  refine ⟨by omega, ?_⟩
  dsimp only at h
  split at h
  · cases h
  split at h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨_, h.2.1.symm⟩
  · cases h

/-- A `BZ2_bzWriteOpen` that gives a handle: the level is in range, the file is the one given,
and the handle holds nothing yet. -/
theorem writeOpen_holds (f : File) (blockSize100k verbosity workFactor : Int) (alloc : Alloc)
    (h : Handle)
    (hopen : (writeOpen (some f) blockSize100k verbosity workFactor alloc).handle = some h)
    (hw : f.written = .empty) :
    ∃ wf, Holds wf blockSize100k.toNat h [] [] ∧ h.file = f ∧
      1 ≤ blockSize100k.toNat ∧ blockSize100k.toNat ≤ 9 := by
  unfold writeOpen at hopen
  dsimp only at hopen
  split at hopen
  · cases hopen
  rename_i hargs
  split at hopen
  · cases hopen
  rename_i herr
  split at hopen
  · cases hopen
  rename_i alloc' htake
  split at hopen
  · rename_i st state a hinit
    simp only [setErr, Option.map_some, Option.some.injEq] at hopen
    subst hopen
    obtain ⟨hl, wf, rfl⟩ := init_some _ _ _ _ _ _ hinit
    have hmax : 0 < Oracle.Compress.Blocks.nblockMax blockSize100k.toNat := by
      unfold Oracle.Compress.Blocks.nblockMax
      omega
    refine ⟨wf, ⟨⟨_, rfl, ⟨_, _, sInv_init _ wf hl⟩, rfl, fun _ => hmax, ?_, ?_⟩, hw,
      by simpa [File.ferror] using herr, rfl, rfl⟩, rfl, hl⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · cases hopen

/-- With arguments in range, a clear error indicator and no allocation to fail,
`BZ2_bzWriteOpen` gives a handle and answers `BZ_OK`. -/
theorem writeOpen_succeeds (f : File) (level verbosity workFactor : Nat) (alloc : Alloc)
    (hl : 1 ≤ level ∧ level ≤ 9) (hv : verbosity ≤ 4) (hwf : workFactor ≤ 250)
    (herr : f.error = false) (ha : alloc.failIn = none) :
    (writeOpen (some f) level verbosity workFactor alloc).code = some .ok ∧
      ∃ h, (writeOpen (some f) level verbosity workFactor alloc).handle = some h := by
  have hargs : ((level : Int) < 1 || 9 < (level : Int) || (workFactor : Int) < 0
      || 250 < (workFactor : Int) || (verbosity : Int) < 0 || 4 < (verbosity : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hfe : f.ferror = false := herr
  obtain ⟨live, failIn⟩ := alloc
  subst ha
  let wf : Int := if (workFactor : Int) == 0 then 30 else workFactor
  have hwf' : wf.toNat ≤ 250 := by
    simp only [wf]
    split <;> omega
  have hrange : ((level : Int).toNat < 1 || 9 < (level : Int).toNat || 250 < wf.toNat) =
      false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hinit : ∃ state a, Compress.init (level : Int).toNat wf.toNat
      { live := live + 1, failIn := none } = (.ok, some state, a) := by
    unfold Compress.init
    rw [hrange]
    simp [allocate, Alloc.take]
  obtain ⟨state, a, hinit⟩ := hinit
  unfold writeOpen
  simp only [hargs, hfe, Alloc.take, Bool.false_eq_true, ↓reduceIte]
  change (match Compress.init (level : Int).toNat wf.toNat { live := live + 1, failIn := none }
    with
    | (_, some state, alloc) => _
    | (status, none, alloc) => _ : Reply Unit).code = some .ok ∧ _
  rw [hinit]
  exact ⟨rfl, _, rfl⟩

end Bzip2.Proofs.Stdio.Write

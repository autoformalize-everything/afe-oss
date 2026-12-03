import Bzip2.Oracle.Stream.Decompress
import Bzip2.Proofs.StreamInvariance.Resume
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Proofs.Rle.Split

/-!
# Stream invariance: small and fast mode answer alike

The two modes differ in the arrays the decompressor keeps and in how the output loop looks ahead
and when it reports a corrupt block. Neither shows unless a call reports `BZ_DATA_ERROR`: the
parser's calls are those of `Resume.run_core`, the output loops those of `Output.run_spec`, and
the two runs stay in step.

The proof runs the two decompressors side by side and keeps them related by `Rel`: the same
stage, parser states equal up to `Machine.core` (mode, allocator and which arrays exist), the
allocators never to fail, output states with the same `Output.rem`, CRC state and stored CRC,
and the same combined CRC. The output states themselves can differ: the small loop and the fast
loop stop at different places of the walk, but `rem` says they still have the same bytes to
write. Each pass of `Decompress.loop` keeps `Rel` (`loop_rel`):
* a parse pass by `Resume.run_core`: the same return value, so the same block, the same status;
* an output pass that does not report corruption by `Output.run_spec`: the same bytes, the same
  room left, the same `rem` and CRC, and by `Output.finished_iff` the same finishedness. A pass
  that reports corruption makes its call answer `BZ_DATA_ERROR`, which the hypotheses exclude:
  so the two modes' different reports of a corrupt block never meet.

`stepAt_rel` lifts this to a call (the windows installed are the same) and `runFrom_rel` to the
list of calls; the `allocs` field of a step is not compared, as the modes allocate differently.
-/

namespace Bzip2.Proofs.StreamInvariance.Small

open Bzip2.Oracle Bzip2.Oracle.Stream
open Bzip2.Proofs.StreamInvariance.Machine (core)

/-- A small-mode state `s₁` and a fast-mode state `s₂` that answer every later call alike: the
same stage, parser and combined CRC up to the mode and the arrays, allocators that never fail,
and output states with the same bytes still to write and the same CRC states. -/
structure Rel (s₁ s₂ : Decompress.State) : Prop where
  stage : s₁.stage = s₂.stage
  core : core s₁.parser = core s₂.parser
  fail₁ : s₁.parser.alloc.failIn = none
  fail₂ : s₂.parser.alloc.failIn = none
  rem : Output.rem s₁.out = Output.rem s₂.out
  crc : s₁.out.crc = s₂.out.crc
  storedCrc : s₁.out.storedCrc = s₂.out.storedCrc
  combinedCrc : s₁.combinedCrc = s₂.combinedCrc

/-- The bytes of `a ++ b` are those of `a`, then those of `b`. -/
theorem toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [Bzip2.Proofs.Rle.Split.toList_eq]

/-- Related states run through `Decompress.loop` with the same fuel and room, and outputs so far
with the same bytes, end with the same status, the same bytes and related states, unless one of
them reports `BZ_DATA_ERROR`. -/
theorem loop_rel : ∀ (fuel : Nat) {s₁ s₂ : Decompress.State}, Rel s₁ s₂ → ∀ (avail : Nat)
    {p₁ p₂ : ByteArray}, p₁.toList = p₂.toList →
    (Decompress.loop fuel s₁ avail p₁).1 ≠ .dataError →
    (Decompress.loop fuel s₂ avail p₂).1 ≠ .dataError →
    (Decompress.loop fuel s₁ avail p₁).1 = (Decompress.loop fuel s₂ avail p₂).1 ∧
    (Decompress.loop fuel s₁ avail p₁).2.2.toList =
      (Decompress.loop fuel s₂ avail p₂).2.2.toList ∧
    Rel (Decompress.loop fuel s₁ avail p₁).2.1 (Decompress.loop fuel s₂ avail p₂).2.1
  | 0, _, _, h, _, _, _, hp, _, _ => ⟨rfl, hp, h⟩
  | fuel + 1, ⟨st₁, par₁, out₁, cc₁⟩, ⟨st₂, par₂, out₂, cc₂⟩, h, avail, p₁, p₂, hp, h₁, h₂ => by
    obtain ⟨hst, hcore, hf₁, hf₂, hrem, hcrc, hsc, hcc⟩ := h
    simp only at hst hcore hf₁ hf₂ hrem hcrc hsc hcc
    subst hst hcc
    cases st₁ with
    | halted status => exact ⟨rfl, hp, rfl, hcore, hf₁, hf₂, hrem, hcrc, hsc, rfl⟩
    | idle => exact ⟨rfl, hp, rfl, hcore, hf₁, hf₂, hrem, hcrc, hsc, rfl⟩
    | output =>
      simp only [Decompress.loop] at h₁ h₂ ⊢
      have hc₁ : (Decompress.Output.run par₁.small out₁ avail).corrupt = false := by
        cases hc : (Decompress.Output.run par₁.small out₁ avail).corrupt
        · rfl
        · simp [hc] at h₁
      have hc₂ : (Decompress.Output.run par₂.small out₂ avail).corrupt = false := by
        cases hc : (Decompress.Output.run par₂.small out₂ avail).corrupt
        · rfl
        · simp [hc] at h₂
      obtain ⟨hb₁, hrem₁, hcrc₁, hav₁, -, -, -, hsc₁⟩ := Output.run_spec par₁.small out₁ avail hc₁
      obtain ⟨hb₂, hrem₂, hcrc₂, hav₂, -, -, -, hsc₂⟩ := Output.run_spec par₂.small out₂ avail hc₂
      generalize Decompress.Output.run par₁.small out₁ avail = r₁ at *
      generalize Decompress.Output.run par₂.small out₂ avail = r₂ at *
      have hfin : r₁.state.finished = r₂.state.finished := by
        apply Bool.eq_iff_iff.mpr
        rw [Output.finished_iff, Output.finished_iff, hrem₁, hrem₂, hrem]
      have hrem' : Output.rem r₁.state = Output.rem r₂.state := by rw [hrem₁, hrem₂, hrem]
      have hcrc' : r₁.state.crc = r₂.state.crc := by rw [hcrc₁, hcrc₂, hcrc, hrem]
      have hsc' : r₁.state.storedCrc = r₂.state.storedCrc := by rw [hsc₁, hsc₂, hsc]
      have hbytes : (p₁ ++ r₁.bytes).toList = (p₂ ++ r₂.bytes).toList := by
        rw [toList_append, toList_append, hp, hb₁, hb₂, hrem]
      have hav : r₁.avail = r₂.avail := by rw [hav₁, hav₂, hrem]
      have hpc : core { par₁ with pc := .blkhdr1 } = core { par₂ with pc := .blkhdr1 } :=
        congrArg (fun m => { m with pc := Decompress.Machine.Pc.blkhdr1 }) hcore
      simp only [hc₁, hc₂, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
      rw [hfin, hcrc', hsc'] at h₁ ⊢
      cases hF : r₂.state.finished
      · exact ⟨rfl, hbytes, ⟨rfl, hcore, hf₁, hf₂, hrem', hcrc', hsc', rfl⟩⟩
      · by_cases hk : (Crc.finalise r₂.state.crc != r₂.state.storedCrc) = true
        · simp [hF, hk] at h₁
        · simp only [hF, hk, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
          rw [hav] at h₁ ⊢
          refine loop_rel fuel ?_ r₂.avail hbytes h₁ h₂
          exact ⟨rfl, hpc, hf₁, hf₂, hrem', hcrc', hsc', rfl⟩
    | parsing =>
      simp only [Decompress.loop] at h₁ h₂ ⊢
      generalize hr₁ : Decompress.Parser.run par₁ = x₁ at h₁ ⊢
      generalize hr₂ : Decompress.Parser.run par₂ = x₂ at h₂ ⊢
      obtain ⟨ret₁, m₁⟩ := x₁
      obtain ⟨ret₂, m₂⟩ := x₂
      obtain ⟨rfl, hc, hg₁, hg₂⟩ := Resume.run_core hcore hf₁ hf₂ hr₁ hr₂
      have hscc : m₁.storedCombinedCRC = m₂.storedCombinedCRC :=
        congrArg (fun m => m.storedCombinedCRC) hc
      cases ret₁ with
      | needInput => exact ⟨rfl, hp, ⟨rfl, hc, hg₁, hg₂, hrem, hcrc, hsc, rfl⟩⟩
      | block o =>
        refine loop_rel fuel ?_ avail hp h₁ h₂
        exact ⟨rfl, hc, hg₁, hg₂, rfl, rfl, rfl, rfl⟩
      | streamEnd =>
        simp only at h₁ h₂ ⊢
        rw [hscc] at h₁ ⊢
        by_cases hk : (cc₁ != m₂.storedCombinedCRC) = true
        · simp [hk] at h₁
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, true_and]
          exact ⟨hp, ⟨rfl, hc, hg₁, hg₂, hrem, hcrc, hsc, rfl⟩⟩
      | dataError => simp at h₁
      | dataErrorMagic => exact ⟨rfl, hp, ⟨rfl, hc, hg₁, hg₂, hrem, hcrc, hsc, rfl⟩⟩
      | memError => exact ⟨rfl, hp, ⟨rfl, hc, hg₁, hg₂, hrem, hcrc, hsc, rfl⟩⟩

/-- What the theorem compares of a call: status, bytes consumed and bytes reported. -/
def view (s : Step) : Status × Nat × List UInt8 := (s.status, s.consumed, s.produced.toList)

/-- `Decompress.stepAt` on a state that is not halted, as the loop on the state with the window
installed, and the state with the window removed. -/
theorem stepAt_eq (st : Decompress.Stage) (hst : ∀ status, st ≠ .halted status)
    (par : Decompress.Machine.State) (out : Decompress.Output.State) (cc : UInt32)
    (buf : ByteArray) (start avail availOut : Nat) (a : Alloc) :
    Decompress.stepAt ⟨st, par, out, cc⟩ buf start avail availOut a =
      let r := Decompress.loop (2 * (min (start + avail) buf.size - start) + 4)
        ⟨st,
          { par with inp := buf, pos := start, inEnd := min (start + avail) buf.size, alloc := a },
          out, cc⟩ availOut ByteArray.empty
      ({ status := r.1, consumed := r.2.1.parser.pos - start, produced := r.2.2,
          allocs := r.2.1.parser.alloc.live },
        ⟨r.2.1.stage,
          { r.2.1.parser with inp := ByteArray.empty, pos := 0, inEnd := 0, alloc := {} },
          r.2.1.out, r.2.1.combinedCrc⟩, r.2.1.parser.alloc) := by
  cases st with
  | halted status => exact absurd rfl (hst status)
  | _ => rfl

/-- What `Decompress.stepAt` makes of two loop results with the same status and bytes and related
states: the same view, related states, allocators that do not fail. -/
theorem finish_rel {L₁ L₂ : Status × Decompress.State × ByteArray} (start : Nat)
    (hs : L₁.1 = L₂.1) (hb : L₁.2.2.toList = L₂.2.2.toList) (hR : Rel L₁.2.1 L₂.2.1) :
    view { status := L₁.1, consumed := L₁.2.1.parser.pos - start, produced := L₁.2.2,
           allocs := L₁.2.1.parser.alloc.live } =
      view { status := L₂.1, consumed := L₂.2.1.parser.pos - start, produced := L₂.2.2,
             allocs := L₂.2.1.parser.alloc.live } ∧
    Rel ⟨L₁.2.1.stage,
        { L₁.2.1.parser with inp := ByteArray.empty, pos := 0, inEnd := 0, alloc := {} },
        L₁.2.1.out, L₁.2.1.combinedCrc⟩
      ⟨L₂.2.1.stage,
        { L₂.2.1.parser with inp := ByteArray.empty, pos := 0, inEnd := 0, alloc := {} },
        L₂.2.1.out, L₂.2.1.combinedCrc⟩ ∧
    L₁.2.1.parser.alloc.failIn = none ∧ L₂.2.1.parser.alloc.failIn = none := by
  have hpos : L₁.2.1.parser.pos = L₂.2.1.parser.pos := congrArg (fun m => m.pos) hR.core
  refine ⟨?_, ⟨hR.stage, ?_, rfl, rfl, hR.rem, hR.crc, hR.storedCrc, hR.combinedCrc⟩, hR.fail₁,
    hR.fail₂⟩
  · simp only [view, hs, hb, hpos]
  · exact congrArg (fun m => { m with inp := ByteArray.empty, pos := 0, inEnd := 0 }) hR.core

/-- `stepAt_rel` for a stage that is not halted. -/
theorem stepAt_rel_live (st : Decompress.Stage) (hst : ∀ status, st ≠ .halted status)
    (par₁ par₂ : Decompress.Machine.State) (out₁ out₂ : Decompress.Output.State) (cc : UInt32)
    (h : Rel ⟨st, par₁, out₁, cc⟩ ⟨st, par₂, out₂, cc⟩)
    (buf : ByteArray) (start avail availOut : Nat) {a₁ a₂ : Alloc}
    (ha₁ : a₁.failIn = none) (ha₂ : a₂.failIn = none)
    (h₁ : (Decompress.stepAt ⟨st, par₁, out₁, cc⟩ buf start avail availOut a₁).1.status ≠
      .dataError)
    (h₂ : (Decompress.stepAt ⟨st, par₂, out₂, cc⟩ buf start avail availOut a₂).1.status ≠
      .dataError) :
    view (Decompress.stepAt ⟨st, par₁, out₁, cc⟩ buf start avail availOut a₁).1 =
      view (Decompress.stepAt ⟨st, par₂, out₂, cc⟩ buf start avail availOut a₂).1 ∧
    Rel (Decompress.stepAt ⟨st, par₁, out₁, cc⟩ buf start avail availOut a₁).2.1
      (Decompress.stepAt ⟨st, par₂, out₂, cc⟩ buf start avail availOut a₂).2.1 ∧
    (Decompress.stepAt ⟨st, par₁, out₁, cc⟩ buf start avail availOut a₁).2.2.failIn = none ∧
    (Decompress.stepAt ⟨st, par₂, out₂, cc⟩ buf start avail availOut a₂).2.2.failIn = none := by
  obtain ⟨-, hcore, -, -, hrem, hcrc, hsc, -⟩ := h
  rw [stepAt_eq st hst] at h₁ h₂
  rw [stepAt_eq st hst, stepAt_eq st hst]
  obtain ⟨hs, hb, hR⟩ := loop_rel (2 * (min (start + avail) buf.size - start) + 4)
    (s₁ := ⟨st,
      { par₁ with inp := buf, pos := start, inEnd := min (start + avail) buf.size, alloc := a₁ },
      out₁, cc⟩)
    (s₂ := ⟨st,
      { par₂ with inp := buf, pos := start, inEnd := min (start + avail) buf.size, alloc := a₂ },
      out₂, cc⟩)
    ⟨rfl, congrArg
      (fun m => { m with inp := buf, pos := start, inEnd := min (start + avail) buf.size }) hcore,
      ha₁, ha₂, hrem, hcrc, hsc, rfl⟩
    availOut (p₁ := ByteArray.empty) rfl h₁ h₂
  exact finish_rel start hs hb hR

/-- A call on related states, with the same window and room and allocators that do not fail,
answers alike and leaves related states and allocators that do not fail, unless one of the two
calls reports `BZ_DATA_ERROR`. -/
theorem stepAt_rel {s₁ s₂ : Decompress.State} (h : Rel s₁ s₂) (buf : ByteArray)
    (start avail availOut : Nat) {a₁ a₂ : Alloc} (ha₁ : a₁.failIn = none)
    (ha₂ : a₂.failIn = none)
    (h₁ : (Decompress.stepAt s₁ buf start avail availOut a₁).1.status ≠ .dataError)
    (h₂ : (Decompress.stepAt s₂ buf start avail availOut a₂).1.status ≠ .dataError) :
    view (Decompress.stepAt s₁ buf start avail availOut a₁).1 =
      view (Decompress.stepAt s₂ buf start avail availOut a₂).1 ∧
    Rel (Decompress.stepAt s₁ buf start avail availOut a₁).2.1
      (Decompress.stepAt s₂ buf start avail availOut a₂).2.1 ∧
    (Decompress.stepAt s₁ buf start avail availOut a₁).2.2.failIn = none ∧
    (Decompress.stepAt s₂ buf start avail availOut a₂).2.2.failIn = none := by
  obtain ⟨st₁, par₁, out₁, cc₁⟩ := s₁
  obtain ⟨st₂, par₂, out₂, cc₂⟩ := s₂
  have hst : st₁ = st₂ := h.stage
  have hcc : cc₁ = cc₂ := h.combinedCrc
  subst hst hcc
  by_cases hh : ∃ status, st₁ = .halted status
  · obtain ⟨status, rfl⟩ := hh
    exact ⟨rfl, h, ha₁, ha₂⟩
  · exact stepAt_rel_live st₁ (fun status e => hh ⟨status, e⟩) par₁ par₂ out₁ out₂ cc₁ h buf
      start avail availOut ha₁ ha₂ h₁ h₂

/-- The steps `Decompress.runFrom` starts with are among those it returns. -/
theorem mem_runFrom (input : ByteArray) {x : Step} :
    ∀ (reqs : List (Nat × Nat)) (s : Decompress.State) (a : Alloc) (pos : Nat)
      (stopped : Option Status) (acc : List Step), x ∈ acc →
      x ∈ Decompress.runFrom input s a pos stopped acc reqs
  | [], _, _, _, _, _, hx => List.mem_cons_of_mem _ hx
  | (_, _) :: rest, s, a, pos, stopped, acc, hx => by
    cases stopped with
    | some status => exact mem_runFrom input rest s a pos _ _ (List.mem_cons_of_mem _ hx)
    | none => exact mem_runFrom input rest _ _ _ _ _ (List.mem_cons_of_mem _ hx)

/-- The calls of `Decompress.runFrom` from related states, with the same position, stop status and
requests, and steps so far viewed alike, are viewed alike, if neither list holds a
`BZ_DATA_ERROR`. -/
theorem runFrom_rel (input : ByteArray) :
    ∀ (reqs : List (Nat × Nat)) {s₁ s₂ : Decompress.State} {a₁ a₂ : Alloc} (pos : Nat)
      (stopped : Option Status) {acc₁ acc₂ : List Step}, Rel s₁ s₂ → a₁.failIn = none →
      a₂.failIn = none → acc₁.map view = acc₂.map view →
      (∀ x ∈ Decompress.runFrom input s₁ a₁ pos stopped acc₁ reqs, x.status ≠ .dataError) →
      (∀ x ∈ Decompress.runFrom input s₂ a₂ pos stopped acc₂ reqs, x.status ≠ .dataError) →
      (Decompress.runFrom input s₁ a₁ pos stopped acc₁ reqs).map view =
        (Decompress.runFrom input s₂ a₂ pos stopped acc₂ reqs).map view
  | [], _, _, _, _, _, _, _, _, _, _, _, hacc, _, _ => by
    simp only [Decompress.runFrom, List.map_cons, hacc]
    rfl
  | (ai, ao) :: rest, s₁, s₂, a₁, a₂, pos, stopped, acc₁, acc₂, h, ha₁, ha₂, hacc, h₁, h₂ => by
    cases stopped with
    | some status =>
      simp only [Decompress.runFrom] at h₁ h₂ ⊢
      exact runFrom_rel input rest pos _ h ha₁ ha₂ (by simp only [List.map_cons, hacc]; rfl) h₁ h₂
    | none =>
      simp only [Decompress.runFrom] at h₁ h₂ ⊢
      have hs := stepAt_rel h input pos (min ai (input.size - pos)) ao ha₁ ha₂
      generalize Decompress.stepAt s₁ input pos (min ai (input.size - pos)) ao a₁ = X₁ at *
      generalize Decompress.stepAt s₂ input pos (min ai (input.size - pos)) ao a₂ = X₂ at *
      obtain ⟨st₁, s₁', a₁'⟩ := X₁
      obtain ⟨st₂, s₂', a₂'⟩ := X₂
      obtain ⟨hv, hR, hf₁, hf₂⟩ := hs (h₁ _ (mem_runFrom _ _ _ _ _ _ _ List.mem_cons_self))
        (h₂ _ (mem_runFrom _ _ _ _ _ _ _ List.mem_cons_self))
      have hv' := hv
      simp only [view, Prod.mk.injEq] at hv'
      obtain ⟨hstat, hcons, -⟩ := hv'
      simp only at h₁ h₂ hR hf₁ hf₂ ⊢
      rw [← hstat, ← hcons] at h₂ ⊢
      exact runFrom_rel input rest _ _ hR hf₁ hf₂ (by simp only [List.map_cons, hacc, hv]) h₁ h₂

/-- Small and fast mode answer every call the same way (status, consumed, output) as long as
neither reports `BZ_DATA_ERROR`. -/
theorem small_agrees : ∀ (input : ByteArray) (requests : List (Nat × Nat)),
    (∀ s ∈ Decompress.run true input requests, s.status ≠ .dataError) →
    (∀ s ∈ Decompress.run false input requests, s.status ≠ .dataError) →
    (Decompress.run true input requests).map (fun s => (s.status, s.consumed, s.produced.toList)) =
      (Decompress.run false input requests).map
        (fun s => (s.status, s.consumed, s.produced.toList)) := by
  intro input requests h₁ h₂
  simp only [Decompress.run, Decompress.init, Alloc.take, List.mem_reverse] at h₁ h₂ ⊢
  rw [List.map_reverse, List.map_reverse]
  exact congrArg List.reverse (runFrom_rel input requests 0 none
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl h₁ h₂)

end Bzip2.Proofs.StreamInvariance.Small

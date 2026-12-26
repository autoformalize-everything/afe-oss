import Bzip2.Proofs.Stdio.Accept.Bits
import Bzip2.Proofs.StreamInvariance.Symbols
import Bzip2.Proofs.StreamInvariance.Resume.Run

/-!
# Stdio proofs: the parser accepts a block's symbols

`Symbols.arm_next` says what a symbol arm leaves when it goes on, and says nothing of one that
stops with an error. Here, when `Symbols.decode` reads the block and `outInit` accepts it
(`Accepts`), no arm stops with an error (`arm_good`): each check the parser makes on the way, a
selector too few (`decompress.c:78-79`), a code too long or outside the table
(`decompress.c:90-101`), a run too long (`decompress.c:396`), a block over its limit
(`decompress.c:410`, `decompress.c:417`, `decompress.c:427`) and the checks at the end of the
block (`decompress.c:497-522`), would make the one-shot decoder fail too. Each arm takes a bit,
so the arms reach the end of the block (`symbols_steps`).
-/

namespace Bzip2.Proofs.Stdio.Accept.Symbols

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Header
  Bzip2.Oracle.Decompress.Symbols Bzip2.Oracle.Decompress.Huffman
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Header
  Bzip2.Proofs.StreamInvariance.Symbols Bzip2.Proofs.StreamInvariance.Symbols.OneShot
  Bzip2.Proofs.StreamInvariance.Symbols.Run Bzip2.Proofs.Huffman.Decode
  Bzip2.Proofs.Stdio.Accept.Bits

/-- The one-shot decoder reads the block's symbols from `r₀`, and `outInit` accepts them. -/
def Accepts (level : Nat) (hdr : Header) (r₀ : BitReader) : Prop :=
  ∃ b r' o, Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ = .ok (b, r') ∧
    outInit hdr b = .ok o

/-- What an arm's outcome is when it has not failed: a next label, or a block. -/
def Good : Except Ret Pc × State → Prop
  | (.ok _, _) => True
  | (.error (.block _), _) => True
  | (.error _, _) => False

section

variable {level : Nat} {hdr : Header} {r₀ : BitReader} (hok : Accepts level hdr r₀)
include hok

/-- A decoding that the one-shot decoder accepts is not an error. -/
theorem no_error {e : Error} (h : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ = .error e) :
    False := by
  obtain ⟨b, r', o, hd, -⟩ := hok
  rw [h] at hd
  cases hd

omit hok in
/-- With the group used up and no selector left, `nextSym` fails (`decompress.c:78-79`). -/
theorem nextSym_exhausted {m : State} (hF : Fixed level hdr m) (r : BitReader)
    (h : m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed) :
    ∃ e, nextSym hdr ⟨r, m.groupsUsed, m.groupPos⟩ = .error e := by
  have hs : hdr.selectors.size ≤ m.groupsUsed := hF.nSel ▸ h.2
  unfold nextSym
  simp only [h.1, beq_self_eq_true, Bool.true_and, ge_iff_le, hs, decide_true, ↓reduceIte]
  exact ⟨_, rfl⟩

omit hok in
/-- `Parser.symHead` and then the label `L` does not fail while a selector is left. -/
theorem head_good {m : State} {L : Pc}
    (h : m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed → False) :
    Good ((Parser.symHead >>= fun _ => pure L).run.run m) := by
  rw [run_bind, symHead_run]
  split_ifs with hh
  · exact h hh
  · trivial

/-- `Parser.finishBlock` accepts the block (`decompress.c:497-523`). -/
theorem finishBlock_good {m : State} {r : BitReader} (hF : Fixed level hdr m)
    (heq : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ = .ok (⟨m.tt, m.unzftab⟩, r)) :
    Good (Parser.finishBlock.run.run m) := by
  obtain ⟨b, r', o, hd, ho⟩ := hok
  rw [heq, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  rw [outInit_eq, ← hF.origPtr] at ho
  unfold Parser.finishBlock
  rw [gets_bind_run]
  simp only
  by_cases hp : m.origPtr ≥ m.tt.size
  · rw [ite_eq_left hp] at ho
    cases ho
  rw [ite_eq_right hp] at ho
  simp only [hp, ↓reduceIte, gets_bind_run]
  rcases hc : Bzip2.Oracle.Decompress.Block.cftab m.unzftab m.tt.size with e | c
  · rw [hc] at ho
    cases ho
  simp only [modifyGet_bind_run, gets_bind_run, stop_run]
  trivial

/-- `Parser.runDigit` (`decompress.c:389-400`) does not fail where the one-shot `runLen` reads
on. -/
theorem runDigit_good {m : State} {r : BitReader} {fuel es0 e : Nat} (hF : Fixed level hdr m)
    (hN : m.N = 2 ^ e)
    (heq : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ =
      runK hdr m.nblockMAX m.tt m.unzftab m.mtf fuel
        (runLen hdr ⟨r, m.groupsUsed, m.groupPos⟩ m.nextSym es0 e)) :
    Good (Parser.runDigit.run.run m) := by
  unfold Parser.runDigit
  rw [test_bind_run]
  by_cases hbig : m.N ≥ 2 * 1024 * 1024
  · have he : 21 ≤ e := by
      by_contra hc
      have : 2 ^ e ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hN] at hbig
      norm_num at this hbig
      omega
    rw [runLen, ite_eq_left he] at heq
    exact (no_error hok heq).elim
  simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte, modify_bind_run]
  apply head_good
  intro h
  rw [runLen] at heq
  split at heq
  · exact no_error hok heq
  obtain ⟨err, he⟩ := nextSym_exhausted hF r h
  rw [he] at heq
  exact no_error hok heq

/-- `Parser.byteSym` (`decompress.c:427-487`) does not fail where the one-shot loop goes on. -/
theorem byteSym_good {m : State} {r : BitReader} {fuel : Nat} (hF : Fixed level hdr m)
    (heob : ¬ (m.nextSym + 1 == hdr.alphaSize) = true) (hrun : ¬ m.nextSym < 2)
    (heq : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ =
      symLoop hdr m.nblockMAX ⟨r, m.groupsUsed, m.groupPos⟩ m.nextSym m.tt m.unzftab m.mtf
        (fuel + 1)) :
    Good (Parser.byteSym.run.run m) := by
  rw [symLoop, ite_eq_right heob, ite_eq_right hrun] at heq
  unfold Parser.byteSym
  rw [gets_bind_run]
  simp only
  by_cases hfull : m.tt.size ≥ m.nblockMAX
  · rw [ite_eq_left hfull] at heq
    exact (no_error hok heq).elim
  rw [ite_eq_right hfull] at heq
  simp only [hfull, ↓reduceIte, modify_bind_run]
  rcases hmv : Parser.moveToFront m.mtf (m.nextSym - 1) with ⟨i, mtf'⟩
  rw [hmv] at heq
  apply head_good
  intro h
  obtain ⟨err, he⟩ := nextSym_exhausted hF r h
  rw [he] at heq
  exact no_error hok heq

/-- The top of the symbol loop (`decompress.c:381-427`) does not fail where the one-shot loop
goes on. -/
theorem topOfLoop_good {m : State} {r : BitReader} {fuel : Nat}
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2) (hF : Fixed level hdr m)
    (hfuel : m.nblockMAX < fuel + m.tt.size)
    (heq : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ =
      symLoop hdr m.nblockMAX ⟨r, m.groupsUsed, m.groupPos⟩ m.nextSym m.tt m.unzftab m.mtf
        fuel) :
    Good (Parser.topOfLoop.run.run m) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by have := hF.ttLe; omega⟩
  unfold Parser.topOfLoop
  rw [gets_bind_run]
  simp only
  have hu := hF.used
  by_cases heob : m.nextSym = m.usedBytes.size + 1
  · simp only [heob, beq_self_eq_true, ↓reduceIte]
    apply finishBlock_good hok hF
    rw [heq, symLoop, ite_eq_left (by simp [halpha, ← hu, heob])]
  have heob' : ¬ (m.nextSym + 1 == hdr.alphaSize) = true := by
    simp only [beq_iff_eq, halpha, ← hu]
    omega
  simp only [beq_iff_eq, heob, ↓reduceIte]
  by_cases hrun : m.nextSym < 2
  · simp only [hrun, ↓reduceIte, modify_bind_run]
    rw [symLoop, ite_eq_right heob', ite_eq_left hrun] at heq
    exact runDigit_good hok (es0 := 0) (e := 0) { hF with } rfl heq
  · simp only [hrun, ↓reduceIte]
    exact byteSym_good hok hF heob' hrun heq

/-- A symbol decoded at the label `L2` does not make the arm fail
(`decompress.c:98-101`, `decompress.c:404-423`). -/
theorem afterSym_good {L2 : Pc} {sym : Nat} {m : State} {r : BitReader} {fuel es e : Nat}
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2) (hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6)
    (hF : Fixed level hdr m)
    (hrun : (L2 = .mtf3 ∨ L2 = .mtf4) →
      m.es + 1 = (es : Int) ∧ 1 ≤ es ∧ m.N = 2 ^ (e + 1) ∧ m.nblockMAX ≤ fuel + m.tt.size)
    (hnot : ¬ (L2 = .mtf3 ∨ L2 = .mtf4) → m.nblockMAX < fuel + m.tt.size)
    (heq : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ = cont hdr L2 m fuel es e sym r) :
    Good ((Parser.afterSym L2 sym).run.run m) := by
  unfold Parser.afterSym
  rw [modify_bind_run]
  by_cases h4 : L2 = .mtf4
  · subst h4
    simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨hes, hes1, hN, hfuel⟩ := hrun (Or.inr rfl)
    rw [cont_run (Or.inr rfl)] at heq
    by_cases hs : sym < 2
    · simp only [hs, ↓reduceIte] at heq ⊢
      exact runDigit_good hok { hF with } hN heq
    simp only [hs, ↓reduceIte] at heq ⊢
    have hes' : (m.es + 1).toNat = es := by rw [hes]; rfl
    rw [run_bind, runEnd_run]
    simp only [hes']
    unfold runK at heq
    simp only [← hF.used] at heq
    split_ifs with hbig
    · rw [ite_eq_left hbig] at heq
      exact (no_error hok heq).elim
    rw [ite_eq_right hbig] at heq
    refine topOfLoop_good hok halpha { hF with ttLe := ?_ } ?_ heq
    · show (Parser.pushRun _ _ _).size ≤ m.nblockMAX
      rw [pushRun_size]
      omega
    · show m.nblockMAX < fuel + (Parser.pushRun _ _ _).size
      rw [pushRun_size]
      omega
  · have h4' : (L2 == .mtf4) = false := by simpa using h4
    simp only [h4', Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ (L2 = .mtf3 ∨ L2 = .mtf4) := by
      rcases hL2 with h | h | h <;> simp_all
    rw [cont_loop hn] at heq
    exact topOfLoop_good hok halpha { hF with } (hnot hn) heq

/-- The loop of `GET_MTF_VAL` does not fail where `decodeSym` goes on
(`decompress.c:90-101`). -/
theorem lookup_good {L2 : Pc} {m : State} {r : BitReader} {fuel es e : Nat}
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2) (hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6)
    (hF : Fixed level hdr m)
    (hrun : (L2 = .mtf3 ∨ L2 = .mtf4) →
      m.es + 1 = (es : Int) ∧ 1 ≤ es ∧ m.N = 2 ^ (e + 1) ∧ m.nblockMAX ≤ fuel + m.tt.size)
    (hnot : ¬ (L2 = .mtf3 ∨ L2 = .mtf4) → m.nblockMAX < fuel + m.tt.size)
    (heq : Bzip2.Oracle.Decompress.Symbols.decode level hdr r₀ =
      bindSym (finish hdr.tables[m.gSel]! m.zn m.zvec r) (cont hdr L2 m fuel es e)) :
    Good ((Parser.lookup L2).run.run m) := by
  unfold Parser.lookup
  rw [gets_bind_run]
  simp only [hF.tables]
  by_cases hz : m.zn > longestCode
  · obtain ⟨d, hd⟩ := extend_big hdr.tables[m.gSel]! m.zn m.zvec r hz
    unfold finish at heq
    rw [hd] at heq
    exact (no_error hok heq).elim
  have hz' : ¬ m.zn > 20 := hz
  simp only [hz, ↓reduceIte]
  by_cases hl : (m.zvec : Int) ≤ (hdr.tables[m.gSel]!).limit[m.zn]!
  · simp only [hl, ↓reduceIte]
    unfold finish at heq
    rw [extend_stop _ _ _ _ hz' hl] at heq
    simp only at heq
    split_ifs with hidx
    · rw [ite_eq_left hidx] at heq
      exact (no_error hok heq).elim
    rw [ite_eq_right hidx] at heq
    exact afterSym_good hok halpha hL2 hF hrun hnot heq
  · simp only [hl, ↓reduceIte, modify_bind_run, pure_run]
    trivial

/-- The arm reading a symbol's first `zn` bits (`decompress.c:89`) does not fail. -/
theorem symBits_good {L1 L2 : Pc} {m : State} {r : BitReader} {fuel es e : Nat}
    (hpair : (L1 = .mtf1 ∧ L2 = .mtf2) ∨ (L1 = .mtf3 ∧ L2 = .mtf4) ∨ (L1 = .mtf5 ∧ L2 = .mtf6))
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hmin : ∀ i : Nat, (hdr.tables[i]!).minLen ≤ 20)
    (hA : At level hdr r₀ L1 m r fuel es e) :
    Good ((Parser.symBits L1 L2).run.run m) := by
  have hfirst : L1 = .mtf1 ∨ L1 = .mtf3 ∨ L1 = .mtf5 := by
    rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hzn := hA.zn hfirst
  have heq := hA.eq
  rw [symPart_first hfirst, decodeSym_eq, ← hzn] at heq
  rcases hrb : r.readBits m.zn with err | ⟨v, r₁⟩
  · rw [hrb] at heq
    exact (no_error hok heq).elim
  rw [hrb] at heq
  unfold Parser.symBits
  rw [gets_bind_run]
  obtain ⟨bb, bl, p, hg, -⟩ :=
    getBits_reads L1 (n := m.zn) (by rw [hzn]; have := hmin m.gSel; omega) hA.reads hrb
  rw [run_bind, hg]
  simp only [modify_bind_run]
  have hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6 := by
    rcases hpair with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hrun : (L1 = .mtf3 ∨ L1 = .mtf4) ↔ (L2 = .mtf3 ∨ L2 = .mtf4) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine lookup_good hok (r := r₁) (fuel := fuel) (es := es) (e := e) halpha hL2
    { hA.fixed with } (fun h => hA.inRun (hrun.2 h))
    (fun h => hA.notRun (fun h' => h (hrun.1 h'))) ?_
  rw [heq]
  by_cases hr : L1 = .mtf3 ∨ L1 = .mtf4
  · rw [cont_run hr, cont_run (hrun.1 hr)]
  · rw [cont_loop hr, cont_loop (fun h => hr (hrun.2 h))]

/-- The arm reading one more bit of a symbol (`decompress.c:95-96`) does not fail. -/
theorem symBit_good {L2 : Pc} {m : State} {r : BitReader} {fuel es e : Nat}
    (hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6)
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hA : At level hdr r₀ L2 m r fuel es e) : Good ((Parser.symBit L2).run.run m) := by
  have hfirst : ¬ (L2 = .mtf1 ∨ L2 = .mtf3 ∨ L2 = .mtf5) := by
    rcases hL2 with h | h | h <;> simp [h]
  have heq := hA.eq
  rw [symPart_more hfirst, symFrom] at heq
  rcases hb : r.readBit with err | ⟨b, r₁⟩
  · rw [hb] at heq
    exact (no_error hok heq).elim
  rw [hb] at heq
  unfold Parser.symBit
  obtain ⟨bb, bl, p, hg, -⟩ :=
    getBits_reads L2 (n := 1) (by omega) hA.reads (readBits_of_readBit hb)
  rw [run_bind, hg]
  simp only [modify_bind_run]
  refine lookup_good hok (r := r₁) (fuel := fuel) (es := es) (e := e) halpha hL2
    { hA.fixed with } hA.inRun hA.notRun ?_
  rw [heq]
  have hz : ((m.zvec * 2 + (if b then 1 else 0 : UInt32).toNat : Nat) : Int) =
      (m.zvec : Int) * 2 + if b then 1 else 0 := by
    cases b <;> simp
  simp only [hz]
  by_cases hr : L2 = .mtf3 ∨ L2 = .mtf4
  · rw [cont_run hr, cont_run hr]
  · rw [cont_loop hr, cont_loop hr]

/-- No symbol arm fails from where `Inv` holds. -/
theorem arm_good {pc : Pc} {m : State} (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hmin : ∀ i : Nat, (hdr.tables[i]!).minLen ≤ 20) (hI : Inv level hdr r₀ pc m) :
    Good ((Parser.arm pc).run.run m) := by
  obtain ⟨r, fuel, es, e, hA⟩ := hI
  rcases hA.isSym with h | h | h | h | h | h <;> subst h
  · exact symBits_good hok (Or.inl ⟨rfl, rfl⟩) halpha hmin hA
  · exact symBit_good hok (Or.inl rfl) halpha hA
  · exact symBits_good hok (Or.inr (Or.inl ⟨rfl, rfl⟩)) halpha hmin hA
  · exact symBit_good hok (Or.inr (Or.inl rfl)) halpha hA
  · exact symBits_good hok (Or.inr (Or.inr ⟨rfl, rfl⟩)) halpha hmin hA
  · exact symBit_good hok (Or.inr (Or.inr rfl)) halpha hA

/-- From where `Inv` holds, the arms reach one that ends the call with the block. -/
theorem symbols_run (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hmin : ∀ i : Nat, (hdr.tables[i]!).minLen ≤ 20) :
    ∀ (n : Nat) (pc : Pc) (m : State), Bzip2.Proofs.StreamInvariance.Resume.Read.bits m ≤ n →
      Bzip2.Proofs.StreamInvariance.Resume.Ok.ParserOk m pc → Inv level hdr r₀ pc m →
      ∃ pc₁ m₁ o m₂, Steps pc m pc₁ m₁ ∧ Halts pc₁ m₁ (.block o) m₂ := by
  intro n
  induction n with
  | zero =>
    intro pc m hn hP hI
    have hg := arm_good hok halpha hmin hI
    rcases ha : (Parser.arm pc).run.run m with ⟨e | next, m₁⟩
    · rw [ha] at hg
      cases e <;> try exact hg.elim
      exact ⟨pc, m, _, m₁, .refl _ _, ha⟩
    · have := (Bzip2.Proofs.StreamInvariance.Resume.Run.arm_step hP ha).2
      omega
  | succ n ih =>
    intro pc m hn hP hI
    have hg := arm_good hok halpha hmin hI
    have hx := arm_next halpha hmin hI
    rcases ha : (Parser.arm pc).run.run m with ⟨e | next, m₁⟩
    · rw [ha] at hg
      cases e <;> try exact hg.elim
      exact ⟨pc, m, _, m₁, .refl _ _, ha⟩
    · rw [ha] at hx
      obtain ⟨hP', hb⟩ := Bzip2.Proofs.StreamInvariance.Resume.Run.arm_step hP ha
      obtain ⟨pc₁, m₂, o, m₃, hs, hh⟩ := ih next m₁ (by omega) hP' hx
      exact ⟨pc₁, m₂, o, m₃, .head ha hs, hh⟩

end

/-- The arms from the first symbol of a block that the one-shot decoder accepts reach the end of
the block (`decompress.c:354-584`). -/
theorem symbols_steps {level : Nat} {hdr : Header} {r : BitReader} {m : State}
    (hS : SymStart level hdr r m) (hok : Accepts level hdr r)
    (hP : Bzip2.Proofs.StreamInvariance.Resume.Ok.ParserOk m .mtf1) :
    ∃ pc₁ m₁ o m₂, Steps .mtf1 m pc₁ m₁ ∧ Halts pc₁ m₁ (.block o) m₂ :=
  symbols_run hok hS.alpha (minLen_le hS.minLen) _ _ _ (le_refl _) hP (inv_start hS)

end Bzip2.Proofs.Stdio.Accept.Symbols

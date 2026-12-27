import fn.BZ2_decompress.SymbolsBase

/-!
# The state inside the symbol loop

The six labels `mtf1` to `mtf6` share what `Rep` and `InvCommon` say, but for the run being read
and the code being read. `Mid L g x s m` is that common part, at any block of the loop.
`End E L g K s r l m` is what every stretch of the loop proves: from the block `l`, within `K`
blocks, the run is where `Post` says for the Oracle's result `r`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Decompress.Huffman (Tables)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-- `InvCommon`'s clauses at the labels of the symbols. -/
structure SymC (s : PState) : Prop where
  pos_le : s.pos ≤ s.inEnd
  inEnd_le : s.inEnd ≤ s.inp.size
  avail : s.inEnd - s.pos < 2 ^ 32
  bsLive : s.bsLive < 32
  inUse16_size : s.inUse16.size = 16
  level : 1 ≤ s.blockSize100k ∧ s.blockSize100k ≤ 9
  arrays : s.hasTt = !s.small ∧ s.hasLl16 = s.small ∧ s.hasLl4 = s.small
  origPtr : s.origPtr ≤ 10 + 100000 * s.blockSize100k
  used : 1 ≤ s.usedBytes.size ∧ s.usedBytes.size ≤ 256 ∧ Increasing s.usedBytes
  nGroups : 2 ≤ s.nGroups ∧ s.nGroups ≤ 6
  nSelectors : 1 ≤ s.nSelectors ∧ s.nSelectors ≤ 18002
  selector : s.selector.size = s.nSelectors ∧ ∀ k < s.selector.size, s.selector[k]! < s.nGroups
  symbols : SymInv s

/-- `Body`'s clauses at the labels of the symbols. -/
structure SymBody (L : Layout) (x : Locals) (s : PState) (m : Mem) : Prop where
  level : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 s.blockSize100k))
  blockCrc : At m L.db (L.d + 3176) (encode 32 s.storedBlockCRC.toBitVec)
  randomised : At m L.db (L.d + 20) [boolByte s.blockRandomised]
  origPtr : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 s.origPtr))
  seqToUnseq : ∀ k < s.usedBytes.size, At m L.db (L.d + 3468 + k) [.val s.usedBytes[k]!.toBitVec]
  nSelectors : x.nSelectors = BitVec.ofNat 32 s.nSelectors
  selector : ∀ k < s.selector.size,
    At m L.db (L.d + 7884 + k) [.val (BitVec.ofNat 8 s.selector[k]!)]
  symbols : Symbols L x s m

/-- The state at a block of the symbol loop. -/
structure Mid (L : Layout) (g : Ghost) (x : Locals) (s : PState) (m : Mem) : Prop where
  core : Core L g s m
  reader : Reader L g s m
  body : SymBody L x s m
  inv : SymC s
  state : At m L.db (L.d + 8) (encode 32 (pcCode s.pc))

theorem Mid.failed {L g x s m} (h : Mid L g x s m) : Failed L s m := h.core.failed h.state

/-- The label is one of the six of the symbols. -/
def IsSym (pc : Pc) : Prop := 26 ≤ idx pc ∧ idx pc ≤ 31

theorem SymC.of_inv {pc s} (hi : InvCommon pc s) (hp : IsSym pc) : SymC s := by
  obtain ⟨p1, p2⟩ := hp
  exact ⟨hi.pos_le, hi.inEnd_le, hi.avail, hi.bsLive, hi.inUse16_size, hi.level (by omega),
    hi.arrays (by omega), hi.origPtr (by omega) (by omega), hi.used (by omega) (by omega),
    hi.nGroups (by omega) (by omega), hi.nSelectors (by omega) (by omega),
    hi.selector (by omega) (by omega), hi.symbols (by omega) (by omega)⟩

theorem Mid.of_rep {L g pc x s m} (h : Rep L g pc x s m) (hi : InvCommon pc s) (hp : IsSym pc)
    (st : At m L.db (L.d + 8) (encode 32 (pcCode s.pc))) : Mid L g x s m := by
  have c := SymC.of_inv hi hp
  obtain ⟨p1, p2⟩ := hp
  have hb := h.body
  refine ⟨h.core, h.reader, ⟨hb.level (by omega), hb.blockCrc (by omega) (by omega),
    hb.randomised (by omega) (by omega), hb.origPtr (by omega) (by omega),
    hb.seqToUnseq (by omega) (by omega), hb.nSelectors (by omega) (by omega),
    hb.selector (by omega) (by omega), hb.symbols (by omega) (by omega)⟩, c, st⟩

/-- `Rep` at a label of the symbols. -/
theorem Mid.rep {L g x s m} (h : Mid L g x s m) (q : Pc) (hq : IsSym q)
    (hrun : idx q = 28 ∨ idx q = 29 → x.es = BitVec.ofInt 32 s.es ∧ x.N = BitVec.ofNat 32 s.N)
    (hzv : idx q = 27 ∨ idx q = 29 ∨ idx q = 31 → x.zvec = BitVec.ofNat 32 s.zvec) :
    Rep L g q x s m := by
  obtain ⟨p1, p2⟩ := hq
  have b := h.body
  refine ⟨h.core, h.reader, ?_⟩
  exact
    { allocator := fun a => absurd a (by omega),
      level := fun _ => b.level, blockCrc := fun _ _ => b.blockCrc,
      randomised := fun _ _ => b.randomised, origPtr := fun _ _ => b.origPtr,
      combinedCrc := fun a => absurd a (by omega),
      map1 := fun a => absurd a (by omega), map2 := fun a => absurd a (by omega),
      seqToUnseq := fun _ _ => b.seqToUnseq, nInUse := fun _ a => absurd a (by omega),
      nGroups := fun _ a => absurd a (by omega), nSelectors := fun _ _ => b.nSelectors,
      selectorMtf := fun a => absurd a (by omega), selector := fun _ _ => b.selector,
      coding := fun _ a => absurd a (by omega), row := fun _ a => absurd a (by omega),
      symbols := fun _ _ => b.symbols, run := hrun, zvec := hzv }

theorem SymC.invCommon {s} (h : SymC s) (q : Pc) (hq : IsSym q)
    (hrun : idx q = 28 ∨ idx q = 29 →
      (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N) :
    InvCommon q s := by
  obtain ⟨p1, p2⟩ := hq
  exact
    { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
      inUse16_size := h.inUse16_size, level := fun _ => h.level,
      noArrays := fun a => absurd a (by omega), arrays := fun _ => h.arrays,
      origPtrRead := fun _ a => absurd a (by omega), origPtr := fun _ _ => h.origPtr,
      map1 := fun a => absurd a (by omega), map2 := fun a => absurd a (by omega),
      used := fun _ _ => h.used, nGroups := fun _ _ => h.nGroups,
      nSelectorsRead := fun a => absurd a (by omega), nSelectors := fun _ _ => h.nSelectors,
      selectorMtf := fun a => absurd a (by omega), selector := fun _ _ => h.selector,
      coding := fun _ a => absurd a (by omega), row := fun _ a => absurd a (by omega),
      symbols := fun _ _ => h.symbols, run := hrun }

/-! ## The group in use -/

theorem SymC.gSel_lt {s} (h : SymC s) : s.gSel < s.nGroups := by
  have h1 := h.selector
  have h2 := h.symbols.groupsUsed_pos
  have h3 := h.symbols.groupsUsed_le
  have h4 := h.nSelectors
  rw [h.symbols.gSel]
  exact h1.2 _ (by omega)

theorem SymC.table {s} (h : SymC s) : TableOk s.tables[s.gSel]! (s.usedBytes.size + 2) :=
  h.symbols.tables_ok _ h.gSel_lt

/-! ## Where a stretch of the loop ends -/

/-- From `l`, at most `K` blocks, to where `Post` says for `r`, having written only `Own`. -/
def End (E : Env) (L : Layout) (g : Ghost) (K : Nat) (s : PState)
    (r : Except Ret Next × PState) (l : Label) (m : Mem) : Prop :=
  ∃ l' m', Steps E K l m l' m' ∧ Frame (Own L s) m m' ∧ Post .mtf1 L g r.1 r.2 l' m'

/-- Steps before an `End`. `s'` has the same block arrays as `s`, so the same `Own`. -/
theorem End.prepend {E L g a b s s' r l m l' m'} (h1 : Steps E a l m l' m')
    (F : Frame (Own L s) m m') (e : Own L s' = Own L s) (h2 : End E L g b s' r l' m') :
    End E L g (a + b) s r l m := by
  obtain ⟨l'', m'', h, F', p⟩ := h2
  rw [e] at F'
  exact ⟨l'', m'', h1.trans h, F.trans F', p⟩

theorem End.pre {E L g a b s r l m l'} (h1 : Steps E a l m l' m) (h2 : End E L g b s r l' m) :
    End E L g (a + b) s r l m :=
  End.prepend h1 (Frame.refl _ _) rfl h2

theorem End.mono {E L g a b s r l m} (h : End E L g a s r l m) (le : a ≤ b) :
    End E L g b s r l m := by
  obtain ⟨l', m', h, F, p⟩ := h
  exact ⟨l', m', h.mono le, F, p⟩

/-- An error return: the run is at the common exit. -/
theorem End.error {E L g K s s' l m x'} (h : Steps E K l m (exitBlock L x' (retCode .dataError)) m)
    (f : Failed L s' m) :
    End E L g K s (.error .dataError, s') l m :=
  ⟨_, _, h, Frame.refl _ _, x', rfl, f⟩

/-- The run goes on at a label of the symbols. -/
theorem post_label {L g x s m} (next : Pc) (l : Label) (hl : l = labelBlock L x next)
    (hi : Inv next s) (hr : Rep L g next x s m) :
    Post .mtf1 L g (.ok (.label next)) s l m :=
  ⟨g, x, rfl, rfl, rfl, rfl, hl, hi, hr⟩

/-- The labels of the symbols are not `blkhdr6`, so they have the same `Post`. -/
theorem post_of_sym {pc L g r s l m} (hp : IsSym pc) (h : Post .mtf1 L g r s l m) :
    Post pc L g r s l m := by
  have e1 : pc ≠ .blkhdr6 := by
    rintro rfl
    exact absurd hp.1 (by decide)
  have e2 : (Pc.mtf1 = .blkhdr6) = False := by simp
  unfold Post at h ⊢
  simp only [e1, e2, ↓reduceIte] at h ⊢
  exact h

theorem armPost_of_sym {E pc L g s m r s' l m'} (hp : IsSym pc) (F : Frame (Own L s) m m')
    (h : Post .mtf1 L g r s' l m') : ArmPost E pc L g s m r s' l m' := by
  have e : pc ≠ .magic4 := by
    rintro rfl
    exact absurd hp.1 (by decide)
  unfold ArmPost
  split
  · exact absurd rfl e
  · exact ⟨F, post_of_sym hp h⟩

/-! ## Small facts on the Oracle's monad -/

theorem run_gets_bind {α β : Type} (f : PState → α) (k : α → OM β) (s : PState) :
    (Machine.gets f >>= k).run.run s = (k (f s)).run.run s := rfl

theorem run_modify_bind {β : Type} (f : PState → PState) (k : Unit → OM β) (s : PState) :
    ((modify f : OM Unit) >>= k).run.run s = (k ()).run.run (f s) := rfl

theorem run_stop_bind {α β : Type} (r : Ret) (k : α → OM β) (s : PState) :
    ((Machine.stop r : OM α) >>= k).run.run s = (.error r, s) := rfl

theorem run_stop {α : Type} (r : Ret) (s : PState) :
    (Machine.stop r : OM α).run.run s = (.error r, s) := rfl

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress

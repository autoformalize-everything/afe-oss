import fn.BZ2_decompress.SymbolsAppend
import fn.BZ2_decompress.SymbolsHead

/-!
# One byte of the move-to-front list

From `bb3152`: the bound on `nblock`, the move-to-front (`mtf_move`), the byte counted and
stored (`store_byte`), and the head of the next symbol (`decompress.c:424-491`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-- The state after a byte, before the head of the next symbol. -/
def byteS (s : PState) : PState :=
  let r := moveToFront s.mtf (s.nextSym - 1)
  let uc := s.usedBytes[r.1.toNat]!
  { s with
    mtf := r.2, unzftab := s.unzftab.modify uc.toNat (· + 1), tt := s.tt.push uc.toUInt32 }

theorem run_byte_full {s : PState} (h : s.nblockMAX ≤ s.tt.size) :
    (Next.label <$> byteSym : OM Next).run.run s = (.error .dataError, s) := by
  unfold byteSym
  simp only [map_bind]
  rw [run_gets_bind]
  rw [if_pos (show s.tt.size ≥ s.nblockMAX from h)]
  rfl

theorem run_byte {s : PState} (h : s.tt.size < s.nblockMAX) :
    (Next.label <$> byteSym : OM Next).run.run s =
      (symHead >>= fun _ => (pure (Next.label .mtf5) : OM Next)).run.run (byteS s) := by
  unfold byteSym
  simp only [map_bind]
  rw [run_gets_bind]
  rw [if_neg (show ¬ s.tt.size ≥ s.nblockMAX by omega)]
  simp only [map_bind, map_pure]
  rfl

theorem toUInt32_toNat (c : UInt8) : c.toNat.toUInt32 = c.toUInt32 := by
  apply UInt32.toNat_inj.mp
  have := c.toNat_lt
  rw [UInt8.toNat_toUInt32]
  show (UInt32.ofNat c.toNat).toNat = c.toNat
  rw [UInt32.toNat_ofNat']
  omega

theorem unzAdd_zero (a : Array UInt32) (u : Nat) : unzAdd a u 0 = a := by
  apply Array.ext
  · simp [unzAdd]
  · intro i h1 h2
    simp [unzAdd, Array.getElem_modify]

theorem mtfW_app (L : Layout) (s : PState) : ∀ b k, MtfW L b k → AppW L s b k := by
  rintro b k (⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩)
  · exact Or.inr (Or.inl ⟨c0, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨c0, by omega, by omega⟩)

/-- The invariant across the move-to-front. -/
theorem Mid.move {L g x s m m'} (h : Mid L g x s m) {mtf : ByteArray} {base : Nat → Nat}
    (F : Frame (MtfW L) m m') (mm : MtfMem L m' mtf base) (ms : mtf.size = 256)
    (onto : ∀ v < 256, ∃ k < 256, (mtf.get! k).toNat = v)
    (used : ∀ k < s.usedBytes.size, (mtf.get! k).toNat < s.usedBytes.size) :
    Mid L g x { s with mtf } m' := by
  have nb : x.nblock = n32 s.tt.size := h.body.symbols.nblock
  have disj : ∀ o n, (L.d + 68 ≤ o ∧ o + n ≤ L.d + 1092) →
      ∀ b k, b = L.db → o ≤ k → k < o + n → ¬ MtfW L b k := by
    rintro o n w b k _ k1 k2 (⟨_, c1, c2⟩ | ⟨_, c1, c2⟩) <;> omega
  have ap := h.arr.apart
  unfold Disj at ap
  have A := Mid.append h (u := 0) (n := 0) x.es mtf (by omega)
    (by have := h.inv.symbols.nblock_le; omega) ms onto used (F.mono (mtfW_app L s))
    (fun k hk => by
      rw [unzAdd_zero]
      refine F.at_ (h.body.symbols.unzftab k hk) fun j j1 j2 c => ?_
      rw [enc32_length] at j2
      exact disj (L.d + 68 + 4 * k) 4 (by omega) _ j rfl j1 j2 c)
    ⟨base, mm⟩ (fun j hj => absurd hj (by omega))
    (fun j hj bs len a => by
      refine F.at_ a fun k k1 k2 c => ?_
      have le : s.tt.size ≤ cap s := by
        have a1 := h.inv.symbols.nblock_le
        have a2 := h.inv.symbols.nblockMAX
        unfold cap
        omega
      rcases c with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
      all_goals
        cases sm : s.small <;> rw [sm] at len k1 k2 ap <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at len k1 k2 ap <;> omega)
  rw [unzAdd_zero, Nat.add_zero, ← nb] at A
  exact A

/-- The invariant across a count in `unzftab` and then the entries' writes. -/
theorem Mid.write {L g x s m} (h : Mid L g x s m) {u n : Nat} (es : Bits 32) (hu : u < 256)
    (hn : s.tt.size + n ≤ s.nblockMAX) {m1 m2 : Mem}
    (hm1 : m1 = putUnz L m u (s.unzftab[u]! + n.toUInt32).toBitVec)
    (F2 : Frame (ArrW L s.small (cap s)) m1 m2)
    (new : NewEntries L m2 s.small s.tt.size n u)
    (old : ∀ j < s.tt.size, ∀ bs : List Byte, bs.length = (if s.small then 2 else 4) →
      At m1 L.tb (L.t + (if s.small then 2 else 4) * j) bs →
      At m2 L.tb (L.t + (if s.small then 2 else 4) * j) bs) :
    Mid L g { x with es := es, nblock := n32 (s.tt.size + n) }
      { s with unzftab := unzAdd s.unzftab u n, tt := pushRun s.tt u.toUInt32 n } m2 := by
  have j := h.inv.symbols
  have ap := h.arr.apart
  unfold Disj at ap
  have le := SymInv.cap_le j h.inv.level.2
  have nle := j.nblock_le
  have cle : cap s ≤ 900000 := by
    unfold cap
    have := h.inv.level.2
    omega
  have capeq : s.nblockMAX = cap s := j.nblockMAX
  have F1 : Frame (AppW L s) m m1 := by
    rw [hm1]
    exact putUnz_frame L s m u _ hu
  have F : Frame (AppW L s) m m2 := F1.trans (F2.mono fun b k c => Or.inr (Or.inr c))
  /- What the entries' writes leave in the `DState`. -/
  have keepE : ∀ o bs, At m1 L.db o bs → L.d ≤ o → o + bs.length ≤ L.d + 64144 →
      At m2 L.db o bs := by
    intro o bs a o1 o2
    refine F2.at_ a fun k k1 k2 c => ?_
    obtain ⟨c0, c1, c2⟩ := c
    revert ap c1 c2
    cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro ap c1 c2 <;> omega
  have m1D : ∀ o bs, At m L.db o bs → o + bs.length ≤ L.d + 68 ∨ L.d + 1092 ≤ o →
      At m1 L.db o bs := by
    intro o bs a w
    rw [hm1]
    refine a.put ?_
    rw [enc32_length]
    unfold Disj
    omega
  obtain ⟨base, mm⟩ := h.body.symbols.mtf
  have A := Mid.append h (u := u) (n := n) es s.mtf hu hn j.mtf_size j.mtf_onto
    j.mtf_used F (m' := m2) ?unz ?mm new ?old
  case unz =>
    intro k hk
    have len := enc32_length (unzAdd s.unzftab u n)[k]!.toBitVec
    refine keepE _ _ ?_ (by omega) (by omega)
    have ek : k < s.unzftab.size := by rw [j.unzftab_size]; exact hk
    have v : (unzAdd s.unzftab u n)[k]! =
        if u = k then s.unzftab[k]! + n.toUInt32 else s.unzftab[k]! :=
      modify_get _ _ _ _ ek
    rw [v]
    by_cases c : u = k
    · rw [if_pos c, hm1, ← c]
      exact at_put (h.arr.D.sub (o' := L.d + 68 + 4 * u) (n' := 4) (by omega) (by omega))
        (by rw [enc32_length])
    · rw [if_neg c, hm1]
      refine (h.body.symbols.unzftab k hk).put ?_
      rw [enc32_length, enc32_length]
      unfold Disj
      omega
  case mm =>
    refine ⟨base, ?_⟩
    have bl : ∀ i < 16, base i + 16 ≤ 4096 := fun i hi => (mtf_segs mm).lt hi
    exact
      { base_at := fun i hi => keepE _ _ (m1D _ _ (mm.base_at i hi) (by omega)) (by omega)
          (by rw [enc32_length]; omega),
        pos := mm.pos, apart := mm.apart, le := mm.le,
        entries := fun k hk => by
          have := bl (k / 16) (by omega)
          exact keepE _ _ (m1D _ _ (mm.entries k hk) (by omega)) (by omega)
            (by simp only [List.length_singleton]; omega) }
  case old =>
    intro i hi bs len a
    refine old i hi bs len ?_
    rw [hm1]
    refine a.put ?_
    rw [enc32_length]
    unfold Disj
    revert ap len
    cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro ap len <;> omega
  exact A

/-- `s` with a byte `u` appended. -/
abbrev putByte (L : Layout) (s : PState) (m : Mem) (u : Nat) : Mem :=
  putBytes (putUnz L m u (s.unzftab[u]! + 1).toBitVec)
    L.tb (L.t + (if s.small then 2 else 4) * s.tt.size) (entry s.small u)

theorem putByte_frame {L g x s m} (h : Mid L g x s m) {u : Nat} (hu : u < 256)
    (hnb : s.tt.size < cap s) : Frame (AppW L s) m (putByte L s m u) := by
  refine (putUnz_frame L s m u _ hu).put fun k k1 k2 => ?_
  rw [entry_length] at k2
  refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩) <;> revert k1 k2 <;> cases s.small <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> intro k1 k2 <;> omega

/-- The invariant across the byte's writes. -/
theorem Mid.push {L g x s m} (h : Mid L g x s m) {u : Nat} (hu : u < 256)
    (hnb : s.tt.size < s.nblockMAX) (hcap : s.tt.size < cap s) :
    Mid L g { x with nblock := n32 (s.tt.size + 1) }
      { s with
        unzftab := unzAdd s.unzftab u 1, tt := pushRun s.tt u.toUInt32 1 }
      (putByte L s m u) := by
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = putUnz L m u (s.unzftab[u]! + 1).toBitVec := ⟨_, rfl⟩
  have e : putByte L s m u =
      putBytes m1 L.tb (L.t + (if s.small then 2 else 4) * s.tt.size) (entry s.small u) := by
    rw [hm1]
  have reg : Reg m1 L.tb L.t ((if s.small then 2 else 4) * cap s) := by
    rw [hm1]
    exact h.arr.reg.put
  refine Mid.write h x.es hu (by omega) hm1 ?_ ?_ ?_
  · rw [e]
    exact entry_frame L m1 s.small (cap s) u s.tt.size hcap
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [Nat.add_zero, e]
    refine at_put (reg.sub (o' := L.t + (if s.small then 2 else 4) * s.tt.size)
      (n' := (entry s.small u).length) (by omega) ?_) (le_refl _)
    rw [entry_length]
    cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro i hi bs len a
    rw [e]
    refine a.put ?_
    rw [entry_length]
    unfold Disj
    revert len
    cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro len <;> omega

/-- **One byte**, from `bb3152`. -/
theorem byte_end {E L g x s m} (h : Mid L g x s m) (hsym : x.nextSym = n32 s.nextSym)
    (lo : 2 ≤ s.nextSym) (hi : s.nextSym ≤ s.usedBytes.size) :
    End E L g 709 s ((Next.label <$> byteSym : OM Next).run.run s) (b3152 L x) m := by
  have j := h.inv.symbols
  have y := h.body.symbols
  have l9 := h.inv.level.2
  have cap900 := SymInv.cap_le j l9
  have nle := j.nblock_le
  have max : x.nblockMAX = n32 s.nblockMAX := y.nblockMAX
  have nbv : x.nblock = n32 s.tt.size := y.nblock
  have test : Bits.sle x.nblockMAX x.nblock = Bits.ofBool (decide (s.nblockMAX ≤ s.tt.size)) := by
    rw [max, nbv, sle_n32 _ _ (by omega) (by omega)]
  by_cases full : s.nblockMAX ≤ s.tt.size
  · rw [run_byte_full full]
    refine (End.error (x' := x) (?_ : Steps E 1 _ m _ m) h.failed).mono (by omega)
    refine Steps.one ?_
    unfold b3152; dsimp only [step, step1]; unfold bb3152
    simp only [run_bind, test, decide_eq_true full, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
    rfl
  have nb : s.tt.size < s.nblockMAX := by omega
  have hcap : s.tt.size < cap s := by
    have := j.nblockMAX
    unfold cap
    omega
  have s1 : Steps E 1 (b3152 L x) m (b3155 L x) m := by
    refine Steps.one ?_
    unfold b3152; dsimp only [step, step1]; unfold bb3152
    simp only [run_bind, test, decide_eq_false full, Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure, ok_bind]
    rfl
  obtain ⟨nn, hnn⟩ : ∃ nn, nn = s.nextSym - 1 := ⟨_, rfl⟩
  have used := h.inv.used
  have nnlt : nn < s.usedBytes.size := by omega
  have n256 : nn < 256 := by omega
  obtain ⟨base, mm⟩ := y.mtf
  have ms := j.mtf_size
  obtain ⟨m1, base', s2, F1, mm1⟩ := mtf_move (E := E) (x := x) h.ds ms mm n256
    (show x.nextSym = n32 (nn + 1) by rw [hsym]; congr 1; congr 1; omega)
  have c1 : (s.mtf.get! nn).toNat < s.usedBytes.size := j.mtf_used nn nnlt
  have size' := moveToFront_size s.mtf nn
  have M1 := h.move F1 mm1 (size'.trans ms) (mtf_onto' ms n256 j.mtf_onto)
    (mtf_used' ms nnlt used.2.1 j.mtf_used)
  obtain ⟨u, hu⟩ : ∃ u, u = s.usedBytes[(s.mtf.get! nn).toNat]!.toNat := ⟨_, rfl⟩
  have u256 : u < 256 := by
    rw [hu]
    exact UInt8.toNat_lt _
  have s3 : Steps E 2 (b3333 L x (Bits.ofBitVec (ent s.mtf nn))) m1 (b3366 L x)
      (putByte L { s with mtf := (moveToFront s.mtf nn).2 } m1 u) := by
    have := store_byte (E := E) M1 (s.mtf.get! nn) c1 hcap
    rw [show ({ s with mtf := (moveToFront s.mtf nn).2 } : PState).usedBytes = s.usedBytes
      from rfl, ← hu] at this
    exact this
  have M2 := M1.push u256 nb hcap
  have F2 := putByte_frame M1 u256 hcap
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = putByte L { s with mtf := (moveToFront s.mtf nn).2 } m1 u :=
    ⟨_, rfl⟩
  rw [← hm2] at s3 M2 F2
  have es : byteS s =
      { s with
        mtf := (moveToFront s.mtf nn).2, unzftab := unzAdd s.unzftab u 1,
        tt := pushRun s.tt u.toUInt32 1 } := by
    subst hu hnn
    unfold byteS
    simp only [moveToFront_fst, toUInt32_toNat]
    rfl
  have F : Frame (Own L s) m m2 :=
    (F1.mono fun b k c => appW_own h b k (mtfW_app L s b k c)).trans
      (F2.mono fun b k c => appW_own M1 b k c)
  rw [run_byte nb, es]
  refine End.prepend ((s1.trans s2).trans s3) F (s := s) rfl (?_ : End E L g 4 _ _ _ m2)
  have gp : x.groupPos = n32 s.groupPos := y.groupPos
  have gn : x.groupNo = n32 (s.groupsUsed - 1) := y.groupNo
  have nS : x.nSelectors = n32 s.nSelectors := h.body.nSelectors
  have ns := h.inv.nSelectors
  have pos := j.groupsUsed_pos
  have gle := j.groupsUsed_le
  refine head_end .mtf5 (Or.inr rfl) M2 (fun a => absurd a (by decide)) ?_ ?_ ?_
  · intro a b
    exact (head5_more (E := E) (m := m2) nbv gp (by omega) a b).mono (by omega)
  · intro a b
    change s.nSelectors ≤ s.groupsUsed at b
    obtain ⟨x', st⟩ := head5_err (E := E) (L := L) (x := x) (m := m2) nbv
      (by rw [gp]; exact congrArg n32 a) (by omega) gn nS (by omega) (by omega) (by omega)
    exact ⟨x', st.mono (by omega)⟩
  · intro g' ml a b sel
    change s.groupsUsed < s.nSelectors at b
    change Sel L m2 (s.groupsUsed - 1) g' ml at sel
    exact head5_next (E := E) (x := x) (nb := s.tt.size) (gn := s.groupsUsed - 1) (nS := s.nSelectors) nbv (by rw [gp]; exact congrArg n32 a) (by omega) gn nS
      (by omega) (by omega) sel

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress

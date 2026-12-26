import fn.BZ2_decompress.SymbolsMtfGen
import fn.BZ2_decompress.SymbolsRun

/-!
# What a byte and a run change

Both append to the block: `n` copies of one byte `u` to `tt` (or `ll16`), and `n` to
`unzftab[u]`; a byte also moves the move-to-front list. `SymInv.append` and `Mid.append` keep the
invariants across that. Then the blocks `bb3100`, `bb3333`, `bb3346` and `bb3356`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-! ## The Oracle's arrays -/

theorem pushRun_toList (b : UInt32) (n : Nat) : ∀ tt : Array UInt32,
    (pushRun tt b n).toList = tt.toList ++ List.replicate n b := by
  induction n with
  | zero => intro tt; simp [pushRun]
  | succ n ih =>
    intro tt
    rw [pushRun, ih]
    simp [List.replicate_succ]

theorem pushRun_size (tt : Array UInt32) (b : UInt32) (n : Nat) :
    (pushRun tt b n).size = tt.size + n := by
  have := congrArg List.length (pushRun_toList b n tt)
  simpa using this

theorem pushRun_get (tt : Array UInt32) (b : UInt32) (n k : Nat) (h : k < tt.size + n) :
    (pushRun tt b n)[k]! = if k < tt.size then tt[k]! else b := by
  have hk : k < (pushRun tt b n).size := by rw [pushRun_size]; exact h
  have e : (pushRun tt b n)[k]? = (pushRun tt b n).toList[k]? := by simp
  rw [pushRun_toList] at e
  rw [getElem!_pos _ k hk]
  rw [Array.getElem?_eq_getElem hk] at e
  by_cases c : k < tt.size
  · rw [if_pos c, getElem!_pos tt k c]
    rw [List.getElem?_append_left (by simpa using c)] at e
    simpa [c] using e
  · rw [if_neg c]
    rw [List.getElem?_append_right (by simpa using (show tt.size ≤ k by omega))] at e
    rw [List.getElem?_replicate, if_pos (by simp; omega)] at e
    exact Option.some.inj e

theorem modify_get (a : Array UInt32) (i k : Nat) (f : UInt32 → UInt32) (hk : k < a.size) :
    (a.modify i f)[k]! = if i = k then f a[k]! else a[k]! := by
  have hk' : k < (a.modify i f).size := by simpa using hk
  rw [getElem!_pos _ k hk', getElem!_pos a k hk, Array.getElem_modify]

/-- `unzftab` after `n` copies of `u`. -/
abbrev unzAdd (a : Array UInt32) (u n : Nat) : Array UInt32 := a.modify u (· + n.toUInt32)

theorem unzAdd_toNat {s : PState} (h : SymInv s) {u n k : Nat} (hn : s.tt.size + n ≤ 900000)
    (hk : k < 256) :
    (unzAdd s.unzftab u n)[k]!.toNat = s.unzftab[k]!.toNat + if u = k then n else 0 := by
  have := h.unzftab_le k hk
  rw [unzAdd, modify_get _ _ _ _ (by rw [h.unzftab_size]; exact hk)]
  by_cases c : u = k
  · rw [if_pos c, if_pos c, UInt32.toNat_add]
    have : n.toUInt32.toNat = n := by
      show (UInt32.ofNat n).toNat = n
      rw [UInt32.toNat_ofNat']
      omega
    omega
  · rw [if_neg c, if_neg c]
    rfl

theorem SymInv.cap_le {s : PState} (h : SymInv s) (l : s.blockSize100k ≤ 9) :
    s.nblockMAX ≤ 900000 := by
  rw [h.nblockMAX]
  omega

theorem SymInv.append {s : PState} (h : SymInv s) (l : s.blockSize100k ≤ 9) {u n : Nat}
    (hu : u < 256) (hn : s.tt.size + n ≤ s.nblockMAX) (mtf : ByteArray) (ms : mtf.size = 256)
    (onto : ∀ v < 256, ∃ k < 256, (mtf.get! k).toNat = v)
    (used : ∀ k < s.usedBytes.size, (mtf.get! k).toNat < s.usedBytes.size) :
    SymInv { s with mtf, unzftab := unzAdd s.unzftab u n, tt := pushRun s.tt u.toUInt32 n } := by
  have cap := SymInv.cap_le h l
  have un : u.toUInt32.toNat = u := by
    show (UInt32.ofNat u).toNat = u
    rw [UInt32.toNat_ofNat']
    omega
  have count : ∀ k < 256, (unzAdd s.unzftab u n)[k]!.toNat =
      (pushRun s.tt u.toUInt32 n).toList.count k.toUInt32 := by
    intro k hk
    have kn : k.toUInt32.toNat = k := by
      show (UInt32.ofNat k).toNat = k
      rw [UInt32.toNat_ofNat']
      omega
    have eq : (u.toUInt32 == k.toUInt32) = decide (u = k) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt32.toNat_inj, un, kn]
    rw [unzAdd_toNat h (by omega) hk, pushRun_toList, List.count_append, List.count_replicate, eq,
      h.histogram k hk]
    by_cases c : u = k <;> simp [c]
  exact
    { tables_size := h.tables_size, tables_ok := h.tables_ok,
      groupsUsed_pos := h.groupsUsed_pos, groupsUsed_le := h.groupsUsed_le,
      groupPos_lt := h.groupPos_lt, gSel := h.gSel, nblockMAX := h.nblockMAX,
      nblock_le := by
        show (pushRun s.tt u.toUInt32 n).size ≤ s.nblockMAX
        rw [pushRun_size]
        exact hn,
      tt_lt := fun k hk => by
        change k < (pushRun s.tt u.toUInt32 n).size at hk
        rw [pushRun_size] at hk
        show (pushRun s.tt u.toUInt32 n)[k]!.toNat < 256
        rw [pushRun_get _ _ _ _ hk]
        split
        · exact h.tt_lt _ (by assumption)
        · omega,
      unzftab_size := by
        show (unzAdd s.unzftab u n).size = 256
        rw [unzAdd, Array.size_modify]
        exact h.unzftab_size,
      unzftab_le := fun k hk => by
        show (unzAdd s.unzftab u n)[k]!.toNat ≤ (pushRun s.tt u.toUInt32 n).size
        have := h.unzftab_le k hk
        rw [unzAdd_toNat h (by omega) hk, pushRun_size]
        split <;> omega,
      histogram := count, mtf_size := ms, mtf_onto := onto, mtf_used := used }

/-! ## The invariant across the writes -/

/-- What a byte or a run writes: `unzftab`, `mtfa` and `mtfbase`, and the block array. -/
def AppW (L : Layout) (s : PState) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 68) 1024 b k ∨ Bytes L.db (L.d + 3724) 4160 b k ∨
    ArrW L s.small (cap s) b k

/-- The block array is that of `small`, with its region, and apart from the `DState`. -/
theorem Mid.arr {L g x s m} (h : Mid L g x s m) : Arr L m s.small (cap s) := by
  have c := h.core
  have i := h.inv
  have le : cap s ≤ 900000 := by
    unfold cap
    have := i.level
    omega
  cases hs : s.small
  · have t : s.hasTt = true := by rw [i.arrays.1, hs]; rfl
    obtain ⟨r, d, _⟩ := c.ttReg t
    refine ⟨c.dreg, c.dalign, c.talign, le, r, d, ?_⟩
    have p := c.tt
    rw [t] at p
    exact p
  · have t : s.hasLl16 = true := by rw [i.arrays.2.1, hs]
    obtain ⟨r, d, _⟩ := c.llReg t
    refine ⟨c.dreg, c.dalign, c.talign, le, r, d, ?_⟩
    have p := c.ll16
    rw [t] at p
    exact p

theorem Mid.ds {L g x s m} (h : Mid L g x s m) : DS L m := ⟨h.core.dreg, h.core.dalign⟩

/-- An object of the `DState` outside what is written keeps its bytes. -/
theorem keepD {L g x s m m'} (h : Mid L g x s m) (F : Frame (AppW L s) m m') (o n : Nat)
    (bs : List Byte) (a : At m L.db o bs) (len : bs.length = n)
    (w : (L.d ≤ o ∧ o + n ≤ L.d + 68) ∨ (L.d + 1092 ≤ o ∧ o + n ≤ L.d + 3724) ∨
      (L.d + 7884 ≤ o ∧ o + n ≤ L.d + 64144)) : At m' L.db o bs := by
  refine F.at_ a fun k k1 k2 c => ?_
  have ap := h.arr.apart
  unfold Disj at ap
  rcases c with ⟨_, c1, c2⟩ | ⟨_, c1, c2⟩ | ⟨c0, c1, c2⟩
  · omega
  · omega
  · revert ap c1 c2
    cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro ap c1 c2 <;> omega

theorem keep4 {L g x s m m'} (h : Mid L g x s m) (F : Frame (AppW L s) m m') (o : Nat)
    (v : BitVec 32) (a : At m L.db o (encode 32 v))
    (w : (L.d ≤ o ∧ o + 4 ≤ L.d + 68) ∨ (L.d + 1092 ≤ o ∧ o + 4 ≤ L.d + 3724) ∨
      (L.d + 7884 ≤ o ∧ o + 4 ≤ L.d + 64144)) : At m' L.db o (encode 32 v) :=
  keepD h F o 4 _ a (enc32_length v) w

theorem keep8 {L g x s m m'} (h : Mid L g x s m) (F : Frame (AppW L s) m m') (o : Nat)
    (p : Ptr) (a : At m L.db o (encodePtr p))
    (w : (L.d ≤ o ∧ o + 8 ≤ L.d + 68) ∨ (L.d + 1092 ≤ o ∧ o + 8 ≤ L.d + 3724) ∨
      (L.d + 7884 ≤ o ∧ o + 8 ≤ L.d + 64144)) : At m' L.db o (encodePtr p) :=
  keepD h F o 8 _ a (encodePtr_length p) w

theorem keep1 {L g x s m m'} (h : Mid L g x s m) (F : Frame (AppW L s) m m') (o : Nat)
    (b : Byte) (a : At m L.db o [b])
    (w : (L.d ≤ o ∧ o + 1 ≤ L.d + 68) ∨ (L.d + 1092 ≤ o ∧ o + 1 ≤ L.d + 3724) ∨
      (L.d + 7884 ≤ o ∧ o + 1 ≤ L.d + 64144)) : At m' L.db o [b] :=
  keepD h F o 1 _ a rfl w

/-- The stream is none of what is written. -/
theorem appW_stream {L g x s m} (h : Mid L g x s m) :
    ∀ k, L.s ≤ k → k < L.s + 80 → ¬ AppW L s L.sb k := by
  intro k k1 k2 c
  have ds := h.core.ds
  unfold Disj at ds
  rcases c with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · omega
  · omega
  · cases hs : s.small <;> rw [hs] at c2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at c1 c2
    · obtain ⟨_, _, d, _⟩ := h.core.ttReg (by rw [h.inv.arrays.1, hs]; rfl)
      unfold Disj at d
      omega
    · obtain ⟨_, _, d, _⟩ := h.core.llReg (by rw [h.inv.arrays.2.1, hs])
      unfold Disj at d
      omega

theorem appW_work {L g x s m} (h : Mid L g x s m) :
    ∀ b k, AppW L s b k → Bytes L.db L.d 64144 b k ∨ WorkBytes L s b k := by
  intro b k c
  rcases c with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · exact Or.inl ⟨c0, by omega, by omega⟩
  · exact Or.inl ⟨c0, by omega, by omega⟩
  · right
    unfold WorkBytes
    cases hs : s.small <;> rw [hs] at c2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at c1 c2
    · exact Or.inr (Or.inl ⟨by rw [h.inv.arrays.1, hs]; rfl, c0, c1, c2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [h.inv.arrays.2.1, hs], c0, c1, c2⟩))

theorem appW_own {L g x s m} (h : Mid L g x s m) : ∀ b k, AppW L s b k → Own L s b k := by
  intro b k c
  rcases appW_work h b k c with c | c
  · exact Or.inl c
  · exact Or.inr (Or.inr c)

theorem core_append {L g x s m m'} (h : Mid L g x s m) (F : Frame (AppW L s) m m') :
    Core L g s m' := by
  have c := h.core
  have hs := appW_stream h
  have preg : ∀ k, k < 6 → ¬ AppW L s L.pb k := by
    intro k k6 w
    have pd := c.pd
    unfold Disj at pd
    rcases w with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
    · omega
    · omega
    · cases sm : s.small <;> rw [sm] at c2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at c1 c2
      · obtain ⟨_, _, _, d⟩ := c.ttReg (by rw [h.inv.arrays.1, sm]; rfl)
        unfold Disj at d
        omega
      · obtain ⟨_, _, _, d⟩ := c.llReg (by rw [h.inv.arrays.2.1, sm])
        unfold Disj at d
        omega
  exact
    { dreg := F.reg c.dreg, sreg := F.reg c.sreg, preg := F.reg c.preg, dalign := c.dalign,
      salign := c.salign, talign := c.talign, ds := c.ds, pd := c.pd, ps := c.ps,
      ttReg := fun a => ⟨F.reg (c.ttReg a).1, (c.ttReg a).2⟩,
      llReg := fun a => ⟨F.reg (c.llReg a).1, (c.llReg a).2⟩,
      ll4Reg := fun a => ⟨F.reg (c.ll4Reg a).1, (c.ll4Reg a).2⟩,
      ll4Bits := fun a => by
        obtain ⟨_, d, _, _, dt⟩ := c.ll4Reg a
        have small : s.small = true := by rw [← h.inv.arrays.2.2]; exact a
        refine (c.ll4Bits a).frame F.growing fun k lo hi w => ?_
        unfold Disj at d dt
        rcases w with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
        · omega
        · omega
        · rw [small] at c2
          simp only [↓reduceIte] at c1 c2
          omega,
      strm := keep8 h F _ _ c.strm (by omega),
      currBlockNo := keep4 h F _ _ c.currBlockNo (by omega),
      verbosity := keep4 h F _ _ c.verbosity (by omega),
      combinedCRC := keep4 h F _ _ c.combinedCRC (by omega),
      small := keep1 h F _ _ c.small (by omega),
      tt := keep8 h F _ _ c.tt (by omega),
      ll16 := keep8 h F _ _ c.ll16 (by omega),
      ll4 := keep8 h F _ _ c.ll4 (by omega) }

theorem reader_append {L g x s m m'} (h : Mid L g x s m) (F : Frame (AppW L s) m m') :
    Reader L g s m' := by
  have r := h.reader
  have keepS : ∀ o n bs, At m L.sb o bs → bs.length = n → L.s ≤ o → o + n ≤ L.s + 80 →
      At m' L.sb o bs := by
    intro o n bs a len o1 o2
    exact F.at_ a fun k k1 k2 c => appW_stream h k (by omega) (by omega) c
  refine
    { buff := keep4 h F _ _ r.buff (by omega),
      live := keep4 h F _ _ r.live (by omega),
      availIn := keepS _ 4 _ r.availIn (enc32_length _) (by omega) (by omega),
      totalLo := keepS _ 4 _ r.totalLo (enc32_length _) (by omega) (by omega),
      totalHi := keepS _ 4 _ r.totalHi (enc32_length _) (by omega) (by omega),
      cursor := r.cursor.keep fun o bs a o1 o2 => keepS o _ bs a rfl o1 o2,
      input := fun lt => ?_ }
  have i := r.input lt
  obtain ⟨o, ho, hl, hsz⟩ := i.obj
  obtain ⟨o', h2, l2, _, _, s2, _⟩ := F.obj L.ib o ho
  refine ⟨⟨o', h2, l2.trans hl, by omega⟩, fun k k1 k2 => ?_, i.d, i.s_, i.work⟩
  refine F.at_ (i.bytes k k1 k2) fun j j1 j2 c => ?_
  simp only [List.length_singleton] at j2
  have e : j = L.io + k := by omega
  subst e
  rcases appW_work h _ _ c with c | c
  · have d := i.d
    unfold Disj at d
    unfold Bytes at c
    omega
  · exact i.work k k1 k2 c

/-- The `n` entries of the block from `nb` hold the byte `u`. -/
def NewEntries (L : Layout) (m : Mem) (small : Bool) (nb n u : Nat) : Prop :=
  ∀ j < n, At m L.tb (L.t + (if small then 2 else 4) * (nb + j)) (entry small u)

/-- **The invariant after appending.** `x'` is `x` with the new `nblock`, and `es`. -/
theorem Mid.append {L g x s m m'} (h : Mid L g x s m) {u n : Nat} (es : Bits 32) (mtf : ByteArray)
    (hu : u < 256) (hn : s.tt.size + n ≤ s.nblockMAX) (ms : mtf.size = 256)
    (onto : ∀ v < 256, ∃ k < 256, (mtf.get! k).toNat = v)
    (used : ∀ k < s.usedBytes.size, (mtf.get! k).toNat < s.usedBytes.size)
    (F : Frame (AppW L s) m m')
    (unz : ∀ k < 256, At m' L.db (L.d + 68 + 4 * k)
      (encode 32 (unzAdd s.unzftab u n)[k]!.toBitVec))
    (mm : ∃ base, MtfMem L m' mtf base)
    (new : NewEntries L m' s.small s.tt.size n u)
    (old : ∀ j < s.tt.size, ∀ bs : List Byte, bs.length = (if s.small then 2 else 4) →
      At m L.tb (L.t + (if s.small then 2 else 4) * j) bs →
      At m' L.tb (L.t + (if s.small then 2 else 4) * j) bs) :
    Mid L g { x with es := es, nblock := n32 (s.tt.size + n) }
      { s with mtf, unzftab := unzAdd s.unzftab u n, tt := pushRun s.tt u.toUInt32 n } m' := by
  have i := h.inv
  have b := h.body
  have y := b.symbols
  have l9 := i.level.2
  have hi := SymInv.append i.symbols l9 hu hn mtf ms onto used
  have c' := core_append h F
  have r' := reader_append h F
  have nsel := i.nSelectors
  have sel := i.selector
  have ng := i.nGroups
  have ub := i.used
  have inner : SymC { s with mtf, unzftab := unzAdd s.unzftab u n, tt := pushRun s.tt u.toUInt32 n }
      := ⟨i.pos_le, i.inEnd_le, i.avail, i.bsLive, i.inUse16_size, i.level, i.arrays, i.origPtr,
    i.used, i.nGroups, i.nSelectors, i.selector, hi⟩
  refine ⟨c'.congr rfl rfl rfl rfl rfl,
    ⟨r'.buff, r'.live, r'.availIn, r'.totalLo, r'.totalHi, r'.cursor,
      fun l => let i := r'.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩, ?_, inner,
    keep4 h F _ _ h.state (by omega)⟩
  refine
    { level := keep4 h F _ _ b.level (by omega),
      blockCrc := keep4 h F _ _ b.blockCrc (by omega),
      randomised := keep1 h F _ _ b.randomised (by omega),
      origPtr := keep4 h F _ _ b.origPtr (by omega),
      seqToUnseq := fun k hk => keep1 h F _ _ (b.seqToUnseq k hk)
        (by change k < s.usedBytes.size at hk; omega),
      nSelectors := b.nSelectors,
      selector := fun k hk => keep1 h F _ _ (b.selector k hk)
        (by change k < s.selector.size at hk; omega),
      symbols := ?_ }
  refine
    { eob := y.eob, nblockMAX := y.nblockMAX,
      nblock := by
        show n32 (s.tt.size + n) = BitVec.ofNat 32 (pushRun s.tt u.toUInt32 n).size
        rw [pushRun_size],
      groupNo := y.groupNo, groupPos := y.groupPos, gSel := y.gSel, gMinlen := y.gMinlen,
      gLimit := y.gLimit, gBase := y.gBase, gPerm := y.gPerm, zn := y.zn,
      tables := fun t ht => ?_, unzftab := unz, mtf := mm,
      tt := fun sm k hk => ?_, ll16 := fun sm k hk => ?_ }
  · have tm := y.tables t ht
    have ht6 : t < 6 := by
      change t < s.nGroups at ht
      omega
    exact
      { limit := fun z hz => keep4 h F _ _ (tm.limit z hz) (by omega),
        base := fun z hz => keep4 h F _ _ (tm.base z hz) (by omega),
        perm := fun k hk => keep4 h F _ _ (tm.perm k hk)
          (by change k < s.usedBytes.size + 2 at hk; omega),
        minLen := keep4 h F _ _ tm.minLen (by omega) }
  · change k < (pushRun s.tt u.toUInt32 n).size at hk
    rw [pushRun_size] at hk
    change s.small = false at sm
    show At m' L.tb (L.t + 4 * k) (encode 32 (pushRun s.tt u.toUInt32 n)[k]!.toBitVec)
    rw [pushRun_get _ _ _ _ hk]
    by_cases c : k < s.tt.size
    · rw [if_pos c]
      have := old k c (encode 32 s.tt[k]!.toBitVec) (by rw [sm]; exact enc32_length _)
      rw [sm] at this
      exact this (y.tt sm k c)
    · rw [if_neg c]
      have := new (k - s.tt.size) (by omega)
      rw [sm] at this
      simp only [entry, Bool.false_eq_true, ↓reduceIte] at this
      rw [show s.tt.size + (k - s.tt.size) = k by omega] at this
      exact this
  · change k < (pushRun s.tt u.toUInt32 n).size at hk
    rw [pushRun_size] at hk
    change s.small = true at sm
    show At m' L.tb (L.t + 2 * k)
      (encode 16 ((pushRun s.tt u.toUInt32 n)[k]!.toBitVec.setWidth 16))
    rw [pushRun_get _ _ _ _ hk]
    by_cases c : k < s.tt.size
    · rw [if_pos c]
      have := old k c (encode 16 (s.tt[k]!.toBitVec.setWidth 16)) (by rw [sm]; exact enc16_length _)
      rw [sm] at this
      exact this (y.ll16 sm k c)
    · rw [if_neg c]
      have := new (k - s.tt.size) (by omega)
      rw [sm] at this
      simp only [entry, ↓reduceIte] at this
      rw [show s.tt.size + (k - s.tt.size) = k by omega] at this
      have e : (u.toUInt32.toBitVec.setWidth 16) = BitVec.ofNat 16 u := by
        apply BitVec.eq_of_toNat_eq
        have : u.toUInt32.toBitVec.toNat = u := by
          show (UInt32.ofNat u).toNat = u
          rw [UInt32.toNat_ofNat']
          omega
        rw [BitVec.toNat_setWidth, this, BitVec.toNat_ofNat]
      rw [e]
      exact this

/-! ## The blocks -/

section
variable {E : Env} {L : Layout} {x : Locals}

theorem ld8a {m : Mem} {b o n k a : Nat} (h : Reg m b o n) {v : BitVec 8} (hat : At m b k [.val v])
    (ha : k % a = 0) : (load 8 (.mem b (k : Int)) a).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb'
  simp only [List.length_singleton] at hs hr
  refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]
  exact Fn.BZ2_hbCreateDecodeTables.decode8_val v

theorem byte_ofUInt8 (c : UInt8) : (Bits.ofBitVec c.toBitVec).setWidth 64 =
    (Bits.ofBitVec c.toBitVec).setWidth 64 := rfl

/-- `smallDecompress` is not zero. -/
theorem small_test (b : Bool) :
    Bits.ne (Bits.ofBitVec (if b then (1 : BitVec 8) else 0)) (Bits.ofBitVec (0 : BitVec 8)) =
      Bits.ofBool b := by
  rw [Bits.ne_ofBitVec]
  cases b <;> rfl

theorem smallByte {m : Mem} {o : Nat} {b : Bool} (h : At m L.db o [boolByte b]) :
    At m L.db o [.val (if b then (1 : BitVec 8) else 0)] := h

/-- `unzftab[u] += d`, on the memory. -/
abbrev putUnz (L : Layout) (m : Mem) (u : Nat) (v : BitVec 32) : Mem :=
  putBytes m L.db (L.d + 68 + 4 * u) (encode 32 v)

theorem putUnz_frame (L : Layout) (s : PState) (m : Mem) (u : Nat) (v : BitVec 32) (h : u < 256) :
    Frame (AppW L s) m (putUnz L m u v) :=
  (Frame.refl _ _).put fun k h1 h2 => by
    rw [enc32_length] at h2
    exact Or.inl ⟨rfl, by omega, by omega⟩

/-- What the blocks `bb3100`, `bb3333`, `bb3346` and `bb3356` read and write of `unzftab`. -/
structure Unz (L : Layout) (m : Mem) (c : UInt8) (u : Nat) (v : BitVec 32) : Prop where
  hu : u < 256
  seq : At m L.db (L.d + 3468 + c.toNat) [.val (BitVec.ofNat 8 u)]
  unz : At m L.db (L.d + 68 + 4 * u) (encode 32 v)

theorem unz_of_mid {g s m} (h : Mid L g x s m) {c : UInt8} (hc : c.toNat < s.usedBytes.size) :
    Unz L m c s.usedBytes[c.toNat]!.toNat s.unzftab[s.usedBytes[c.toNat]!.toNat]!.toBitVec := by
  have lt := s.usedBytes[c.toNat]!.toNat_lt
  refine ⟨lt, ?_, h.body.symbols.unzftab _ lt⟩
  have e : BitVec.ofNat 8 s.usedBytes[c.toNat]!.toNat = s.usedBytes[c.toNat]!.toBitVec := by
    rw [← UInt8.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  exact h.body.seqToUnseq _ hc

/-- The count after `d` more: `unzftab` stays below the size of the block. -/
theorem unz_add {a d : Nat} {v : UInt32} (hv : v.toNat = a) (h : a + d < 2147483648) (m : Mem) :
    (add true false (Bits.ofBitVec v.toBitVec) (n32 d)).run m =
      .ok (Bits.ofBitVec (v + d.toUInt32).toBitVec, m) := by
  have ev : v.toBitVec = BitVec.ofNat 32 a := by
    rw [← hv, ← UInt32.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e : (v + d.toUInt32).toBitVec = BitVec.ofNat 32 (a + d) := by
    rw [UInt32.toBitVec_add, ev, BitVec.ofNat_add]
    rfl
  rw [ev, e]
  exact add_n32 a d m h true

/-- `bb3333` and `bb3346` or `bb3356`: the byte is counted and stored. -/
theorem store_byte {g s m} (h : Mid L g x s m) (c : UInt8) (hc : c.toNat < s.usedBytes.size)
    (hnb : s.tt.size < cap s) :
    Steps E 2 (b3333 L x (Bits.ofBitVec c.toBitVec)) m (b3366 L x)
      (putBytes
        (putUnz L m s.usedBytes[c.toNat]!.toNat
          (s.unzftab[s.usedBytes[c.toNat]!.toNat]! + 1).toBitVec)
        L.tb (L.t + (if s.small then 2 else 4) * s.tt.size)
        (entry s.small s.usedBytes[c.toNat]!.toNat)) := by
  have un := unz_of_mid h hc
  obtain ⟨u, hu⟩ : ∃ u, u = s.usedBytes[c.toNat]!.toNat := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.unzftab[u]! := ⟨_, rfl⟩
  rw [← hu] at un
  rw [← hv] at un
  rw [← hu, ← hv]
  have hA := h.arr
  have hD := hA.D
  have dal := hA.dal
  have tal := hA.tal
  have hcap := hA.cap_le
  have cl := c.toNat_lt
  have u256 := un.hu
  have z8 : (BitVec.ofNat 8 u).toNat = u := by rw [BitVec.toNat_ofNat]; omega
  have nbv : x.nblock = n32 s.tt.size := h.body.symbols.nblock
  have vle : v.toNat ≤ s.tt.size := by
    rw [hv]
    exact h.inv.symbols.unzftab_le _ u256
  have ic : ∀ m' : Mem, ((Bits.ofBitVec c.toBitVec).setWidth 64).index.run m' =
      .ok ((c.toNat : Int), m') := fun m' => index_byte c.toBitVec m'
  have iu : ∀ m' : Mem, ((Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 64).index.run m' =
      .ok ((u : Int), m') := fun m' => by rw [index_byte, z8]
  have g68 : ∀ m' : Mem, Reg m' L.db L.d 64144 →
      (gep L.dp [68]).run m' = .ok (.mem L.db (L.d + 68 : Nat), m') :=
    fun m' r => gepN r 68 (by omega) (by omega) (by omega)
  have g3468 : ∀ m' : Mem, Reg m' L.db L.d 64144 →
      (gep L.dp [3468]).run m' = .ok (.mem L.db (L.d + 3468 : Nat), m') :=
    fun m' r => gepN r 3468 (by omega) (by omega) (by omega)
  have gseq : ∀ m' : Mem, Reg m' L.db L.d 64144 →
      (gep (.mem L.db (L.d + 3468 : Nat)) [(c.toNat : Int)]).run m' =
        .ok (.mem L.db (L.d + 3468 + c.toNat : Nat), m') :=
    fun m' r => gepN r _ (by omega) (by omega) (by omega)
  have gunz : (gep (.mem L.db (L.d + 68 : Nat)) [(u : Int) * 4]).run m =
      .ok (.mem L.db (L.d + 68 + 4 * u : Nat), m) := gepN hD _ (by omega) (by omega) (by omega)
  have lseq : (load 8 (.mem L.db (L.d + 3468 + c.toNat : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 u), m) := ld8 hD un.seq
  have lunz : (load 32 (.mem L.db (L.d + 68 + 4 * u : Nat)) 4).run m =
      .ok (Bits.ofBitVec v.toBitVec, m) := ld32 hD un.unz (by omega)
  have ad := unz_add (a := v.toNat) (d := 1) (v := v) rfl (by omega) m
  have st : (store (Bits.ofBitVec (v + 1).toBitVec) (.mem L.db (L.d + 68 + 4 * u : Nat)) 4).run m =
      .ok ((), putUnz L m u (v + 1).toBitVec) := st32 hD (by omega) (by omega) (by omega)
  have ad1 : (add true false (Bits.ofBitVec v.toBitVec) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (v + 1).toBitVec, m) := ad
  have F1 := putUnz_frame L s m u (v + 1).toBitVec u256
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = putUnz L m u (v + 1).toBitVec := ⟨_, rfl⟩
  rw [← hm1] at st F1 ⊢
  have hD1 := F1.reg hD
  have small1 : At m1 L.db (L.d + 44) [.val (if s.small then (1 : BitVec 8) else 0)] :=
    keep1 h F1 _ _ (smallByte h.core.small) (by omega)
  have seq1 : At m1 L.db (L.d + 3468 + c.toNat) [.val (BitVec.ofNat 8 u)] :=
    keep1 h F1 _ _ un.seq (by omega)
  have s1 : Steps E 1 (b3333 L x (Bits.ofBitVec c.toBitVec)) m
      (if s.small then b3346 L x (Bits.ofBitVec c.toBitVec)
        else b3356 L x (Bits.ofBitVec c.toBitVec)) m1 := by
    refine Steps.one ?_
    unfold b3333; dsimp only [step, step1]; unfold bb3333
    have g44 : (gep L.dp [44]).run m1 = .ok (.mem L.db (L.d + 44 : Nat), m1) :=
      gepN hD1 44 (by omega) (by omega) (by omega)
    have l44 : (load 8 (.mem L.db (L.d + 44 : Nat)) 4).run m1 =
        .ok (Bits.ofBitVec (if s.small then (1 : BitVec 8) else 0), m1) :=
      ld8a hD1 small1 (by omega)
    simp only [run_bind, g68 m hD, g3468 m hD, ic, gseq m hD, lseq, iu, gunz, lunz, ad1, st, g44,
      l44, small_test, Bits.run_branch, run_pure, ok_bind]
    cases s.small <;> rfl
  have store2 : Steps E 1 (if s.small then b3346 L x (Bits.ofBitVec c.toBitVec)
        else b3356 L x (Bits.ofBitVec c.toBitVec)) m1 (b3366 L x)
      (putBytes m1 L.tb (L.t + (if s.small then 2 else 4) * s.tt.size) (entry s.small u)) := by
    have g3468' := g3468 m1 hD1
    have gseq' := gseq m1 hD1
    have lseq' : (load 8 (.mem L.db (L.d + 3468 + c.toNat : Nat)) 1).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 u), m1) := ld8 hD1 seq1
    have hA1 := h.arr
    have ptr1 : At m1 L.db (L.d + (if s.small then 3160 else 3152)) (encodePtr (.mem L.tb L.t)) := by
      have := hA1.ptr
      revert this
      cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro p <;>
        exact keep8 h F1 _ _ p (by omega)
    have reg1 := F1.reg hA1.reg
    refine Steps.one ?_
    cases hs : s.small <;> rw [hs] at ptr1 reg1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at ptr1 reg1 ⊢
    · unfold b3356; dsimp only [step, step1]; unfold bb3356
      have z : (Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 32 = n32 u := by rw [zext_byte32, z8]
      have gp : (gep L.dp [3152]).run m1 = .ok (.mem L.db (L.d + 3152 : Nat), m1) :=
        gepN hD1 3152 (by omega) (by omega) (by omega)
      have lp : (loadPtr (.mem L.db (L.d + 3152 : Nat)) 8).run m1 = .ok (.mem L.tb L.t, m1) :=
        run_loadPtr' hD1 rfl ptr1 (by omega)
      have ge : (gep (.mem L.tb (L.t : Int)) [(s.tt.size : Int) * 4]).run m1 =
          .ok (.mem L.tb (L.t + 4 * s.tt.size : Nat), m1) :=
        gepN reg1 _ (by omega) (by omega) (by omega)
      have se : (store (n32 u) (.mem L.tb (L.t + 4 * s.tt.size : Nat)) 4).run m1 =
          .ok ((), putBytes m1 L.tb (L.t + 4 * s.tt.size) (encode 32 (BitVec.ofNat 32 u))) :=
        st32 reg1 (by omega) (by omega) (by omega)
      simp only [run_bind, g3468', ic, gseq', lseq', z, gp, lp, nbv, index_n32 s.tt.size (by omega),
        ge, se, run_pure, ok_bind, entry, Bool.false_eq_true, ↓reduceIte]
      unfold b3366
      rw [nbv]
    · unfold b3346; dsimp only [step, step1]; unfold bb3346
      have z : (Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 16 =
          Bits.ofBitVec (BitVec.ofNat 16 u) := by
        rw [Bits.setWidth_ofBitVec]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, z8, BitVec.toNat_ofNat]
      have gp : (gep L.dp [3160]).run m1 = .ok (.mem L.db (L.d + 3160 : Nat), m1) :=
        gepN hD1 3160 (by omega) (by omega) (by omega)
      have lp : (loadPtr (.mem L.db (L.d + 3160 : Nat)) 8).run m1 = .ok (.mem L.tb L.t, m1) :=
        run_loadPtr' hD1 rfl ptr1 (by omega)
      have ge : (gep (.mem L.tb (L.t : Int)) [(s.tt.size : Int) * 2]).run m1 =
          .ok (.mem L.tb (L.t + 2 * s.tt.size : Nat), m1) :=
        gepN reg1 _ (by omega) (by omega) (by omega)
      have se : (store (Bits.ofBitVec (BitVec.ofNat 16 u))
          (.mem L.tb (L.t + 2 * s.tt.size : Nat)) 2).run m1 =
          .ok ((), putBytes m1 L.tb (L.t + 2 * s.tt.size) (encode 16 (BitVec.ofNat 16 u))) :=
        st16 reg1 (by omega) (by omega) (by omega)
      simp only [run_bind, g3468', ic, gseq', lseq', z, gp, lp, nbv, index_n32 s.tt.size (by omega),
        ge, se, run_pure, ok_bind, entry, ↓reduceIte]
      unfold b3366
      rw [nbv]
  exact s1.trans store2

/-- `bb3100`: `es++`, and the run is counted. `c` is the front of the list. -/
theorem run_count {g s m} (h : Mid L g x s m) {base : Nat → Nat} (mm : MtfMem L m s.mtf base)
    (hc : (s.mtf.get! 0).toNat < s.usedBytes.size) {es : Nat} (hes : x.es = n32 es)
    (hb : es ≤ 4194304) :
    Steps E 1 (b3100 L x) m
      (fillHead L { x with es := n32 (es + 1) } s.small
        s.usedBytes[(s.mtf.get! 0).toNat]!.toNat)
      (putUnz L m s.usedBytes[(s.mtf.get! 0).toNat]!.toNat
        (s.unzftab[s.usedBytes[(s.mtf.get! 0).toNat]!.toNat]! + (es + 1).toUInt32).toBitVec) := by
  have un := unz_of_mid h hc
  obtain ⟨c, hcd⟩ : ∃ c, c = s.mtf.get! 0 := ⟨_, rfl⟩
  rw [← hcd] at un hc ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = s.usedBytes[c.toNat]!.toNat := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.unzftab[u]! := ⟨_, rfl⟩
  rw [← hu] at un
  rw [← hv] at un
  rw [← hu, ← hv]
  have hA := h.arr
  have hD := hA.D
  have dal := hA.dal
  have u256 := un.hu
  have cl := c.toNat_lt
  have z8 : (BitVec.ofNat 8 u).toNat = u := by rw [BitVec.toNat_ofNat]; omega
  have hsym := h.inv.symbols
  have cap900 := SymInv.cap_le hsym h.inv.level.2
  have nble := hsym.nblock_le
  have vle : v.toNat ≤ s.tt.size := by
    rw [hv]
    exact hsym.unzftab_le _ u256
  have b0 : base 0 + 16 ≤ 4096 := (mtf_segs mm).lt (by omega)
  have front : Cell L m (base 0) c.toBitVec := by
    have := mm.entries 0 (by omega)
    simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero] at this
    rw [← hcd] at this
    exact this
  have F1 := putUnz_frame L s m u (v + (es + 1).toUInt32).toBitVec u256
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = putUnz L m u (v + (es + 1).toUInt32).toBitVec := ⟨_, rfl⟩
  have hD1 : Reg m1 L.db L.d 64144 := F1.reg hD |> fun r => by rw [hm1]; exact r
  have small1 : At m1 L.db (L.d + 44) [.val (if s.small then (1 : BitVec 8) else 0)] := by
    rw [hm1]
    exact keep1 h F1 _ _ (smallByte h.core.small) (by omega)
  rw [← hm1]
  refine Steps.one ?_
  unfold b3100; dsimp only [step, step1]; unfold bb3100
  have inc : (add true false x.es (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (n32 (es + 1), m) := by
    rw [hes]
    exact add_n32 es 1 m (by omega) true
  have S : DS L m := h.ds
  have g3468 : (gep L.dp [3468]).run m = .ok (.mem L.db (L.d + 3468 : Nat), m) :=
    gepN hD 3468 (by omega) (by omega) (by omega)
  have p0 : base 0 < 4096 := by omega
  have ic : ∀ m' : Mem, ((Bits.ofBitVec c.toBitVec).setWidth 64).index.run m' =
      .ok ((c.toNat : Int), m') := fun m' => index_byte c.toBitVec m'
  have gseq : (gep (.mem L.db (L.d + 3468 : Nat)) [(c.toNat : Int)]).run m =
      .ok (.mem L.db (L.d + 3468 + c.toNat : Nat), m) :=
    gepN hD _ (by omega) (by omega) (by omega)
  have lseq : (load 8 (.mem L.db (L.d + 3468 + c.toNat : Nat)) 1).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 8 u), m) := ld8 hD un.seq
  have g68 : (gep L.dp [68]).run m = .ok (.mem L.db (L.d + 68 : Nat), m) :=
    gepN hD 68 (by omega) (by omega) (by omega)
  have iu : ((Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 64).index.run m =
      .ok ((u : Int), m) := by rw [index_byte, z8]
  have gunz : (gep (.mem L.db (L.d + 68 : Nat)) [(u : Int) * 4]).run m =
      .ok (.mem L.db (L.d + 68 + 4 * u : Nat), m) := gepN hD _ (by omega) (by omega) (by omega)
  have lunz : (load 32 (.mem L.db (L.d + 68 + 4 * u : Nat)) 4).run m =
      .ok (Bits.ofBitVec v.toBitVec, m) := ld32 hD un.unz (by omega)
  have ad := unz_add (a := v.toNat) (d := es + 1) (v := v) rfl (by omega) m
  have st : (store (Bits.ofBitVec (v + (es + 1).toUInt32).toBitVec)
      (.mem L.db (L.d + 68 + 4 * u : Nat)) 4).run m = .ok ((), m1) := by
    rw [hm1]
    exact st32 hD (by omega) (by omega) (by omega)
  have g44 : (gep L.dp [44]).run m1 = .ok (.mem L.db (L.d + 44 : Nat), m1) :=
    gepN hD1 44 (by omega) (by omega) (by omega)
  have l44 : (load 8 (.mem L.db (L.d + 44 : Nat)) 4).run m1 =
      .ok (Bits.ofBitVec (if s.small then (1 : BitVec 8) else 0), m1) :=
    ld8a hD1 small1 (by omega)
  simp only [run_bind, inc, g3468, S.gMtfa, S.gBase, S.gEntry0, S.ldBase0 (mm.base_at 0 (by omega)),
    index_n32 (base 0) (by omega), S.gCell _ p0, S.ldCell front, ic, gseq, lseq, g68, iu, gunz,
    lunz, ad, st, g44, l44, small_test, Bits.run_branch, run_pure, ok_bind]
  unfold fillHead
  cases s.small <;> rfl

end

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress

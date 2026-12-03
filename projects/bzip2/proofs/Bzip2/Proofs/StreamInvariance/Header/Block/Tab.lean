import Bzip2.Proofs.StreamInvariance.Header.Block.Defs
import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Proofs.StreamInvariance.Header.Bits

/-!
# Stream invariance, block header: the coding tables

The arms `coding1`, `coding2` and `coding3` (`decompress.c:323-379`) read the code lengths of the
tables as `Header.parse` does: the first length of a table in five bits, and each length as a
`while` loop of steps (`delta_loop`), `size` lengths for a table (`len_loop`), `nGroups` tables
(`tab_loop`). The arm of the last length of the last table builds the state at which the first
symbol is read.
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Tab

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header.Arms Bzip2.Proofs.StreamInvariance.Header.Step
  Bzip2.Proofs.StreamInvariance.Header.Bits Bzip2.Proofs.StreamInvariance.Header.Block.Defs

/-! ### The steps of one code length -/

/-- A successful read of one bit leaves one bit fewer. -/
theorem remaining_lt {r r' : BitReader} {v : UInt32} (h : r.readBits 1 = .ok (v, r')) :
    r'.remaining + 1 ≤ r.remaining := by
  obtain ⟨hr, rfl, -⟩ := readBits_spec (by omega) (by omega) h
  simp only [BitReader.remaining] at hr ⊢
  omega

/-- A 0 ends the steps of a code length, which is in 1 to 20. -/
theorem delta_zero {c : Nat} {r r' : BitReader} (h : r.readBit = .ok (false, r'))
    (h1 : 1 ≤ c) (h2 : c ≤ 20) :
    forIn Lean.Loop.mk (r, c, true) deltaBody = .ok (r', c, false) := by
  have hc1 : ¬ c < 1 := by omega
  have hc2 : ¬ c > 20 := by omega
  rw [Bzip2.Proofs.Decompress.Read.forIn_loop]
  simp only [deltaBody, hc1, hc2, h, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [Bzip2.Proofs.Decompress.Read.forIn_loop]
  simp only [deltaBody, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]

/-- A 1 and a direction bit are a step of a code length, which is in 1 to 20. -/
theorem delta_step {c : Nat} {r r₁ r₂ : BitReader} {d : Bool} (h : r.readBit = .ok (true, r₁))
    (hd : r₁.readBit = .ok (d, r₂)) (h1 : 1 ≤ c) (h2 : c ≤ 20) :
    forIn Lean.Loop.mk (r, c, true) deltaBody =
      forIn Lean.Loop.mk (r₂, if d = true then c - 1 else c + 1, true) deltaBody := by
  have hc1 : ¬ c < 1 := by omega
  have hc2 : ¬ c > 20 := by omega
  rw [Bzip2.Proofs.Decompress.Read.forIn_loop]
  simp only [deltaBody, hc1, hc2, h, hd, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- A code length of at most 20 is kept by the truncation to a byte. -/
theorem toUInt8_toNat {c : Nat} (h : c ≤ 20) : c.toUInt8.toNat = c :=
  UInt8.toNat_ofNat_of_lt' (by show c < 256; omega)

/-- The direction bit of a step: 0 goes up and 1 down. -/
theorem step_eq {d : UInt32} (hd : d = 0 ∨ d = 1) (c : Nat) :
    (if (d == 1) = true then c - 1 else c + 1) = (if d = 0 then c + 1 else c - 1) := by
  rcases hd with h | h <;> simp [h]

/-- The `while` loop that reads the steps of a code length (`decompress.c:326-332`): from the arm
of the first bit of a step (the length `m.curr` is in 1 to 20), the arms read the steps as the
loop of `Header.parse` does, and the state returned is the one of the arm of the 0 that ends the
length (the caller runs that arm: `rx` is the reader it reads, `rx'` the one after). -/
theorem delta_loop {m₁ : State} :
    ∀ (n : Nat) (m : State) (r : BitReader),
      r.remaining ≤ n → Reads m r → 1 ≤ m.curr → m.curr ≤ 20 → HS .coding2 m .mtf1 m₁ →
      ∃ (mx : State) (rx rx' : BitReader) (c : Nat),
        forIn Lean.Loop.mk (r, m.curr, true) deltaBody = .ok (rx', c, false) ∧
        rx.readBit = .ok (false, rx') ∧ Reads mx rx ∧ HS .coding2 mx .mtf1 m₁ ∧
        mx.curr = c ∧ 1 ≤ c ∧ c ≤ 20 ∧ mx.i = m.i ∧ mx.row = m.row ∧ mx.t = m.t ∧
        mx.tables = m.tables ∧ Fr4 m mx := by
  intro n
  induction n with
  | zero =>
    intro m r hn hR h1 h2 hs
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hR', hcase⟩ := arm_coding2 hR ha
    have := remaining_lt hr
    omega
  | succ n ih =>
    intro m r hn hR h1 h2 hs
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hR', hcase⟩ := arm_coding2 hR ha
    obtain ⟨hrb, hv01⟩ := readBit_of_readBits hr
    have hrem := remaining_lt hr
    rcases hcase with ⟨hvne, hpc, hm'⟩ | ⟨hv0, -⟩ | ⟨hv0, -⟩ | ⟨hv0, -⟩
    · have hv1 : v = 1 := by
        rcases hv01 with h | h
        · exact absurd h hvne
        · exact h
      have hb : (v == 1) = true := by simp [hv1]
      rw [hb] at hrb
      subst hpc
      subst hm'
      obtain ⟨pc₂, m'', ha₂, hs''⟩ := hs_step hs' (by intro h; cases h)
      obtain ⟨d, r'', bb₂, bl₂, p₂, hr₂, h1', h2', hpc₂, hm'', hR''⟩ := arm_coding3 hR' ha₂
      obtain ⟨hrb₂, hd01⟩ := readBit_of_readBits hr₂
      have hrem₂ := remaining_lt hr₂
      subst hpc₂
      subst hm''
      obtain ⟨mx, rx, rx', c, hloop, hrbx, hRx, hsx, hcx, hc1, hc2, hix, hrowx, htx, htabx, hfr⟩ :=
        ih _ r'' (by omega) hR'' h1' h2' hs''
      refine ⟨mx, rx, rx', c, ?_, hrbx, hRx, hsx, hcx, hc1, hc2, hix, hrowx, htx, htabx,
        Fr4.trans (by exact ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩) hfr⟩
      rw [delta_step hrb hrb₂ h1 h2, step_eq hd01]
      exact hloop
    all_goals
      have hb : (v == 1) = false := by simp [hv0]
      rw [hb] at hrb
      exact ⟨m, r, r', m.curr, delta_zero hrb h1 h2, hrb, hR, hs, rfl, h1, h2, rfl, rfl, rfl,
        rfl, Fr4.refl m⟩

/-! ### The code lengths of one table -/

/-- The arm of the 0 that ends a code length (`decompress.c:333-379`): the length is added to the
row; then the next length (checked to be in 1 to 20), the next table, or, after the last table,
the first symbol is next, with the first group's table chosen. -/
theorem exit2_arm {m : State} {r r' : BitReader} (hR : Reads m r)
    (hb : r.readBit = .ok (false, r')) {pc' : Pc} {m' : State} (h : Arm .coding2 m pc' m') :
    Reads m' r' ∧
      ((m.i + 1 < m.usedBytes.size + 2 ∧ 1 ≤ m.curr ∧ m.curr ≤ 20 ∧ pc' = .coding2 ∧
        m'.row = m.row.push m.curr.toUInt8 ∧ m'.i = m.i + 1 ∧ m'.curr = m.curr ∧
        m'.t = m.t ∧ m'.tables = m.tables ∧ Fr4 m m') ∨
       (¬ m.i + 1 < m.usedBytes.size + 2 ∧ m.t + 1 < m.nGroups ∧ pc' = .coding1 ∧
        m'.tables = m.tables.push (tablesOfRow (m.row.push m.curr.toUInt8)) ∧
        m'.t = m.t + 1 ∧ Fr4 m m') ∨
       (¬ m.i + 1 < m.usedBytes.size + 2 ∧ ¬ m.t + 1 < m.nGroups ∧ 0 < m.nSelectors ∧
        pc' = .mtf1 ∧ m'.tables = m.tables.push (tablesOfRow (m.row.push m.curr.toUInt8)) ∧
        m'.nblockMAX = 100000 * m.blockSize100k ∧ m'.groupsUsed = 1 ∧ m'.groupPos = 49 ∧
        m'.unzftab = Array.replicate 256 0 ∧
        m'.mtf = ByteArray.mk ((Array.range 256).map Nat.toUInt8) ∧ m'.tt = #[] ∧
        m'.gSel = m.selector[0]! ∧
        m'.zn =
          ((m.tables.push (tablesOfRow (m.row.push m.curr.toUInt8)))[m.selector[0]!]!).minLen ∧
        Fr4 m m')) := by
  obtain ⟨v, r₂, bb, bl, p, hr, hR', hcase⟩ := arm_coding2 hR h
  obtain ⟨hrb, hv01⟩ := readBit_of_readBits hr
  have hbr := hb.symm.trans hrb
  have hbr' : false = (v == 1) ∧ r' = r₂ := by simpa using hbr
  obtain ⟨hv, rfl⟩ := hbr'
  rcases hcase with ⟨hvne, -, -⟩ | ⟨hv0, hi, h1, h2, hpc, hm'⟩ | ⟨hv0, hi, ht, hpc, hm'⟩ |
    ⟨hv0, hi, ht, hsel, hpc, hm'⟩
  · exfalso
    rcases hv01 with h | h
    · exact hvne h
    · simp [h] at hv
  · subst hm'
    exact ⟨hR', Or.inl ⟨hi, h1, h2, hpc, rfl, rfl, rfl, rfl, rfl,
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩⟩⟩
  · subst hm'
    exact ⟨hR', Or.inr (Or.inl ⟨hi, ht, hpc, rfl, rfl,
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩⟩)⟩
  · subst hm'
    exact ⟨hR', Or.inr (Or.inr ⟨hi, ht, hsel, hpc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩⟩)⟩

/-- The loop over the code lengths of a table, of `size` lengths (`decompress.c:324-334`): from the
arm of the first bit of the length `k` (`row` holds the `k` lengths so far, all in 1 to 20), the
arms read the lengths as the loop of `Header.parse` over `range' k (n + 1)` does; the state
returned is the one of the arm of the 0 that ends the last length (the caller runs that arm: `rx`
is the reader it reads, `rx'` the one after). -/
theorem len_loop {m₁ : State} (size : Nat) :
    ∀ (n k : Nat), k + n + 1 = size → ∀ (m : State) (r : BitReader) (row : Array UInt8),
      Reads m r → m.i = k → m.usedBytes.size + 2 = size → m.row = row → 1 ≤ m.curr →
      m.curr ≤ 20 → row.size = k → (∀ x ∈ row.toList, 1 ≤ x.toNat ∧ x.toNat ≤ 20) →
      HS .coding2 m .mtf1 m₁ →
      ∃ (mx : State) (rx rx' : BitReader) (c : Nat) (rowx : Array UInt8),
        forIn (List.range' k (n + 1)) (r, m.curr, row) lenBody = .ok (rx', c, rowx) ∧
        rx.readBit = .ok (false, rx') ∧ Reads mx rx ∧ HS .coding2 mx .mtf1 m₁ ∧
        mx.curr = c ∧ 1 ≤ c ∧ c ≤ 20 ∧ mx.i = k + n ∧ rowx = mx.row.push mx.curr.toUInt8 ∧
        rowx.size = size ∧ (∀ x ∈ rowx.toList, 1 ≤ x.toNat ∧ x.toNat ≤ 20) ∧
        mx.t = m.t ∧ mx.tables = m.tables ∧ Fr4 m mx := by
  intro n
  induction n with
  | zero =>
    intro k hk m r row hR hi hu hrow h1 h2 hsz hlt hs
    obtain ⟨mj, rj, rj', c, hloop, hrb, hRj, hsj, hcj, hc1, hc2, hij, hrowj, htj, htabj, hfrj⟩ :=
      delta_loop r.remaining m r le_rfl hR h1 h2 hs
    have hlen : lenBody k (r, m.curr, row) =
        .ok (ForInStep.yield (rj', c, row.push c.toUInt8)) := by
      unfold lenBody
      exact ok_bind (a := (rj', c, false)) hloop rfl
    refine ⟨mj, rj, rj', c, row.push c.toUInt8, ?_, hrb, hRj, hsj, hcj, hc1, hc2, ?_, ?_, ?_, ?_,
      htj, htabj, hfrj⟩
    · rw [List.range'_succ, List.forIn_cons, hlen]
      simp only [List.range'_zero, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    · omega
    · rw [hrowj, hrow, hcj]
    · rw [Array.size_push]
      omega
    · intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hlt x hx
      · subst hx
        rw [toUInt8_toNat hc2]
        omega
  | succ n ih =>
    intro k hk m r row hR hi hu hrow h1 h2 hsz hlt hs
    obtain ⟨mj, rj, rj', c, hloop, hrb, hRj, hsj, hcj, hc1, hc2, hij, hrowj, htj, htabj, hfrj⟩ :=
      delta_loop r.remaining m r le_rfl hR h1 h2 hs
    have hlen : lenBody k (r, m.curr, row) =
        .ok (ForInStep.yield (rj', c, row.push c.toUInt8)) := by
      unfold lenBody
      exact ok_bind (a := (rj', c, false)) hloop rfl
    obtain ⟨pc₂, m₂, ha₂, hs₂⟩ := hs_step hsj (by intro h; cases h)
    obtain ⟨hR₂, hcase⟩ := exit2_arm hRj hrb ha₂
    have hused : mj.usedBytes.size = m.usedBytes.size := by rw [hfrj.used]
    rcases hcase with ⟨hmore, h1', h2', hpc, hrow₂, hi₂, hcur₂, ht₂, htab₂, hfr₂⟩ |
      ⟨hlast, -⟩ | ⟨hlast, -⟩
    rotate_left
    · omega
    · omega
    subst hpc
    have hcb : c.toUInt8.toNat = c := toUInt8_toNat hc2
    obtain ⟨mx, rx, rx', c', rowx, hloop₂, hrbx, hRx, hsx, hcx, hc1x, hc2x, hix, hrowx, hszx,
        hallx, htx, htabx, hfrx⟩ :=
      ih (k + 1) (by omega) m₂ rj' (row.push c.toUInt8) hR₂ (by omega)
        (by rw [(Fr4.trans hfrj hfr₂).used]; exact hu)
        (by rw [hrow₂, hrowj, hrow, hcj]) (by rw [hcur₂, hcj]; exact hc1)
        (by rw [hcur₂, hcj]; exact hc2) (by rw [Array.size_push]; omega)
        (by
          intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · exact hlt x hx
          · subst hx
            omega) hs₂
    refine ⟨mx, rx, rx', c', rowx, ?_, hrbx, hRx, hsx, hcx, hc1x, hc2x, ?_, hrowx, hszx, hallx,
      ?_, ?_, Fr4.trans (Fr4.trans hfrj hfr₂) hfrx⟩
    · rw [List.range'_succ, List.forIn_cons, hlen]
      rw [hcur₂, hcj] at hloop₂
      simp only [bind, Except.bind]
      exact hloop₂
    · omega
    · rw [htx, ht₂, htj]
    · rw [htabx, htab₂, htabj]

/-! ### One table -/

/-- A fold of minima never exceeds its start. -/
theorem foldl_min_le_init (l : List UInt8) (a : Nat) :
    l.foldl (fun a y => min a y.toNat) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (Nat.min_le_left _ _)

/-- A fold of minima of lengths of at least 1 is at least 1. -/
theorem foldl_min_ge (l : List UInt8) (a : Nat) (h : ∀ x ∈ l, 1 ≤ x.toNat) (ha : 1 ≤ a) :
    1 ≤ l.foldl (fun a y => min a y.toNat) a := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro x hx
      exact h x (List.mem_cons_of_mem _ hx)
    · have := h y (List.mem_cons_self ..)
      omega

/-- The shortest of the lengths of a table is in 1 to 20, as they are. -/
theorem minLen_bounds {row : Array UInt8} (hne : 0 < row.size)
    (h : ∀ x ∈ row.toList, 1 ≤ x.toNat ∧ x.toNat ≤ 20) :
    1 ≤ (tablesOfRow row).minLen ∧ (tablesOfRow row).minLen ≤ 20 := by
  show 1 ≤ row.foldl (fun a l => min a l.toNat) 32 ∧ row.foldl (fun a l => min a l.toNat) 32 ≤ 20
  rw [← Array.foldl_toList]
  cases hl : row.toList with
  | nil =>
    rw [← Array.length_toList, hl] at hne
    exact absurd hne (by simp)
  | cons x l =>
    rw [hl] at h
    refine ⟨foldl_min_ge _ _ (fun y hy => (h y hy).1) (by omega), ?_⟩
    simp only [List.foldl_cons]
    have h1 := foldl_min_le_init l (min 32 x.toNat)
    have h2 := (h x (List.mem_cons_self ..)).2
    omega

/-- One table (`decompress.c:323-379`): from the arm of its first length, the arms read its code
lengths as the body of the loop of `Header.parse` over the tables does, and go on at the next
table's arm or, after the last, at the first symbol. -/
theorem tab_iter {m m₁ : State} {r : BitReader} {size k : Nat}
    {tbls : Array Decompress.Huffman.Tables} (hR : Reads m r) (hu : m.usedBytes.size + 2 = size)
    (hs : HS .coding1 m .mtf1 m₁) :
    ∃ (mx : State) (rx : BitReader) (pcx : Pc) (row : Array UInt8),
      tableBody size k (r, tbls) = .ok (ForInStep.yield (rx, tbls.push (tablesOfRow row))) ∧
      Reads mx rx ∧ HS pcx mx .mtf1 m₁ ∧ row.size = size ∧
      (∀ x ∈ row.toList, 1 ≤ x.toNat ∧ x.toNat ≤ 20) ∧ Fr4 m mx ∧
      ((m.t + 1 < m.nGroups ∧ pcx = .coding1 ∧ mx.t = m.t + 1 ∧
        mx.tables = m.tables.push (tablesOfRow row)) ∨
       (¬ m.t + 1 < m.nGroups ∧ pcx = .mtf1 ∧ mx.tables = m.tables.push (tablesOfRow row) ∧
        mx.nblockMAX = 100000 * m.blockSize100k ∧ mx.groupsUsed = 1 ∧ mx.groupPos = 49 ∧
        mx.unzftab = Array.replicate 256 0 ∧
        mx.mtf = ByteArray.mk ((Array.range 256).map Nat.toUInt8) ∧ mx.tt = #[] ∧
        mx.gSel = m.selector[0]! ∧
        mx.zn = ((m.tables.push (tablesOfRow row))[m.selector[0]!]!).minLen)) := by
  obtain ⟨pc₁, m', ha₁, hs₁⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨v, r₁, bb, bl, p, hr, hv1, hv2, hpc, hm', hR₁⟩ := arm_coding1 hR ha₁
  have hcur : m'.curr = v.toNat := by rw [hm']
  have hi0 : m'.i = 0 := by rw [hm']
  have hrow0 : m'.row = #[] := by rw [hm']
  have hfr0 : Fr4 m m' := by
    rw [hm']
    exact ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩
  have ht0 : m'.t = m.t := by rw [hm']
  have htab0 : m'.tables = m.tables := by rw [hm']
  have hused0 : m'.usedBytes.size + 2 = size := by rw [hfr0.used]; exact hu
  subst hpc
  obtain ⟨mj, rj, rj', c, rowx, hloop, hrb, hRj, hsj, hcj, hc1, hc2, hij, hrowx, hszx, hallx,
      htj, htabj, hfrj⟩ :=
    len_loop size (m.usedBytes.size + 1) 0 (by omega) m' r₁ #[] hR₁ hi0 hused0 hrow0
      (by rw [hcur]; exact hv1) (by rw [hcur]; exact hv2) rfl (by simp) hs₁
  rw [hcur] at hloop
  obtain ⟨pc₂, m₂, ha₂, hs₂⟩ := hs_step hsj (by intro h; cases h)
  obtain ⟨hR₂, hcase⟩ := exit2_arm hRj hrb ha₂
  have hfr := Fr4.trans hfr0 hfrj
  have hbody : tableBody size k (r, tbls) =
      .ok (ForInStep.yield (rj', tbls.push (tablesOfRow rowx))) := by
    unfold tableBody
    refine ok_bind (a := (v, r₁)) hr ?_
    refine ok_bind (a := (rj', c, rowx)) ?_ rfl
    rw [forIn_range, ← hu]
    exact hloop
  have hused : mj.usedBytes.size = m.usedBytes.size := by rw [hfr.used]
  rcases hcase with ⟨hmore, -⟩ | ⟨hlast, hmt, hpc, htab₂, ht₂, hfr₂⟩ |
    ⟨hlast, hmt, -, hpc, htab₂, hnb, hgu, hgp, hun, hmtf, htt, hgs, hzn, hfr₂⟩
  · omega
  · subst hpc
    refine ⟨m₂, rj', _, rowx, hbody, hR₂, hs₂, hszx, hallx, Fr4.trans hfr hfr₂, Or.inl ?_⟩
    rw [hfr.groups, htj, ht0] at hmt
    refine ⟨hmt, rfl, ?_, ?_⟩
    · rw [ht₂, htj, ht0]
    · rw [htab₂, htabj, htab0, hrowx]
  · subst hpc
    refine ⟨m₂, rj', _, rowx, hbody, hR₂, hs₂, hszx, hallx, Fr4.trans hfr hfr₂, Or.inr ?_⟩
    rw [hfr.groups, htj, ht0] at hmt
    refine ⟨hmt, rfl, ?_, ?_, hgu, hgp, hun, hmtf, htt, ?_, ?_⟩
    · rw [htab₂, htabj, htab0, hrowx]
    · rw [hnb, hfr.level]
    · rw [hgs, hfr.selector]
    · rw [hzn, htabj, htab0, hrowx, hfr.selector]

/-! ### The tables -/

/-- The tables so far, and one more whose lengths are in 1 to 20, start at 1 to 20 bits. -/
theorem minLen_push {tbls : Array Decompress.Huffman.Tables} {row : Array UInt8}
    (hne : 0 < row.size) (h : ∀ x ∈ row.toList, 1 ≤ x.toNat ∧ x.toNat ≤ 20)
    (hall : ∀ t ∈ tbls.toList, 1 ≤ t.minLen ∧ t.minLen ≤ 20) :
    ∀ t ∈ (tbls.push (tablesOfRow row)).toList, 1 ≤ t.minLen ∧ t.minLen ≤ 20 := by
  intro t ht
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | ht
  · exact hall t ht
  · subst ht
    exact minLen_bounds hne h

/-- The loop over the tables (`decompress.c:323-379`): from the arm of the first length of the
table `k` (`tbls` holds the `k` tables so far, each starting at 1 to 20 bits), the arms read the
tables as the loop of `Header.parse` over `range' k (n + 1)` does, and reach the first symbol: the
state `m₁` there has the table of the first group chosen. -/
theorem tab_loop {m₁ : State} (g size : Nat) :
    ∀ (n k : Nat), k + n + 1 = g → ∀ (m : State) (r : BitReader)
      (tbls : Array Decompress.Huffman.Tables),
      Reads m r → m.t = k → m.nGroups = g → m.usedBytes.size + 2 = size → m.tables = tbls →
      tbls.size = k → (∀ t ∈ tbls.toList, 1 ≤ t.minLen ∧ t.minLen ≤ 20) →
      HS .coding1 m .mtf1 m₁ →
      ∃ (rx : BitReader) (tblsx : Array Decompress.Huffman.Tables),
        forIn (List.range' k (n + 1)) (r, tbls) (tableBody size) = .ok (rx, tblsx) ∧
        Reads m₁ rx ∧ tblsx.size = g ∧ (∀ t ∈ tblsx.toList, 1 ≤ t.minLen ∧ t.minLen ≤ 20) ∧
        m₁.tables = tblsx ∧ m₁.nblockMAX = 100000 * m.blockSize100k ∧ m₁.groupsUsed = 1 ∧
        m₁.groupPos = 49 ∧ m₁.unzftab = Array.replicate 256 0 ∧
        m₁.mtf = ByteArray.mk ((Array.range 256).map Nat.toUInt8) ∧ m₁.tt = #[] ∧
        m₁.gSel = m.selector[0]! ∧ m₁.zn = (tblsx[m.selector[0]!]!).minLen ∧ Fr4 m m₁ := by
  intro n
  induction n with
  | zero =>
    intro k hk m r tbls hR ht hg hu htab hsz hall hs
    obtain ⟨mx, rx, pcx, row, hbody, hRx, hsx, hrsz, hrall, hfr, hcase⟩ :=
      tab_iter (k := k) (tbls := tbls) hR hu hs
    rcases hcase with ⟨hmore, -⟩ | ⟨hlast, hpc, htab', hnb, hgu, hgp, hun, hmtf, htt, hgs, hzn⟩
    · omega
    · subst hpc
      have hmx : mx = m₁ := hs_mtf1_self hsx
      subst hmx
      refine ⟨rx, tbls.push (tablesOfRow row), ?_, hRx, ?_,
        minLen_push (by omega) hrall hall, ?_, hnb, hgu, hgp, hun, hmtf, htt, hgs, ?_, hfr⟩
      · rw [List.range'_succ, List.forIn_cons, hbody]
        simp only [List.range'_zero, List.forIn_nil, bind, Except.bind, pure, Except.pure]
      · rw [Array.size_push]
        omega
      · rw [htab', htab]
      · rw [hzn, htab]
  | succ n ih =>
    intro k hk m r tbls hR ht hg hu htab hsz hall hs
    obtain ⟨mx, rx, pcx, row, hbody, hRx, hsx, hrsz, hrall, hfr, hcase⟩ :=
      tab_iter (k := k) (tbls := tbls) hR hu hs
    rcases hcase with ⟨hmore, hpc, htx, htabx⟩ | ⟨hlast, -⟩
    swap
    · omega
    subst hpc
    obtain ⟨ry, tblsy, hloop, hRy, hszy, hally, htaby, hnb, hgu, hgp, hun, hmtf, htt, hgs, hzn,
        hfry⟩ :=
      ih (k + 1) (by omega) mx rx (tbls.push (tablesOfRow row)) hRx (by omega)
        (by rw [hfr.groups]; exact hg) (by rw [hfr.used]; exact hu) (by rw [htabx, htab])
        (by rw [Array.size_push]; omega) (minLen_push (by omega) hrall hall) hsx
    refine ⟨ry, tblsy, ?_, hRy, hszy, hally, htaby, ?_, hgu, hgp, hun, hmtf, htt, ?_, ?_,
      Fr4.trans hfr hfry⟩
    · rw [List.range'_succ, List.forIn_cons, hbody]
      simp only [bind, Except.bind]
      exact hloop
    · rw [hnb, hfr.level]
    · rw [hgs, hfr.selector]
    · rw [hzn, hfr.selector]

end Bzip2.Proofs.StreamInvariance.Header.Block.Tab

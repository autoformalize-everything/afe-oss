import Bzip2.Proofs.Stdio.Accept.Map
import Bzip2.Proofs.Stdio.Accept.Tables

/-!
# Stdio proofs: the parser accepts a block header

When the reader has a block magic and `Header.parse` reads the header that follows it, the
parser's arms from `.blkhdr1` go on to the first symbol (`block_steps`; `decompress.c:222-379`).
What they have then is `Header.block_header`'s, so only their going there is proved here:
`parse_inv` takes `Header.parse` apart into its reads and loops, and `front_steps`,
`Map.map_steps` and `Tables` run the arms of each.
-/

namespace Bzip2.Proofs.Stdio.Accept.Block

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Stream
  Bzip2.Oracle.Decompress.Header Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.Stdio.Accept.Bits Bzip2.Proofs.Stdio.Accept.Ends
  Bzip2.Proofs.StreamInvariance.Header.Step Bzip2.Proofs.StreamInvariance.Header.Block.Defs
  Bzip2.Proofs.StreamInvariance.Header.Block.Sel
open Bzip2.Proofs.StreamInvariance.Header.Arms (run_bind run_modify run_gets run_test run_pure)
open Bzip2.Proofs.Decompress.Stream (expectBytes_eq expectWith_nil)

/-- A check that succeeds did not take the branch that fails. -/
theorem ite_inv {ε α : Type} {c : Prop} [Decidable c] {x y : Except ε α} {b : α}
    (h : (if c then x else y) = .ok b) (hx : x ≠ .ok b) : ¬ c ∧ y = .ok b := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact absurd h hx
  · rw [ite_eq_right hc] at h
    exact ⟨hc, h⟩

/-- What `Header.parse` reads when it succeeds: the CRC, the randomisation bit, `origPtr` in
range, the symbol map with a byte in use, two to six tables, the selectors and the code
lengths. -/
theorem parse_inv {level : Nat} {ra r' : BitReader} {hdr : Header}
    (h : parse level ra = .ok (hdr, r')) :
    ∃ (crc : UInt32) (rA : BitReader) (b : Bool) (rB : BitReader) (ptr : UInt32)
      (r₃ r₄ r₅ r₆ r₇ r₈ : BitReader) (ax : Array Bool) (ux : Array UInt8) (g cnt : UInt32)
      (sel : Array Nat) (tbls : Array Bzip2.Oracle.Decompress.Huffman.Tables),
      ra.readBits 32 = .ok (crc, rA) ∧ rA.readBit = .ok (b, rB) ∧
      rB.readBits 24 = .ok (ptr, r₃) ∧ ptr.toNat ≤ 10 + 100000 * level ∧
      forIn [:16] (r₃, Array.replicate 16 false) flagBody = .ok (r₄, ax) ∧
      forIn [:16] (r₄, (#[] : Array UInt8)) (mapBody ax) = .ok (r₅, ux) ∧ ux ≠ #[] ∧
      r₅.readBits 3 = .ok (g, r₆) ∧ 2 ≤ g.toNat ∧ g.toNat ≤ 6 ∧
      r₆.readBits 15 = .ok (cnt, r₇) ∧ 1 ≤ cnt.toNat ∧
      forIn [:cnt.toNat] (r₇, (#[] : Array Nat)) (selBody g.toNat) = .ok (r₈, sel) ∧
      ∃ rz, forIn [:g.toNat] (r₈, (#[] : Array Bzip2.Oracle.Decompress.Huffman.Tables))
        (tableBody (ux.size + 2)) = .ok (rz, tbls) := by
  unfold Bzip2.Oracle.Decompress.Header.parse at h
  replace h := (ite_inv h (by intro h; cases h)).2
  obtain ⟨⟨crc, rA⟩, hcrc, h⟩ := ok_inv h
  obtain ⟨⟨b, rB⟩, hb, h⟩ := ok_inv h
  obtain ⟨⟨ptr, r₃⟩, hptr, h⟩ := ok_inv h
  dsimp only at hb hptr h
  obtain ⟨hle, h⟩ := ite_inv h (by intro h; cases h)
  obtain ⟨⟨r₄, ax⟩, hflags, h⟩ := ok_inv h
  obtain ⟨⟨r₅, ux⟩, hmap, h⟩ := ok_inv h
  dsimp only at hmap h
  obtain ⟨hne, h⟩ := ite_inv h (by intro h; cases h)
  obtain ⟨⟨g, r₆⟩, hg, h⟩ := ok_inv h
  dsimp only at hg h
  obtain ⟨hg6, h⟩ := ite_inv h (by intro h; cases h)
  obtain ⟨⟨cnt, r₇⟩, hcnt, h⟩ := ok_inv h
  dsimp only at hcnt h
  obtain ⟨hc0, h⟩ := ite_inv h (by intro h; cases h)
  obtain ⟨⟨r₈, sel⟩, hsel, h⟩ := ok_inv h
  obtain ⟨pos, -, h⟩ := ok_inv h
  obtain ⟨⟨rz, tbls⟩, htab, -⟩ := ok_inv h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg6
  refine ⟨crc, rA, b, rB, ptr, r₃, r₄, r₅, r₆, r₇, r₈, ax, ux, g, cnt, sel, tbls, hcrc, hb,
    hptr, by omega, hflags, hmap, ?_, hg, by omega, by omega, hcnt, ?_, hsel, rz, htab⟩
  · intro he
    exact hne (by rw [he]; rfl)
  · have : cnt.toNat ≠ 0 := by simpa using hc0
    omega

/-- A byte of the block CRC. -/
theorem bcrc_arm {label next : Pc} (hl : Parser.arm label = Parser.blockCrcByte label next)
    {m : State} {r r' : BitReader} {v : UInt32} (hR : Reads m r)
    (h : r.readBits 8 = .ok (v, r')) :
    ∃ bb bl p, ∃ crc : UInt32,
      Arm label m next { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p, storedBlockCRC := crc } ∧
      Reads { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p, storedBlockCRC := crc } r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads label (by omega) hR h
  refine ⟨bb, bl, p, m.storedBlockCRC <<< 8 ||| v, ?_, hR'.congr rfl rfl rfl rfl rfl⟩
  unfold Arm
  rw [hl]
  unfold Parser.blockCrcByte
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- A byte of `origPtr`, before the last. -/
theorem origPtr_arm {label next : Pc}
    (hl : Parser.arm label = (do Parser.origPtrByte label; pure next)) {m : State}
    {r r' : BitReader} {v : UInt32} (hR : Reads m r) (h : r.readBits 8 = .ok (v, r')) :
    ∃ bb bl p,
      Arm label m next { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        origPtr := m.origPtr * 256 + v.toNat } ∧
      Reads { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        origPtr := m.origPtr * 256 + v.toNat } r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads label (by omega) hR h
  refine ⟨bb, bl, p, ?_, hR'.congr rfl rfl rfl rfl rfl⟩
  unfold Arm
  rw [hl]
  simp only [Parser.origPtrByte, bind_assoc]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- The last byte of the block magic (`decompress.c:235-240`). -/
theorem blkhdr6_arm {m : State} {r r' : BitReader} (hR : Reads m r)
    (h : r.readBits 8 = .ok (0x59, r')) :
    ∃ m', Arm .blkhdr6 m .bcrc1 m' ∧ Reads m' r' ∧ m'.blockSize100k = m.blockSize100k ∧
      m'.inUse16 = m.inUse16 := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads .blkhdr6 (by omega) hR h
  refine ⟨{ m with pc := .blkhdr6, bsBuff := bb, bsLive := bl, pos := p, storedBlockCRC := 0 }, ?_,
    hR'.congr rfl rfl rfl rfl rfl, rfl, rfl⟩
  unfold Arm
  simp only [Parser.arm, Parser.expect, bind_assoc]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- The randomisation bit (`decompress.c:251-253`). -/
theorem randbit_arm {m : State} {r r' : BitReader} {b : Bool} (hR : Reads m r)
    (h : r.readBit = .ok (b, r')) :
    ∃ m', Arm .randbit m .origptr1 m' ∧ Reads m' r' ∧ m'.blockSize100k = m.blockSize100k ∧
      m'.inUse16 = m.inUse16 ∧ m'.origPtr = 0 := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads .randbit (by omega) hR (readBits_of_readBit h)
  refine ⟨{ m with
    pc := .randbit, bsBuff := bb, bsLive := bl, pos := p,
    blockRandomised := ((if b then 1 else 0 : UInt32) == 1), origPtr := 0 }, ?_,
    hR'.congr rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
  unfold Arm
  simp only [Parser.arm]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- The last byte of `origPtr`, which is checked (`decompress.c:259-264`). -/
theorem origPtr3_arm {m : State} {r r' : BitReader} {v : UInt32} (hR : Reads m r)
    (h : r.readBits 8 = .ok (v, r'))
    (hle : m.origPtr * 256 + v.toNat ≤ 10 + 100000 * m.blockSize100k) :
    ∃ m', Arm .origptr3 m .mapping1 m' ∧ Reads m' r' ∧ m'.i = 0 ∧
      m'.blockSize100k = m.blockSize100k ∧ m'.inUse16 = m.inUse16 := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads .origptr3 (by omega) hR h
  refine ⟨{ m with
    pc := .origptr3, bsBuff := bb, bsLive := bl, pos := p,
    origPtr := m.origPtr * 256 + v.toNat, i := 0 }, ?_, hR'.congr rfl rfl rfl rfl rfl, rfl, rfl,
    rfl⟩
  have hbad : ¬ 10 + 100000 * m.blockSize100k < m.origPtr * 256 + v.toNat := by omega
  unfold Arm
  simp only [Parser.arm, Parser.origPtrByte, bind_assoc]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  simp only [run_bind, run_modify, run_test, gt_iff_lt, hbad, decide_false, Bool.false_eq_true,
    ↓reduceIte, run_pure]

/-- The arms from `.blkhdr1` to the first group flag: the block magic, the CRC, the
randomisation bit and `origPtr` (`decompress.c:222-264`). -/
theorem front_steps {m : State} {r r₁ ra rA rB r₃ : BitReader} {crc ptr : UInt32} {b : Bool}
    (hR : Reads m r) (hb0 : r.readByte = .ok (0x31, r₁))
    (hmagic : expectBytes blockMagic r₁ = .ok ra) (hcrc : ra.readBits 32 = .ok (crc, rA))
    (hbit : rA.readBit = .ok (b, rB)) (hptr : rB.readBits 24 = .ok (ptr, r₃))
    (hle : ptr.toNat ≤ 10 + 100000 * m.blockSize100k) :
    ∃ m', Steps .blkhdr1 m .mapping1 m' ∧ Reads m' r₃ ∧ m'.i = 0 ∧
      m'.blockSize100k = m.blockSize100k ∧ m'.inUse16 = m.inUse16 := by
  have h31 : r.readBits 8 = .ok (0x31, r₁) := readBits_of_readByte hb0
  obtain ⟨bb, bl, p, hg, R₁⟩ := getBits_reads .blkhdr1 (by omega) hR h31
  have a₁ : Arm .blkhdr1 m .blkhdr2
      { m with pc := .blkhdr1, bsBuff := bb, bsLive := bl, pos := p } := by
    unfold Arm
    simp only [Parser.arm]
    rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
    rfl
  rw [expectBytes_eq] at hmagic
  have hl : blockMagic.toList = [0x41, 0x59, 0x26, 0x53, 0x59] := rfl
  rw [hl] at hmagic
  obtain ⟨s₂, e₂, h⟩ := expectWith_inv hmagic
  obtain ⟨s₃, e₃, h⟩ := expectWith_inv h
  obtain ⟨s₄, e₄, h⟩ := expectWith_inv h
  obtain ⟨s₅, e₅, h⟩ := expectWith_inv h
  obtain ⟨s₆, e₆, h⟩ := expectWith_inv h
  rw [expectWith_nil] at h
  cases h
  obtain ⟨_, _, _, a₂, R₂⟩ :=
    expect_arm (label := .blkhdr2) (next := .blkhdr3) (err := .dataError) rfl R₁ e₂
  obtain ⟨_, _, _, a₃, R₃⟩ :=
    expect_arm (label := .blkhdr3) (next := .blkhdr4) (err := .dataError) rfl R₂ e₃
  obtain ⟨_, _, _, a₄, R₄⟩ :=
    expect_arm (label := .blkhdr4) (next := .blkhdr5) (err := .dataError) rfl R₃ e₄
  obtain ⟨_, _, _, a₅, R₅⟩ :=
    expect_arm (label := .blkhdr5) (next := .blkhdr6) (err := .dataError) rfl R₄ e₅
  obtain ⟨m₆, a₆, R₆, hlev₆, hin₆⟩ := blkhdr6_arm R₅ e₆
  replace hlev₆ : m₆.blockSize100k = m.blockSize100k := hlev₆
  replace hin₆ : m₆.inUse16 = m.inUse16 := hin₆
  obtain ⟨x₁, y₁, t₁, h₁, hy⟩ := readBits_split (a := 8) (b := 24) (by omega) (by omega)
    (by omega) hcrc
  obtain ⟨x₂, y₂, t₂, h₂, hy⟩ := readBits_split (a := 8) (b := 16) (by omega) (by omega)
    (by omega) hy
  obtain ⟨x₃, x₄, t₃, h₃, h₄⟩ := readBits_split (a := 8) (b := 8) (by omega) (by omega)
    (by omega) hy
  obtain ⟨_, _, _, _, c₁, C₁⟩ := bcrc_arm (label := .bcrc1) (next := .bcrc2) rfl R₆ h₁
  obtain ⟨_, _, _, _, c₂, C₂⟩ := bcrc_arm (label := .bcrc2) (next := .bcrc3) rfl C₁ h₂
  obtain ⟨_, _, _, _, c₃, C₃⟩ := bcrc_arm (label := .bcrc3) (next := .bcrc4) rfl C₂ h₃
  obtain ⟨_, _, _, _, c₄, C₄⟩ := bcrc_arm (label := .bcrc4) (next := .randbit) rfl C₃ h₄
  obtain ⟨mr, ar, Rm, hlevr, hinr, hor⟩ := randbit_arm C₄ hbit
  replace hlevr : mr.blockSize100k = m.blockSize100k := hlevr.trans hlev₆
  replace hinr : mr.inUse16 = m.inUse16 := hinr.trans hin₆
  obtain ⟨u, v, t₄, hu, hv⟩ := readBits_split (a := 8) (b := 16) (by omega) (by omega)
    (by omega) hptr
  obtain ⟨v, w, t₅, hv, hw⟩ := readBits_split (a := 8) (b := 8) (by omega) (by omega)
    (by omega) hv
  have hval : ptr.toNat = (u.toNat * 256 + v.toNat) * 256 + w.toNat := by
    obtain ⟨z, hz, hzv⟩ := Bzip2.Proofs.StreamInvariance.Header.Block.Front.readBits_24 hu hv hw
    rw [hptr, Except.ok.injEq, Prod.mk.injEq] at hz
    rw [hz.1, hzv]
  obtain ⟨_, _, _, o₁, O₁⟩ := origPtr_arm (label := .origptr1) (next := .origptr2) rfl Rm hu
  obtain ⟨_, _, _, o₂, O₂⟩ := origPtr_arm (label := .origptr2) (next := .origptr3) rfl O₁ hv
  obtain ⟨mo, o₃, Rm₃, hi₃, hlev₃, hin₃⟩ := origPtr3_arm O₂ hw (by
    show ((mr.origPtr * 256 + u.toNat) * 256 + v.toNat) * 256 + w.toNat ≤
      10 + 100000 * mr.blockSize100k
    rw [hor, hlevr]
    omega)
  replace hlev₃ : mo.blockSize100k = m.blockSize100k := hlev₃.trans hlevr
  replace hin₃ : mo.inUse16 = m.inUse16 := hin₃.trans hinr
  exact ⟨mo, .head a₁ (.head a₂ (.head a₃ (.head a₄ (.head a₅ (.head a₆ (.head c₁ (.head c₂
    (.head c₃ (.head c₄ (.head ar (.head o₁ (.head o₂ (.head o₃ (.refl _ _)))))))))))))),
    Rm₃, hi₃, hlev₃, hin₃⟩

/-- The arms of a block header that `Header.parse` reads go on to the first symbol. -/
theorem block_steps {m : State} {r r₁ ra r' : BitReader} {level : Nat} {hdr : Header}
    (hR : Reads m r) (hlev : m.blockSize100k = level) (hI : m.inUse16.size = 16)
    (hb0 : r.readByte = .ok (0x31, r₁)) (hmagic : expectBytes blockMagic r₁ = .ok ra)
    (hparse : parse level ra = .ok (hdr, r')) : ∃ m', Steps .blkhdr1 m .mtf1 m' := by
  obtain ⟨crc, rA, b, rB, ptr, r₃, r₄, r₅, r₆, r₇, r₈, ax, ux, g, cnt, sel, tbls, hcrc, hbit,
    hptr, hle, hflags, hmap, hne, hg, hg2, hg6, hcnt, hc1, hsel, rz, htab⟩ := parse_inv hparse
  obtain ⟨m₁, s₁, R₁, hi₁, -, hin₁⟩ :=
    front_steps hR hb0 hmagic hcrc hbit hptr (hlev ▸ hle)
  obtain ⟨m₂, s₂, R₂, hu₂⟩ :=
    Bzip2.Proofs.Stdio.Accept.Map.map_steps R₁ hi₁ (hin₁ ▸ hI) hflags hmap hne
  obtain ⟨bb, bl, p, hgg, G⟩ := getBits_reads .selector1 (by omega) R₂ hg
  have a₁ : Arm .selector1 m₂ .selector2 { m₂ with
      pc := .selector1, bsBuff := bb, bsLive := bl, pos := p, nGroups := g.toNat } := by
    have hbad : ¬ (g < 2 || g > 6) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt,
        UInt32.reduceToNat]
      omega
    unfold Arm
    simp only [Parser.arm]
    rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hgg]
    dsimp only
    rw [ite_eq_right hbad]
    rfl
  have G' : Reads { m₂ with
      pc := .selector1, bsBuff := bb, bsLive := bl, pos := p, nGroups := g.toNat } r₆ :=
    G.congr rfl rfl rfl rfl rfl
  obtain ⟨bb2, bl2, p2, hgc, C⟩ := getBits_reads .selector2 (by omega) G' hcnt
  have a₂ : Arm .selector2 { m₂ with
        pc := .selector1, bsBuff := bb, bsLive := bl, pos := p, nGroups := g.toNat } .selector3
      { m₂ with
        pc := .selector2, bsBuff := bb2, bsLive := bl2, pos := p2, nGroups := g.toNat,
        nSelectors := cnt.toNat, i := 0, j := 0, selectorMtf := #[] } := by
    have hbad : ¬ cnt < 1 := by
      simp only [UInt32.lt_iff_toNat_lt, UInt32.reduceToNat]
      omega
    unfold Arm
    simp only [Parser.arm]
    rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hgc]
    dsimp only
    rw [ite_eq_right hbad]
    rfl
  obtain ⟨n, hn⟩ : ∃ n, cnt.toNat = n + 1 := ⟨cnt.toNat - 1, by omega⟩
  rw [forIn_range] at hsel htab
  rw [show List.range' 0 cnt.toNat = List.range' 0 (n + 1) by rw [hn]] at hsel
  obtain ⟨m₃, s₃, R₃, hgr₃, hns₃, ht₃, -, hu₃⟩ :=
    Bzip2.Proofs.Stdio.Accept.Tables.selectors_steps (g := g.toNat) (cnt := cnt.toNat) hg2 n 0
      (by omega) _ r₇ r₈ #[] sel
      (C.congr (m' := { m₂ with
        pc := .selector2, bsBuff := bb2, bsLive := bl2, pos := p2, nGroups := g.toNat,
        nSelectors := cnt.toNat, i := 0, j := 0, selectorMtf := #[] }) rfl rfl rfl rfl rfl)
      rfl rfl rfl rfl rfl hsel
  obtain ⟨k, hk⟩ : ∃ k, g.toNat = k + 1 := ⟨g.toNat - 1, by omega⟩
  rw [show List.range' 0 g.toNat = List.range' 0 (k + 1) by rw [hk]] at htab
  have hsel0 : 0 < m₃.nSelectors := by
    have hM : 0 < maxSelectors := by decide
    rw [hns₃]
    omega
  have hu : m₃.usedBytes.size + 2 = ux.size + 2 := by
    rw [hu₃]
    show m₂.usedBytes.size + 2 = ux.size + 2
    rw [hu₂]
  obtain ⟨m₄, s₄⟩ :=
    Bzip2.Proofs.Stdio.Accept.Tables.tables_steps g.toNat (ux.size + 2) (by omega) k 0
      (by omega) m₃ r₈ rz #[] tbls R₃ ht₃ hgr₃ hu hsel0 htab
  exact ⟨m₄, Steps.trans s₁ (Steps.trans s₂ (.head a₁ (.head a₂ (Steps.trans s₃ s₄))))⟩

end Bzip2.Proofs.Stdio.Accept.Block

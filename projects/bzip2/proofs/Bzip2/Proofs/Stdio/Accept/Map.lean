import Bzip2.Proofs.Stdio.Accept.Ends

/-!
# Stdio proofs: the parser accepts a block's symbol map

When the loops of `Header.parse` over the 16 group flags and the bytes of the groups in use
succeed, and some byte is in use, the parser's arms from `.mapping1` go on to `.selector1`
(`map_steps`; `decompress.c:265-284`). The two checks on the way are that of an empty map
(`decompress.c:283`), which the arm after the last flag and the arm after the last bit make.
-/

namespace Bzip2.Proofs.Stdio.Accept.Map

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.Stdio.Accept.Bits Bzip2.Proofs.Stdio.Accept.Ends
  Bzip2.Proofs.StreamInvariance.Header.Step Bzip2.Proofs.StreamInvariance.Header.Block.Defs
  Bzip2.Proofs.StreamInvariance.Header.Block.Map
open Bzip2.Proofs.StreamInvariance.Header.Arms (run_bind run_modify run_gets run_test run_pure)

/-! ### The arms -/

/-- The arm of a group flag goes on, unless it is the last and no group is in use. -/
theorem mapping1_arm {m : State} {r r' : BitReader} {b : Bool} (hR : Reads m r)
    (h : r.readBit = .ok (b, r'))
    (hne : ¬ m.i + 1 < 16 → Parser.firstSet (m.inUse16.set! m.i b) 0 < 16) :
    ∃ pc' m', Arm .mapping1 m pc' m' := by
  obtain ⟨bb, bl, p, hg, -⟩ := getBits_reads .mapping1 (by omega) hR (readBits_of_readBit h)
  have hb : ((if b then 1 else 0 : UInt32) == 1) = b := by cases b <;> rfl
  unfold Arm
  simp only [Parser.arm]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  simp only [hb, run_bind, run_modify, run_test]
  by_cases hi : m.i + 1 < 16
  · simp only [hi, decide_true, ↓reduceIte, run_pure]
    exact ⟨_, _, rfl⟩
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, run_bind, run_modify, run_test,
      hne hi, decide_true, run_pure]
    exact ⟨_, _, rfl⟩

/-- The arm of a bit of a group goes on, unless it is the last one and no byte is in use. -/
theorem mapping2_arm {m : State} {r r' : BitReader} {b : Bool} (hR : Reads m r)
    (h : r.readBit = .ok (b, r'))
    (hne : m.j + 1 = 16 → ¬ Parser.firstSet m.inUse16 (m.i + 1) < 16 →
      (if b = true then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes) ≠ #[])
    (hi : m.i < 16) : ∃ pc' m', Arm .mapping2 m pc' m' := by
  obtain ⟨bb, bl, p, hg, -⟩ := getBits_reads .mapping2 (by omega) hR (readBits_of_readBit h)
  have hb : ((if b then 1 else 0 : UInt32) == 1) = b := by cases b <;> rfl
  unfold Arm
  simp only [Parser.arm]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  simp only [hb, run_bind, run_modify, run_test]
  by_cases hj : m.j + 1 = 16
  · simp only [hj, beq_self_eq_true, ↓reduceIte]
    by_cases hf : Parser.firstSet m.inUse16 (m.i + 1) < 16
    · simp only [hf, decide_true, ↓reduceIte, run_pure]
      exact ⟨_, _, rfl⟩
    · have he := hne hj hf
      simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte, Parser.mapDone, run_bind,
        run_gets]
      have : (if b = true then m.usedBytes.push (m.i * 16 + m.j).toUInt8
          else m.usedBytes).isEmpty = false := by
        rw [Array.isEmpty_eq_false_iff]
        exact he
      simp only [this, Bool.false_eq_true, ↓reduceIte, run_pure]
      exact ⟨_, _, rfl⟩
  · have hj' : (m.j + 1 == 16) = false := by simpa using hj
    simp only [hj', Bool.false_eq_true, ↓reduceIte, hi, decide_true, run_pure]
    exact ⟨_, _, rfl⟩

/-! ### The group flags -/

/-- The 16 group flags: from the arm of the flag `k`, the arms read the flags as the loop of
`Header.parse` does and go on at the first group in use. -/
theorem flags_steps :
    ∀ (n k : Nat), k + n + 1 = 16 → ∀ (m : State) (r rx : BitReader) (a ax : Array Bool),
      Reads m r → m.i = k → m.inUse16.size = 16 → a.size = 16 →
      (∀ j, j < k → m.inUse16[j]! = a[j]!) →
      forIn (List.range' k (n + 1)) (r, a) flagBody = .ok (rx, ax) →
      Parser.firstSet ax 0 < 16 →
      ∃ m', Steps .mapping1 m .mapping2 m' ∧ Reads m' rx ∧ m'.i = Parser.firstSet ax 0 ∧
        m'.j = 0 ∧ m'.usedBytes = #[] ∧ m'.inUse16 = ax := by
  intro n
  induction n with
  | zero =>
    intro k hk m r rx a ax hR hi hsz hasz hag hloop hfirst
    subst hi
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · rw [List.range'_succ, List.forIn_cons] at hloop
      simp only [flagBody, hb] at hloop
      cases hloop
    rw [forIn_flag hb, List.range'_zero, List.forIn_nil] at hloop
    cases hloop
    have hax : m.inUse16.set! m.i b = a.set! m.i b :=
      array_ext (by simp [hsz, hasz]) (fun j hj => flags_array (b := b) (by omega) hsz hasz
        hag j (by simp [hsz] at hj; omega))
    obtain ⟨pc', m', ha⟩ := mapping1_arm hR hb (fun _ => hax ▸ hfirst)
    obtain ⟨v, r'', bb, bl, p, hr, hR', hcase⟩ := arm_mapping1 hR ha
    rw [readBits_of_readBit hb, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hv : ((if b then 1 else 0 : UInt32) == 1) = b := by cases b <;> rfl
    simp only [hv] at hcase
    rcases hcase with ⟨h1, -, -⟩ | ⟨-, rfl, -, hm'⟩
    · omega
    subst hm'
    exact ⟨_, .head ha (.refl _ _), hR', by simp only [hax], rfl, rfl, hax⟩
  | succ n ih =>
    intro k hk m r rx a ax hR hi hsz hasz hag hloop hfirst
    subst hi
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · rw [List.range'_succ, List.forIn_cons] at hloop
      simp only [flagBody, hb] at hloop
      cases hloop
    rw [forIn_flag hb] at hloop
    obtain ⟨pc', m', ha⟩ := mapping1_arm hR hb (fun h => by omega)
    obtain ⟨v, r'', bb, bl, p, hr, hR', hcase⟩ := arm_mapping1 hR ha
    rw [readBits_of_readBit hb, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hv : ((if b then 1 else 0 : UInt32) == 1) = b := by cases b <;> rfl
    simp only [hv] at hcase
    rcases hcase with ⟨-, rfl, hm'⟩ | ⟨h1, -, -, -⟩
    swap
    · omega
    have hag' := flags_array (b := b) (by omega) hsz hasz hag
    subst hm'
    obtain ⟨mx, hs, h⟩ := ih (m.i + 1) (by omega) _ r' rx (a.set! m.i b) ax hR' rfl
      (by simp [hsz]) (by simp [hasz]) hag' hloop hfirst
    exact ⟨mx, .head ha hs, h⟩

/-! ### The bytes of the groups in use -/

/-- The 16 bits of a group in use: from the arm of the bit `j`, the arms read them as the loop of
`Header.parse` does and go on at the next group in use, or at the number of tables. -/
theorem group_steps :
    ∀ (n j : Nat), j + n + 1 = 16 → ∀ (m : State) (r rx : BitReader) (ux : Array UInt8),
      Reads m r → m.j = j → m.i < 16 →
      forIn (List.range' j (n + 1)) (r, m.usedBytes) (groupBody m.i) = .ok (rx, ux) →
      (¬ Parser.firstSet m.inUse16 (m.i + 1) < 16 → ux ≠ #[]) →
      ∃ m', Steps .mapping2 m (if m'.i < 16 then .mapping2 else .selector1) m' ∧ Reads m' rx ∧
        m'.usedBytes = ux ∧ m'.i = Parser.firstSet m.inUse16 (m.i + 1) ∧ m'.j = 0 ∧
        m'.inUse16 = m.inUse16 := by
  intro n
  induction n with
  | zero =>
    intro j hj m r rx ux hR hjm hi hloop hne
    have hmj : m.j + 1 = 16 := by omega
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · rw [List.range'_succ, List.forIn_cons] at hloop
      simp only [groupBody, hb] at hloop
      cases hloop
    rw [forIn_group hb, List.range'_zero, List.forIn_nil] at hloop
    cases hloop
    obtain ⟨pc', m', ha⟩ := mapping2_arm hR hb (fun _ h => hjm ▸ hne h) hi
    obtain ⟨v, r'', bb, bl, p, hr, hm', hR', hpc, -⟩ := arm_mapping2 hR ha
    rw [readBits_of_readBit hb, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hmi : m'.i = Parser.firstSet m.inUse16 (m.i + 1) := by rw [hm']; simp [hmj]
    have hmj' : m'.j = 0 := by rw [hm']; simp [hmj]
    have hin : m'.inUse16 = m.inUse16 := by rw [hm']
    have hub : m'.usedBytes =
        if b = true then m.usedBytes.push (m.i * 16 + j).toUInt8 else m.usedBytes := by
      rw [hm', ← hjm]
      cases b <;> rfl
    subst hpc
    exact ⟨m', .head ha (.refl _ _), hR', hub, hmi, hmj', hin⟩
  | succ n ih =>
    intro j hj m r rx ux hR hjm hi hloop hne
    have hmj : ¬ m.j + 1 = 16 := by omega
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · rw [List.range'_succ, List.forIn_cons] at hloop
      simp only [groupBody, hb] at hloop
      cases hloop
    rw [forIn_group hb] at hloop
    obtain ⟨pc', m', ha⟩ := mapping2_arm hR hb (fun h => absurd h hmj) hi
    obtain ⟨v, r'', bb, bl, p, hr, hm', hR', hpc, -⟩ := arm_mapping2 hR ha
    rw [readBits_of_readBit hb, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hmi : m'.i = m.i := by rw [hm']; simp [hmj]
    have hmj' : m'.j = j + 1 := by
      rw [hm']
      show (if m.j + 1 = 16 then 0 else m.j + 1) = j + 1
      simp only [hmj, ↓reduceIte]
      rw [hjm]
    have hin : m'.inUse16 = m.inUse16 := by rw [hm']
    have hub : m'.usedBytes =
        if b = true then m.usedBytes.push (m.i * 16 + j).toUInt8 else m.usedBytes := by
      rw [hm', ← hjm]
      cases b <;> rfl
    have hpc' : pc' = .mapping2 := by rw [hpc, hmi]; simp [hi]
    subst hpc'
    rw [← hub, ← hmi] at hloop
    obtain ⟨mx, hs, hRx, hu, hmix, hmjx, hinx⟩ :=
      ih (j + 1) (by omega) m' r' rx ux hR' hmj' (by rw [hmi]; exact hi) hloop
        (by rw [hin, hmi]; exact hne)
    exact ⟨mx, .head ha hs, hRx, hu, by rw [hmix, hin, hmi], hmjx, hinx.trans hin⟩

/-! ### The groups in use -/

/-- When no group from `k` on is in use, the loop over the groups reads nothing. -/
theorem map_none (ax : Array Bool) :
    ∀ (d k : Nat), k + d = 16 → ¬ Parser.firstSet ax k < 16 → ∀ (r : BitReader)
      (u : Array UInt8), forIn (List.range' k d) (r, u) (mapBody ax) = .ok (r, u) := by
  intro d
  induction d with
  | zero =>
    intro k _ _ r u
    rw [List.range'_zero, List.forIn_nil]
    rfl
  | succ d ih =>
    intro k hk hf r u
    have hfalse : ax[k]! = false := by
      by_contra h
      rw [firstSet_true (by omega) (by simpa using h)] at hf
      omega
    rw [firstSet_false (by omega) hfalse] at hf
    rw [List.range'_succ, List.forIn_cons]
    have hmb : mapBody ax k (r, u) = .ok (ForInStep.yield (r, u)) := by
      simp only [mapBody, hfalse]
      rfl
    rw [hmb]
    exact ih (k + 1) (by omega) hf r u

/-- The loop over the groups: from the arm of the first group in use from `k` on, the arms read
the bytes of the groups in use and go on at the number of tables. -/
theorem groups_steps (ax : Array Bool) :
    ∀ (d k : Nat), k + d = 16 → ∀ (m : State) (r rx : BitReader) (u ux : Array UInt8),
      Reads m r → m.i = Parser.firstSet ax k → m.j = 0 → m.inUse16 = ax → m.usedBytes = u →
      forIn (List.range' k d) (r, u) (mapBody ax) = .ok (rx, ux) → ux ≠ #[] →
      ∃ m', Steps (if m.i < 16 then .mapping2 else .selector1) m .selector1 m' ∧ Reads m' rx ∧
        m'.usedBytes = ux := by
  intro d
  induction d with
  | zero =>
    intro k hk m r rx u ux hR hi _ _ hu hloop _
    have hk16 : k = 16 := by omega
    subst hk16
    have hi16 : m.i = 16 := by rw [hi, firstSet_end (le_refl 16)]
    rw [List.range'_zero, List.forIn_nil] at hloop
    cases hloop
    refine ⟨m, ?_, hR, hu⟩
    simp only [show ¬ m.i < 16 by omega, ↓reduceIte]
    exact .refl _ _
  | succ d ih =>
    intro k hk m r rx u ux hR hi hj hin hu hloop hne
    by_cases hf : ax[k]! = true
    swap
    · have hf' : ax[k]! = false := by simpa using hf
      have hmb : mapBody ax k (r, u) = .ok (ForInStep.yield (r, u)) := by
        simp only [mapBody, hf']
        rfl
      rw [List.range'_succ, List.forIn_cons, hmb] at hloop
      exact ih (k + 1) (by omega) m r rx u ux hR (by rw [hi, firstSet_false (by omega) hf']) hj
        hin hu hloop hne
    have hik : m.i = k := by rw [hi, firstSet_true (by omega) hf]
    have h16 : m.i < 16 := by omega
    rw [List.range'_succ, List.forIn_cons] at hloop
    simp only [mapBody, hf, ↓reduceIte] at hloop
    obtain ⟨s, hs, hloop⟩ := ok_inv hloop
    obtain ⟨⟨r₁, u₁⟩, hgrp, hs⟩ := ok_inv hs
    cases hs
    dsimp only at hloop
    rw [forIn_range, ← hu, ← hik] at hgrp
    obtain ⟨m₁, hs₁, hR₁, hu₁, hi₁, hj₁, hin₁⟩ :=
      group_steps 15 0 (by omega) m r r₁ u₁ hR hj h16 hgrp (fun h => by
        rw [hin, hik] at h
        rw [map_none ax d (k + 1) (by omega) h] at hloop
        cases hloop
        exact hne)
    obtain ⟨m₂, hs₂, hR₂, hu₂⟩ := ih (k + 1) (by omega) m₁ r₁ rx u₁ ux hR₁
      (by rw [hi₁, hin, hik]) hj₁ (hin₁.trans hin) hu₁ hloop hne
    refine ⟨m₂, ?_, hR₂, hu₂⟩
    simp only [h16, ↓reduceIte]
    exact Steps.trans hs₁ hs₂

/-- The symbol map: when the loops of `Header.parse` read one with a byte in use, the arms from
the first group flag go on to the number of tables, with the bytes in use read. -/
theorem map_steps {m : State} {r r₁ r₂ : BitReader} {ax : Array Bool} {ux : Array UInt8}
    (hR : Reads m r) (hi : m.i = 0) (hI : m.inUse16.size = 16)
    (hflags : forIn [:16] (r, Array.replicate 16 false) flagBody = .ok (r₁, ax))
    (hmap : forIn [:16] (r₁, (#[] : Array UInt8)) (mapBody ax) = .ok (r₂, ux)) (hne : ux ≠ #[]) :
    ∃ m', Steps .mapping1 m .selector1 m' ∧ Reads m' r₂ ∧ m'.usedBytes = ux := by
  rw [forIn_range] at hflags hmap
  have hfirst : Parser.firstSet ax 0 < 16 := by
    by_contra h
    rw [map_none ax 16 0 (by omega) h] at hmap
    cases hmap
    exact hne rfl
  obtain ⟨m₁, hs₁, hR₁, hi₁, hj₁, hu₁, hin₁⟩ :=
    flags_steps 15 0 (by omega) m r r₁ (Array.replicate 16 false) ax hR hi hI (by simp)
      (fun j hj => absurd hj (Nat.not_lt_zero j)) hflags hfirst
  obtain ⟨m₂, hs₂, hR₂, hu₂⟩ :=
    groups_steps ax 16 0 (by omega) m₁ r₁ r₂ #[] ux hR₁ hi₁ hj₁ hin₁ hu₁ hmap hne
  refine ⟨m₂, Steps.trans hs₁ ?_, hR₂, hu₂⟩
  have h16 : m₁.i < 16 := by rw [hi₁]; exact hfirst
  simpa only [h16, ↓reduceIte] using hs₂

end Bzip2.Proofs.Stdio.Accept.Map

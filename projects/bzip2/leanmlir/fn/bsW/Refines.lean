import bsW.Steps

/-!
# `bsW` refines the Oracle's `BitWriter.writeBits` (L2)

`bsW_refines` is about `sem X`, the imported program `fn` (`Program.lean`) run by the track's CFG
semantics. The C's bit writer is the `EState` at `p`: the bytes `zbits[0..numZ)` and the top
`bsLive` bits of `bsBuff` (`trial/oracle-map.tsv`); `writer Z buff live` (`Writer.lean`) is the
Oracle's `Bzip2.Oracle.BitIO.BitWriter` that it holds. From a memory where the `EState`'s
fields `zbits`, `numZ`, `bsBuff` and `bsLive` hold `zb`, `Z.length`, `buff` and `live`, and
`zbits[0..numZ)` holds `Z`, the run has no UB and returns (`sem` is UB on a run that never
returns), changes nothing but the bytes `zbits[numZ..numZ + live / 8)` and the fields `numZ`,
`bsBuff` and `bsLive`, and leaves a state whose writer is `(writer Z buff live).writeBits n v`.

The loop `bsNEEDW` (`compress.c:60-66`, nodes 1 and 2) is proved by induction on the number of
bytes it moves, `live / 8` (`loop`); then `compress.c:76-77` (node 3) or-s `v` in.
-/

namespace Bzip2LeanMLIR.Fn.bsW

open LeanMLIR Bzip2LeanMLIR.CFG

set_option maxRecDepth 4000

/-- The bytes from `q` hold `Z`: `zbits[0..Z.length)`, each byte in a live block. -/
def Bytes (s : GlobalState) (q : Pointer) (Z : List UInt8) : Prop :=
  ∀ j (h : j < Z.length), Bits s q.id (8 * (q.offset.toNat + j)) 8 Z[j].toBitVec

/-- The bytes `zbits[0..len)` from `zb` do not overlap the fields `zbits`, `numZ`, `bsBuff` and
`bsLive` of the `EState` at `p` (bytes 80-87, 116-119 and 640-647): different blocks, or
disjoint byte ranges of one block. -/
def Apart (p zb : Pointer) (len : Nat) : Prop :=
  Disj zb.id (8 * zb.offset.toNat) (8 * (zb.offset.toNat + len))
      p.id (8 * (p.offset.toNat + 80)) (8 * (p.offset.toNat + 88)) ∧
    Disj zb.id (8 * zb.offset.toNat) (8 * (zb.offset.toNat + len))
      p.id (8 * (p.offset.toNat + 116)) (8 * (p.offset.toNat + 120)) ∧
    Disj zb.id (8 * zb.offset.toNat) (8 * (zb.offset.toNat + len))
      p.id (8 * (p.offset.toNat + 640)) (8 * (p.offset.toNat + 648))

/-- The arguments `(s, n, v)` of `bsW`: the `EState*` `p`, the `Int32` `n` and the `UInt32`
`v`. -/
def args (p : Pointer) (n : Nat) (v : UInt32) : HVector TyDenote.toType fn.argTys :=
  (show SLLVM.Ptr from .value p) ::ₕ (show LLVM.IntW 32 from .value (BitVec.ofNat 32 n)) ::ₕ
  (show LLVM.IntW 32 from .value v.toBitVec) ::ₕ .nil

theorem length_topBytes (buff : BitVec 32) : ∀ k, (topBytes buff k).length = k
  | 0 => rfl
  | k + 1 => by simp [topBytes, length_topBytes _ k]

/-- A store of byte `Z.length` appends it to the bytes. -/
theorem Bytes.push {s s' : GlobalState} {q : Pointer} {Z : List UInt8} {b : UInt8}
    (hZ : Bytes s q Z)
    (hkeep : ∀ j < Z.length, Bits s q.id (8 * (q.offset.toNat + j)) 8 Z[j]!.toBitVec →
      Bits s' q.id (8 * (q.offset.toNat + j)) 8 Z[j]!.toBitVec)
    (hb : Bits s' q.id (8 * (q.offset.toNat + Z.length)) 8 b.toBitVec) :
    Bytes s' q (Z ++ [b]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hjz : j < Z.length
  · rw [List.getElem_append_left hjz]
    have := hkeep j hjz (by rw [getElem!_pos Z j hjz]; exact hZ j hjz)
    rwa [getElem!_pos Z j hjz] at this
  · have e : j = Z.length := by omega
    subst e
    simpa using hb

/-- **The loop `bsNEEDW`** (`compress.c:60-66`, nodes 1 and 2). From node 1 with `numZ = Z.length`,
`bsBuff = buff` and `bsLive = live`, `live / 8 = m`, the run reaches node 3 (`bb26`) with no UB,
having moved the `m` top bytes of `bsBuff` to `zbits[Z.length..Z.length + m)`: `numZ` is
`Z.length + m`, `bsBuff` is `buff <<< 8 m` and `bsLive` is `live % 8`; nothing else changes. -/
theorem loop (X : Env) (st : St) (p zb : Pointer)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)) (hp : p.offset.toNat + 648 ≤ 2 ^ 64)
    (hzb : zb.id.id < 2 ^ 24) (hzo : zb.offset.toNat < 2 ^ 40) :
    ∀ (m : Nat) (s : GlobalState) (Z : List UInt8) (buff : BitVec 32) (live : Nat),
      live / 8 = m → live < 2 ^ 31 →
      Fields s p zb Z.length buff live → Bytes s zb Z →
      Live s zb (Z.length + m) → Z.length + m < 2 ^ 31 → Apart p zb (Z.length + m) →
      ∃ s', Steps X 1 st s 3 st s' ∧
        Fields s' p zb (Z.length + m) (buff <<< (8 * m)) (live % 8) ∧
        Bytes s' zb (Z ++ topBytes buff m) ∧
        Frame s s' (Written p zb Z.length m)
  | 0, s, Z, buff, live, hm, _, hF, hZ, _, _, _ => by
    have h8 : live < 8 := by omega
    refine ⟨s, Steps.of_step (step1_lt (env X) st s p live h0 hp hF.bsLive h8), ?_, ?_,
      Frame.refl s _⟩
    · rw [Nat.add_zero, Nat.mul_zero, BitVec.shiftLeft_zero, Nat.mod_eq_of_lt h8]
      exact hF
    · rw [topBytes, List.append_nil]
      exact hZ
  | m + 1, s, Z, buff, live, hm, hl, hF, hZ, hR, hnz, hA => by
    have h8 : 8 ≤ live := by omega
    obtain ⟨d80, d116, d640⟩ := hA
    -- the byte `zbits[numZ]` is inside its block
    obtain ⟨u, hu⟩ := hR.bits (off := 8 * (zb.offset.toNat + Z.length)) (w := 8) (by omega)
    have e1 := step1_ge (env X) st s p live h0 hp hF.bsLive hl h8
    obtain ⟨s1, e2, hF1, hb1, hO1, hW1⟩ := step2 (env X) st s p zb Z.length buff live u h0 hp hzb
      hzo hF (by omega) h8 hl hu (d80.mono (by omega) (by omega) le_rfl le_rfl)
      (d116.mono (by omega) (by omega) le_rfl le_rfl)
      (d640.mono (by omega) (by omega) le_rfl le_rfl)
    -- the bytes so far are kept, and the new one appended
    have hZ1 : Bytes s1 zb (Z ++ [topByte buff]) := by
      refine Bytes.push hZ (fun j hj hx => hO1 _ _ _ _ hx (Or.inr (Or.inl (by omega)))
        (d116.mono (by omega) (by omega) le_rfl le_rfl)
        (d640.mono (by omega) (by omega) le_rfl le_rfl)) hb1
    have hlen : (Z ++ [topByte buff]).length = Z.length + 1 := by simp
    obtain ⟨s', R, hF', hZ', hW'⟩ := loop X st p zb h0 hp hzb hzo m s1 (Z ++ [topByte buff])
      (buff <<< (8 : Nat)) (live - 8) (by omega) (by omega) (by rw [hlen]; exact hF1) hZ1
      (by rw [hlen, show Z.length + 1 + m = Z.length + (m + 1) by omega]; exact hR.frame hW1)
      (by rw [hlen]; omega)
      (by rw [hlen, show Z.length + 1 + m = Z.length + (m + 1) by omega]; exact ⟨d80, d116, d640⟩)
    refine ⟨s', (Steps.of_step e1).trans ((Steps.of_step e2).trans R), ?_, ?_, ?_⟩
    · rw [hlen, show Z.length + 1 + m = Z.length + (m + 1) by omega, ← BitVec.shiftLeft_add,
        show 8 + 8 * m = 8 * (m + 1) by omega, show (live - 8) % 8 = live % 8 by omega] at hF'
      exact hF'
    · rw [List.append_assoc, List.singleton_append] at hZ'
      exact hZ'
    · rw [hlen] at hW'
      exact (hW1.mono fun b i h => by
          rcases h with h | h
          · exact Or.inl ⟨h.1, h.2.1, by omega⟩
          · exact Or.inr h).trans
        (hW'.mono fun b i h => by
          rcases h with h | h
          · exact Or.inl ⟨h.1, by omega, by omega⟩
          · exact Or.inr h)

/-- **`bsW` computes the Oracle's `BitWriter.writeBits`.**

Let `p` point at an `EState` whose fields `zbits`, `numZ`, `bsBuff` and `bsLive` hold the
pointer `zb`, the `Int32` `Z.length`, the bits `buff` and the `Int32` `live`, and let
`zbits[0..numZ)` hold the bytes `Z`. Assume, as `BZ2_bsInitWrite` (`compress.c:37-41`) and every
`bsW` leave them, `live ≤ 32` and the bits of `bsBuff` below its `live` top ones zero; that
`zbits[0..numZ + live / 8)` lies in a live block, does not overlap the four fields, and
`numZ + live / 8 < 2^31`; that `zb` has an encoding (block id `< 2^24`, offset `< 2^40`) and
the `EState`'s first 648 bytes do not pass `2^64`; and that `1 ≤ live % 8 + n ≤ 32` and
`v < 2^n` (every call in `compress.c` has `1 ≤ n ≤ 24` and `v < 2^n`). Then the imported
function returns, without UB, a memory `s'` in which
* the fields hold `zb`, `Z'.length`, `buff'` and `live'` and `zbits[0..numZ)` holds `Z'`, again
  with `live' ≤ 32` and the bits of `buff'` below its top `live'` zero;
* nothing changed but `zbits[numZ..numZ + live / 8)` and the fields `numZ`, `bsBuff` and
  `bsLive` (`Frame`: the same allocator and blocks, live ones with the same length and bits);
* the Oracle's writer of the new state is `writeBits n v` of the old one's:
  `writer Z' buff' live' = (writer Z buff live).writeBits n v`;
* and `live' = live % 8 + n`, `Z'.length = Z.length + live / 8`. -/
theorem bsW_refines (X : Env) (s : GlobalState) (p zb : Pointer) (Z : List UInt8)
    (buff : BitVec 32) (live n : Nat) (v : UInt32)
    (hF : Fields s p zb Z.length buff live) (hZ : Bytes s zb Z)
    (hp : p.offset.toNat + 648 ≤ 2 ^ 64) (hzb : zb.id.id < 2 ^ 24)
    (hzo : zb.offset.toNat < 2 ^ 40)
    (hroom : Live s zb (Z.length + live / 8)) (hnz : Z.length + live / 8 < 2 ^ 31)
    (hA : Apart p zb (Z.length + live / 8))
    (hl : live ≤ 32) (hlow : buff.toNat % 2 ^ (32 - live) = 0)
    (hn1 : 1 ≤ live % 8 + n) (hn : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    ∃ s' Z' buff' live',
      (sem X (args p n v) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      Fields s' p zb Z'.length buff' live' ∧ Bytes s' zb Z' ∧
      live' ≤ 32 ∧ buff'.toNat % 2 ^ (32 - live') = 0 ∧
      Frame s s' (Written p zb Z.length (live / 8)) ∧
      writer Z' buff' live' = (writer Z buff live).writeBits n v ∧
      live' = live % 8 + n ∧ Z'.length = Z.length + live / 8 := by
  -- the entry state: the arguments in slots 0 to 2
  have h0 : fn.init (env X) (args p n v) 0 = (PoisonOr.value p : SLLVM.Ptr) := rfl
  have h1 : fn.init (env X) (args p n v) 1 =
      (PoisonOr.value (BitVec.ofNat 32 n) : LLVM.IntW 32) := rfl
  have h2 : fn.init (env X) (args p n v) 2 = (PoisonOr.value v.toBitVec : LLVM.IntW 32) := rfl
  -- `compress.c:60-66`: the loop
  obtain ⟨s1, R1, hF1, hZ1, hW1⟩ := loop X (fn.init (env X) (args p n v)) p zb h0 hp hzb hzo
    (live / 8) s Z buff live rfl (by omega) hF hZ hroom hnz hA
  -- `compress.c:76-77`
  obtain ⟨s2, e3, hB2, hL2, hO2, hW2⟩ := step3 (env X) (fn.init (env X) (args p n v)) s1 p n
    v.toBitVec (buff <<< (8 * (live / 8))) (live % 8) h0 h1 h2 hp hF1.bsBuff hF1.bsLive
    (by omega) hn1 hn
  have hlen : (Z ++ topBytes buff (live / 8)).length = Z.length + live / 8 := by
    rw [List.length_append, length_topBytes]
  obtain ⟨d80, d116, d640⟩ := hA
  refine ⟨s2, Z ++ topBytes buff (live / 8),
    buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n), live % 8 + n,
    ?_, ?_, ?_, by omega, low_or _ _ _ _ hn (low_loop buff live hl hlow), ?_,
    writer_bsW Z buff live n v hl hlow hn hv, rfl, hlen⟩
  · -- the run: node 0, the loop, node 3, `ret`
    obtain ⟨k, hk⟩ := (Steps.of_step (step0 (env X) (fn.init (env X) (args p n v)) s)).trans
      (R1.trans (Steps.of_step e3))
    apply Fn.run_of_runFuel (env X) fn (args p n v) s s2 (k + 1)
    rw [hk 1]
    exact runFuel_ret 0 _ s2
  · rw [hlen]
    exact ⟨hO2 _ _ _ _ hF1.zbits (Disj.of_le (by omega)),
      hO2 _ _ _ _ hF1.numZ (Disj.of_le (by omega)), hB2, hL2⟩
  · intro j hj
    rw [hlen] at hj
    exact hO2 _ _ _ _ (hZ1 j (by rw [hlen]; exact hj))
      (d640.mono (by omega) (by omega) le_rfl le_rfl)
  · exact hW1.trans (hW2.mono fun b i h => Or.inr (Or.inr h))

end Bzip2LeanMLIR.Fn.bsW

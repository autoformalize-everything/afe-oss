import fn.BZ2_decompress.StateMapping1
import fn.BZ2_decompress.TablesStraight

/-!
# The arm `mapping2`: the fine symbol map, and `makeMaps_d`

`decompress.c:276-284`: one bit of the fine map of the sixteen values from `16 * i`. After bit
15 the next `i` with `inUse16[i]` is searched (`Mapping1.search_run`). After the last one
`makeMaps_d` collects the bytes in use; none is `BZ_DATA_ERROR`, else the label is `selector1`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Mapping2

/-! ## The blocks -/

theorem loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (.g0 (.bb1965 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i))
      (.g0 (.bb1969 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i))
      (.g0 (.bb1981 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i))
      (.g0 (.bb1988 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i))
      (.g0 (.bb2023 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i))
      (.g0 (.bb2029 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm x.j x.i))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `inUse[i * 16 + j] = True` (`decompress.c:280`). -/
def setBlock (L : Layout) (x : Locals) (j i : Bits 32) : Label :=
  .g0 (.bb2033 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm j i)

/-- `j++`. -/
def incBlock (L : Layout) (x : Locals) (j i : Bits 32) : Label :=
  .g0 (.bb2040 L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm j i)

/-- The test `j < 16`. -/
def headBlock (L : Layout) (x : Locals) (j i : Bits 32) : Label :=
  .g0 (.bb1960 j i L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm)

open Straight (slt_nat)
open Coding2 (n32 sext_index add_one Runs)

theorem inc_step (E : Env) (L : Layout) (x : Locals) (j : Nat) (hj : j < 16) (i : Bits 32)
    (m : Mem) :
    (step E (incBlock L x (n32 j) i)).run m = .ok (.jump (headBlock L x (n32 (j + 1)) i), m) := by
  have a0 := add_one j (by omega) m
  show (bb2040 E L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm (n32 j) i).run m = _
  unfold bb2040
  simp only [run_bind, a0, run_pure]
  rfl

theorem head_step (E : Env) (L : Layout) (x : Locals) (j : Nat) (hj : j ≤ 16) (i : Bits 32)
    (m : Mem) :
    (step E (headBlock L x (n32 j) i)).run m = .ok (.jump
      (if j < 16 then labelBlock L { x with j := n32 j, i := i } .mapping2
        else Mapping1.skipBlock L x (n32 j) i), m) := by
  have c : BitVec.slt (BitVec.ofNat 32 j) 16 = decide (j < 16) :=
    slt_nat j 16 (by omega) (by omega)
  show (bb1960 E (n32 j) i L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
    x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm).run m = _
  unfold bb1960
  simp only [run_bind, Bits.slt_ofBitVec, c, Bits.run_branch]
  by_cases h : j < 16
  · rw [ite_eq_left h, decide_eq_true h]
    rfl
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

theorem skip_step (E : Env) (L : Layout) (x : Locals) (jv : Bits 32) (i : Nat) (hi : i < 16)
    (m : Mem) :
    (step E (Mapping1.skipBlock L x jv (n32 i))).run m =
      .ok (.jump (Mapping1.searchBlock L x jv (n32 (i + 1))), m) := by
  have a0 := add_one i (by omega) m
  show (bb2044 E jv (n32 i) L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
    x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
    x.gMinlen x.gLimit x.gBase x.gPerm).run m = _
  unfold bb2044
  simp only [run_bind, a0, run_pure]
  rfl

theorem set_step (E : Env) (L : Layout) (x : Locals) (j i : Nat) (hj : j < 16) (hi : i < 16)
    (m : Mem) (hD : Reg m L.db L.d 64144) :
    (step E (setBlock L x (n32 j) (n32 i))).run m =
      .ok (.jump (incBlock L x (n32 j) (n32 i)),
        putBytes m L.db (L.d + 3196 + (i * 16 + j)) [boolByte true]) := by
  have g0 : (gep L.dp [3196]).run m = .ok (.mem L.db ((L.d : Int) + 3196), m) :=
    run_gep1 hD 3196 (by omega) (by omega) (by omega) (by omega)
  have mul0 : (mul true false (n32 i) (Bits.ofBitVec (16 : BitVec 32))).run m =
      .ok (n32 (i * 16), m) := by
    rw [run_mul (by
      intro _
      rw [show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, BitVec.smulOverflow,
        Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 i (by omega),
        show (BitVec.ofNat 32 16).toInt = 16 by decide]
      simp; omega) (by simp)]
    unfold n32
    rw [BitVec.ofNat_mul]
    rfl
  have a0 : (add true false (n32 (i * 16)) (n32 j)).run m = .ok (n32 (i * 16 + j), m) := by
    rw [run_add_nsw (sadd_small _ _ (by omega) (by omega))]
    unfold n32
    rw [BitVec.ofNat_add]
  have g1 : (gep (.mem L.db ((L.d : Int) + 3196)) [((i * 16 + j : Nat) : Int)]).run m =
      .ok (.mem L.db ((L.d : Int) + 3196 + (i * 16 + j : Nat)), m) :=
    run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
  have s0 : (store (Bits.ofBitVec (1 : BitVec 8))
      (.mem L.db ((L.d : Int) + 3196 + (i * 16 + j : Nat))) 1).run m =
      .ok ((), putBytes m L.db (L.d + 3196 + (i * 16 + j)) [boolByte true]) :=
    run_store8 (k := L.d + 3196 + (i * 16 + j)) hD (by omega) (by omega) (by omega)
  show (bb2033 E L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm (n32 j) (n32 i)).run m = _
  unfold bb2033
  simp only [run_bind, g0, mul0, a0, sext_index (i * 16 + j) (by omega), g1, s0,
    run_pure]
  rfl

/-! ## The bytes in use -/

/-- The bytes `makeMaps_d` and the arm write: `nInUse`, `inUse`, `inUse16` and `seqToUnseq`
(`bzlib_private.h:394-397`). -/
def MapsW (L : Layout) : Nat → Nat → Prop := Bytes L.db (L.d + 3192) 532

theorem keep_maps {L : Layout} {m m' : Mem} (F : Frame (MapsW L) m m') {o : Nat} {bs : List Byte}
    (h : At m L.db o bs) (ho : o + bs.length ≤ L.d + 3192 ∨ L.d + 3724 ≤ o) : At m' L.db o bs := by
  refine F.at_ h fun k k1 k2 c => ?_
  obtain ⟨_, c2, c3⟩ := c
  omega

theorem core_maps {L g s m m'} (h : Core L g s m) (F : Frame (MapsW L) m m') : Core L g s m' := by
  have keepE : ∀ o p, At m L.db (L.d + o) (encodePtr p) → o + 8 ≤ 3192 →
      At m' L.db (L.d + o) (encodePtr p) := fun o p h h1 =>
    keep_maps F h (by rw [encodePtr_length]; omega)
  have keepI : ∀ o (v : BitVec 32), At m L.db (L.d + o) (encode 32 v) → o + 4 ≤ 3192 →
      At m' L.db (L.d + o) (encode 32 v) := fun o v h h1 =>
    keep_maps F h (by rw [enc32_length]; omega)
  exact ⟨F.reg h.dreg, F.reg h.sreg, F.reg h.preg, h.dalign, h.salign, h.talign, h.ds, h.pd, h.ps,
    fun a => ⟨F.reg (h.ttReg a).1, (h.ttReg a).2⟩, fun a => ⟨F.reg (h.llReg a).1, (h.llReg a).2⟩,
    fun a => ⟨F.reg (h.ll4Reg a).1, (h.ll4Reg a).2⟩,
    h.frame_ll4 F (by
      intro b k hw
      left
      unfold MapsW Bytes at hw
      unfold Bytes
      omega),
    keep_maps F h.strm (Or.inl (by rw [encodePtr_length]; omega)),
    keepI _ _ h.currBlockNo (by omega), keepI _ _ h.verbosity (by omega),
    keepI _ _ h.combinedCRC (by omega),
    keep_maps F h.small (Or.inl (by simp only [List.length_singleton]; omega)),
    keepE _ _ h.tt (by omega), keepE _ _ h.ll16 (by omega), keepE _ _ h.ll4 (by omega)⟩

theorem reader_maps {L g s m m'} (h : Reader L g s m) (hc : Core L g s m)
    (F : Frame (MapsW L) m m') : Reader L g s m' := by
  have hds := hc.ds
  unfold Disj at hds
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := c
    omega
  refine
    { buff := keep_maps F h.buff (Or.inl (by rw [enc32_length]; omega)),
      live := keep_maps F h.live (Or.inl (by rw [enc32_length]; omega)),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  have := hi.d
  obtain ⟨c1, c2, c3⟩ := c
  simp only [Disj, List.length_singleton] at this j2
  omega

/-- Two strictly increasing lists with the same members are equal. -/
theorem sorted_ext {a b : List Nat} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (h : ∀ v, v ∈ a ↔ v ∈ b) : a = b := by
  have na : a.Nodup := ha.imp fun h => Nat.ne_of_lt h
  have nb : b.Nodup := hb.imp fun h => Nat.ne_of_lt h
  exact ((List.perm_ext_iff_of_nodup na nb).mpr h).eq_of_pairwise
    (fun x y _ _ h1 h2 => absurd h1 (Nat.lt_asymm h2)) ha hb

/-- The bytes in use, as `makeMaps_d` lists them. -/
theorem used_list (u : Array UInt8) (hu : Increasing u) :
    Fn.makeMaps_d.usedUpTo (fun k => if u.contains k.toUInt8 then 1 else 0) 256 =
      u.toList.map UInt8.toNat := by
  unfold Fn.makeMaps_d.usedUpTo
  refine sorted_ext (List.Pairwise.filter _ List.pairwise_lt_range) ?_ fun v => ?_
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hb' : b < u.size := by simpa using hb
    have := hu a b hab hb'
    rw [getElem!_pos u a (by omega), getElem!_pos u b hb'] at this
    simpa using this
  · simp only [List.mem_filter, List.mem_range, List.mem_map, Array.mem_toList_iff]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨v.toUInt8, ?_, ?_⟩
      · by_contra c
        rw [ite_eq_right (by simpa using c)] at h
        exact absurd h (by decide)
      · simp [Nat.mod_eq_of_lt hv]
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.toNat_lt, ?_⟩
      have : u.contains b.toNat.toUInt8 = true := by simpa using hb
      rw [ite_eq_left this]
      rfl

theorem increasing_size (u : Array UInt8) (hu : Increasing u) : u.size ≤ 256 := by
  have low : ∀ k < u.size, k ≤ u[k]!.toNat := by
    intro k
    induction k with
    | zero => omega
    | succ n ih =>
      intro h
      have := ih (by omega)
      have := hu n (n + 1) (by omega) h
      omega
  by_contra c
  have := low 256 (by omega)
  have := u[256]!.toNat_lt
  omega

/-! ## `makeMaps_d` (`decompress.c:282-284`) -/

/-- After the last bit of the map: `makeMaps_d`, the test of `nInUse` and `alphaSize`. -/
theorem maps_run (E : Env) (callees : Callees E) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hc : Core L g s m) (hroom : StackRoom E m 0)
    (hinc : Increasing s.usedBytes)
    (hbits : ∀ k < 256, At m L.db (L.d + 3196 + k) [boolByte (s.usedBytes.contains k.toUInt8)])
    (jv k : Bits 32) :
    ∃ m', Frame (MapsW L) m m' ∧
      (∀ i < s.usedBytes.size, At m' L.db (L.d + 3468 + i) [.val s.usedBytes[i]!.toBitVec]) ∧
      At m' L.db (L.d + 3192) (encode 32 (BitVec.ofNat 32 s.usedBytes.size)) ∧
      ∃ c ≤ 2, ∀ fuel,
        (Step.run (step E) (fuel + c) (Mapping1.mapsBlock L x jv k)).run m =
          (Step.run (step E) fuel
            (if s.usedBytes.size = 0 then
              exitBlock L { x with i := k, j := jv } (BitVec.ofInt 32 (-4))
            else labelBlock L
              { x with alphaSize := n32 (s.usedBytes.size + 2), j := jv, i := k }
              .selector1)).run m' := by
  obtain ⟨o, ho, hlive, hw, hsize⟩ := hc.dreg
  obtain ⟨u, hudef⟩ : ∃ u : Nat → BitVec 8,
      u = fun k => if s.usedBytes.contains k.toUInt8 then 1 else 0 := ⟨_, rfl⟩
  have hu : ∀ i < 256, o.bytes[L.d + 3196 + i]! = .val (u i) := by
    intro i hi
    obtain ⟨o', ho', hs', hb⟩ := hbits i hi
    rw [ho, Option.some.injEq] at ho'
    subst ho'
    have := hb 0 (by simp)
    rw [getElem!_def]
    simp only [Nat.add_zero] at this
    rw [this, hudef]
    rfl
  have hyps : Fn.makeMaps_d.Hyps m L.db L.d o u :=
    ⟨ho, hlive, hw, hc.dalign, by omega, hu⟩
  have call := callees.makeMaps m L.db L.d o u hroom hyps
  obtain ⟨n, hn⟩ : ∃ n, n = s.usedBytes.size := ⟨_, rfl⟩
  have hn256 : n ≤ 256 := hn ▸ increasing_size _ hinc
  have list : Fn.makeMaps_d.usedUpTo u 256 = s.usedBytes.toList.map UInt8.toNat := by
    rw [hudef]
    exact used_list _ hinc
  obtain ⟨seq, hseq⟩ : ∃ seq, seq = Fn.makeMaps_d.seqBytes (s.usedBytes.toList.map UInt8.toNat) :=
    ⟨_, rfl⟩
  have seqlen : seq.length = n := by
    rw [hseq, hn]
    simp [Fn.makeMaps_d.seqBytes]
  set m1 := putBytes m L.db (L.d + 3468) seq with hm1
  set m2 := putBytes m1 L.db (L.d + 3192) (encode 32 (BitVec.ofNat 32 n)) with hm2
  have after_eq : Fn.makeMaps_d.after m L.db L.d o u = m2 := by
    refine Array.ext_getElem? fun i => ?_
    rw [hm2, putBytes_get?, hm1, putBytes_get?]
    unfold Fn.makeMaps_d.after
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases ei : L.db = i
    · subst ei
      have hlt : L.db < m.size := (Array.getElem?_eq_some_iff.mp ho).1
      simp only [↓reduceIte, hlt, ho, Option.map_some, list]
      simp only [Fn.makeMaps_d.bytesAt, ← hseq, List.length_map, Array.length_toList, ← hn]
    · rw [ite_eq_right ei]
      cases m[i]? <;> simp [Ne.symm ei]
  rw [after_eq] at call
  have hD1 : Reg m1 L.db L.d 64144 := Reg.put hc.dreg
  have hD2 : Reg m2 L.db L.d 64144 := Reg.put hD1
  have F1 : Frame (MapsW L) m m1 := (Frame.refl _ _).put fun j j1 j2 => by
    rw [seqlen] at j2
    exact ⟨rfl, by omega, by omega⟩
  have F2 : Frame (MapsW L) m m2 := F1.put fun j j1 j2 => by
    rw [enc32_length] at j2
    exact ⟨rfl, by omega, by omega⟩
  have atn : At m2 L.db (L.d + 3192) (encode 32 (BitVec.ofNat 32 n)) :=
    at_put (hD1.sub (o' := L.d + 3192) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have atseq : At m2 L.db (L.d + 3468) seq := by
    refine (at_put (hc.dreg.sub (o' := L.d + 3468) (n' := n) (by omega) (by omega))
      (by omega)).put ?_
    simp only [Disj, enc32_length]
    omega
  refine ⟨m2, F2, fun i hi => ?_, hn ▸ atn, ?_⟩
  · obtain ⟨o', h1, h2, h3⟩ := atseq
    refine ⟨o', h1, by simp only [List.length_singleton]; omega, fun t ht => ?_⟩
    obtain rfl : t = 0 := by simpa using ht
    have e := h3 i (by omega)
    rw [Nat.add_zero, e, hseq]
    have hi' : i < s.usedBytes.size := hi
    simp [Fn.makeMaps_d.seqBytes, hi', getElem!_pos]
  have g0 : (gep L.dp [3192]).run m2 = .ok (.mem L.db ((L.d : Int) + 3192), m2) :=
    run_gep1 hD2 3192 (by omega) (by omega) (by omega) (by omega)
  have l0 : (load 32 (.mem L.db ((L.d : Int) + 3192)) 8).run m2 =
      .ok (n32 n, m2) :=
    run_load32 (k := L.d + 3192) hD2 (by omega) atn (by have := hc.dalign; omega)
  have call' : (E.call "makeMaps_d" [.ptr L.dp]).run m = .ok (.void, m2) := call
  have zero : BitVec.ofNat 32 n == (0 : BitVec 32) ↔ n = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp; omega
  have first : (step E (Mapping1.mapsBlock L x jv k)).run m = .ok (.jump
      (if n = 0 then exitBlock L { x with i := k, j := jv } (BitVec.ofInt 32 (-4))
        else .g0 (.bb2051 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
          x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
          x.gLimit x.gBase x.gPerm jv k)), m2) := by
    show (bb2046 E L.dp L.pp x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
      x.gLimit x.gBase x.gPerm jv k).run m = _
    unfold bb2046
    simp only [run_bind, call', g0, l0, Bits.eq_ofBitVec, Bits.run_branch]
    by_cases z : n = 0
    · rw [ite_eq_left z, zero.mpr z]
      rfl
    · rw [ite_eq_right z, Bool.eq_false_iff.mpr (mt zero.mp z)]
      rfl
  rw [← hn]
  by_cases z : n = 0
  · refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ, first, ite_eq_left z, ite_eq_left z]
  · have a0 : (add true false (n32 n) (Bits.ofBitVec (2 : BitVec 32))).run m2 =
        .ok (n32 (n + 2), m2) := by
      rw [run_add_nsw (by
        rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl]
        exact sadd_small n 2 (by omega) (by omega))]
      unfold n32
      rw [BitVec.ofNat_add]
      rfl
    have second : (step E (.g0 (.bb2051 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo
          x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
          x.gMinlen x.gLimit x.gBase x.gPerm jv k))).run m2 = .ok (.jump (labelBlock L
            { x with alphaSize := n32 (n + 2), j := jv, i := k } .selector1), m2) := by
      show (bb2051 E L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
        x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
        x.gLimit x.gBase x.gPerm jv k).run m2 = _
      unfold bb2051
      simp only [run_bind, g0, l0, a0, run_pure]
      rfl
    refine ⟨2, by omega, fun fuel => ?_⟩
    rw [ite_eq_right z, show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, first,
      ite_eq_right z]
    dsimp only
    rw [run_step_succ, second]

/-! ## The Oracle's side -/

/-- The bytes in use after the bit of value `n`. -/
def pushed (u : Array UInt8) (b : Bool) (n : Nat) : Array UInt8 :=
  if b then u.push n.toUInt8 else u

/-- What `Parser.arm` does after the bit of `mapping2`. -/
theorem after_bit (t : PState) (uc : UInt32) (hi : t.i < 16) :
    (Next.label <$> (do
        modify fun m =>
          let usedBytes :=
            if uc == 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes
          if m.j + 1 == 16 then { m with usedBytes, i := firstSet m.inUse16 (m.i + 1), j := 0 }
          else { m with usedBytes, j := m.j + 1 }
        if (← Machine.test fun m => m.i < 16) then pure Pc.mapping2 else mapDone) :
          OM Next).run.run t =
      let used := pushed t.usedBytes (uc == 1) (t.i * 16 + t.j)
      if t.j + 1 = 16 then
        let t' := { t with usedBytes := used, i := firstSet t.inUse16 (t.i + 1), j := 0 }
        if firstSet t.inUse16 (t.i + 1) < 16 then (.ok (.label .mapping2), t')
        else if used.size = 0 then (.error .dataError, t')
        else (.ok (.label .selector1), t')
      else (.ok (.label .mapping2), { t with usedBytes := used, j := t.j + 1 }) := by
  dsimp only
  have eu : (if (uc == 1) = true then t.usedBytes.push (t.i * 16 + t.j).toUInt8
      else t.usedBytes) = pushed t.usedBytes (uc == 1) (t.i * 16 + t.j) := rfl
  obtain ⟨used, hused⟩ : ∃ u, u = pushed t.usedBytes (uc == 1) (t.i * 16 + t.j) := ⟨_, rfl⟩
  rw [← hused] at eu ⊢
  by_cases hj : t.j + 1 = 16
  · rw [ite_eq_left hj]
    obtain ⟨a, ea⟩ : ∃ a : PState,
        a = { t with usedBytes := used, i := firstSet t.inUse16 (t.i + 1), j := 0 } := ⟨_, rfl⟩
    have step1 : (Next.label <$> (do
        modify fun m =>
          let usedBytes :=
            if uc == 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes
          if m.j + 1 == 16 then { m with usedBytes, i := firstSet m.inUse16 (m.i + 1), j := 0 }
          else { m with usedBytes, j := m.j + 1 }
        if (← Machine.test fun m => m.i < 16) then pure Pc.mapping2 else mapDone) :
          OM Next).run.run t =
        (Next.label <$> (if decide (a.i < 16) then pure Pc.mapping2 else mapDone) :
          OM Next).run.run a := by
      have e : (if t.j + 1 == 16 then
          { t with usedBytes := used, i := firstSet t.inUse16 (t.i + 1), j := 0 }
          else { t with usedBytes := used, j := t.j + 1 }) = a := by
        rw [ea, ite_eq_left (by simpa using hj)]
      rw [← e, ← eu]
      rfl
    rw [step1, ← ea, show firstSet t.inUse16 (t.i + 1) = a.i by rw [ea],
      show used = a.usedBytes by rw [ea]]
    by_cases c : a.i < 16
    · rw [ite_eq_left c, decide_eq_true c]
      rfl
    rw [ite_eq_right c, decide_eq_false c]
    have e : (Next.label <$> (if false = true then pure Pc.mapping2 else mapDone) :
        OM Next).run.run a = (Next.label <$> (if a.usedBytes.isEmpty then
          Machine.stop .dataError else pure Pc.selector1) : OM Next).run.run a := rfl
    rw [e]
    by_cases z : a.usedBytes.size = 0
    · have : a.usedBytes.isEmpty = true := by simpa using z
      rw [ite_eq_left z, this]
      rfl
    · have : a.usedBytes.isEmpty = false := by simpa using z
      rw [ite_eq_right z, this]
      rfl
  · rw [ite_eq_right hj]
    obtain ⟨a, ea⟩ : ∃ a : PState, a = { t with usedBytes := used, j := t.j + 1 } := ⟨_, rfl⟩
    have e : (if t.j + 1 == 16 then
        { t with usedBytes := used, i := firstSet t.inUse16 (t.i + 1), j := 0 }
        else { t with usedBytes := used, j := t.j + 1 }) = a := by
      rw [ea, ite_eq_right (by simpa using hj)]
    rw [← ea]
    have step1 : (Next.label <$> (do
        modify fun m =>
          let usedBytes :=
            if uc == 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes
          if m.j + 1 == 16 then { m with usedBytes, i := firstSet m.inUse16 (m.i + 1), j := 0 }
          else { m with usedBytes, j := m.j + 1 }
        if (← Machine.test fun m => m.i < 16) then pure Pc.mapping2 else mapDone) :
          OM Next).run.run t =
        (Next.label <$> (if decide (a.i < 16) then pure Pc.mapping2 else mapDone) :
          OM Next).run.run a := by
      rw [← e, ← eu]
      rfl
    rw [step1, show a.i = t.i by rw [ea], decide_eq_true hi]
    rfl

theorem firstSet_ge (a : Array Bool) : ∀ n i, i + n = 16 →
    i ≤ firstSet a i ∧ firstSet a i ≤ 16 := by
  intro n
  induction n with
  | zero =>
    intro i h
    obtain rfl : i = 16 := by omega
    have : firstSet a 16 = 16 := by rw [firstSet]; rfl
    omega
  | succ n ih =>
    intro i h
    rw [firstSet, ite_eq_left (by omega)]
    split
    · omega
    · have := ih (i + 1) (by omega)
      omega

/-- The bytes in use stay in order, below the next value of the map. -/
theorem pushed_spec (u : Array UInt8) (b : Bool) (n : Nat) (hn : n < 256) (hu : Increasing u)
    (hlt : ∀ k < u.size, u[k]!.toNat < n) :
    Increasing (pushed u b n) ∧ (∀ k < (pushed u b n).size, (pushed u b n)[k]!.toNat < n + 1) ∧
      ∀ k < 256, (pushed u b n).contains k.toUInt8 =
        (u.contains k.toUInt8 || (b && decide (k = n))) := by
  cases b
  case false =>
    refine ⟨hu, fun k hk => Nat.lt_succ_of_lt (hlt k hk), fun k _ => by simp [pushed]⟩
  case true =>
    have nn : n.toUInt8.toNat = n := by simp [Nat.mod_eq_of_lt hn]
    have get : ∀ k < u.size + 1, (pushed u true n)[k]! =
        if k < u.size then u[k]! else n.toUInt8 := fun k hk =>
      Coding2.push_get u _ k hk
    have size : (pushed u true n).size = u.size + 1 := by simp [pushed]
    refine ⟨fun a c hac hc => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [size] at hc
      rw [get a (by omega), get c hc, ite_eq_left (show a < u.size by omega)]
      split
      · exact hu a c hac (by omega)
      · rw [nn]
        exact hlt a (by omega)
    · rw [size] at hk
      rw [get k hk]
      split
      · exact Nat.lt_succ_of_lt (hlt k (by assumption))
      · omega
    · have e : (k.toUInt8 == n.toUInt8) = decide (k = n) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt8.toNat_inj, nn]
        simp [Nat.mod_eq_of_lt hk]
      simp only [pushed, ↓reduceIte, Array.contains_push, Bool.true_and, e]

/-! ## The arm -/

/-- **`ArmSpec` for `mapping2`**: one bit of the fine map, then the next one, or the search for
the next sixteen values, or `makeMaps_d` and `selector1`. -/
theorem armSpec_mapping2 (E : Env) : ArmSpec E .mapping2 100 := by
  intro callees L g x s m hroom hinv hrep _ _
  obtain ⟨f, hf⟩ : ∃ f, f = fill { s with pc := Pc.mapping2 } 1 := ⟨_, rfl⟩
  have harm := Straight.armF_read (pc := .mapping2) (nn := 1) rfl (by rfl) s
  rw [← hf] at harm
  obtain ⟨k, hk, hcase⟩ := Straight.read_run (E := E) (pc := .mapping2) (L := L) (g := g) (x := x)
    (nn := 1) (mask := 1)
    (K := fun w => do
      let c := Bits.eq ((w.setWidth 8).setWidth 32) (Bits.ofBitVec (1 : BitVec 32))
      if (← c.branch) then pure (.jump (setBlock L x x.j x.i))
      else pure (.jump (incBlock L x x.j x.i)))
    rfl (loop E L x) rfl (by decide) (by omega) hinv hrep f hf
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  rcases hcase with ⟨h, hlt, m1, m2, run, htake, hf'⟩ | ⟨h, m', run, hf'⟩
  swap
  · refine ⟨k, by omega, _, m', run, own hf'.frame, ?_⟩
    rw [harm, ite_eq_right h]
    exact post_needInput hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gbDrop f 1 := ⟨_, rfl⟩
  rw [← hv] at htake hlt
  rw [← hu] at hf'
  have I := hf'.inv
  have B := hf'.body
  obtain ⟨hi16, hj16, hsz, hbit, hinc, hbelow⟩ := I.map2 rfl
  obtain ⟨xi, xj, h16, h256⟩ := B.map2 rfl
  rw [harm, ite_eq_left h, ← hv, ← hu, after_bit u v hi16]
  obtain ⟨n0, hn0⟩ : ∃ n, n = u.i * 16 + u.j := ⟨_, rfl⟩
  have hn256 : n0 < 256 := by omega
  obtain ⟨used, hused⟩ : ∃ a, a = pushed u.usedBytes (v == 1) n0 := ⟨_, rfl⟩
  rw [← hn0, ← hused]
  dsimp only
  obtain ⟨pinc, plt, pmem⟩ := pushed_spec u.usedBytes (v == 1) n0 hn256 hinc
    (fun k hk => by have := hbelow k hk; omega)
  rw [← hused] at pinc plt pmem
  have xi' : x.i = n32 u.i := xi
  have xj' : x.j = n32 u.j := xj
  have bit := bit_eq v (by omega)
  rw [show BitVec.ofNat 32 v.toNat = v.toBitVec by simp] at htake
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec, bit, Bits.run_branch,
    ] at htake
  have hD2 := hf'.core.dreg
  -- the bit is stored in `inUse`, and `j` goes on
  have store : ∃ m3 c, c ≤ 3 ∧ Frame (Bytes L.db (L.d + 3196 + n0) 1) m2 m3 ∧
      (∀ k < 256, At m3 L.db (L.d + 3196 + k) [boolByte (used.contains k.toUInt8)]) ∧
      ∀ fuel, (Step.run (step E) (fuel + (c + k)) (labelBlock L x .mapping2)).run m =
        (Step.run (step E) fuel (headBlock L x (n32 (u.j + 1)) (n32 u.i))).run m3 := by
    cases hb : v == 1
    · rw [hb] at htake pmem
      simp only [Bool.false_eq_true, ↓reduceIte, run_pure] at htake
      refine ⟨m2, 2, by omega, Frame.refl _ _, fun k hk => ?_, fun fuel => ?_⟩
      · rw [pmem k hk, Bool.false_and, Bool.or_false]
        exact h256 k hk
      · rw [show fuel + (2 + k) = fuel + 1 + 1 + k by omega, run, run_step_succ, htake]
        dsimp only
        rw [xi', xj', run_step_succ, inc_step E L x u.j hj16]
    · rw [hb] at htake pmem
      simp only [↓reduceIte, run_pure] at htake
      set m3 := putBytes m2 L.db (L.d + 3196 + n0) [boolByte true] with hm3
      have F3 : Frame (Bytes L.db (L.d + 3196 + n0) 1) m2 m3 :=
        (Frame.refl _ _).put fun j j1 j2 => by
          simp only [List.length_singleton] at j2
          exact ⟨rfl, by omega, by omega⟩
      refine ⟨m3, 3, by omega, F3, fun k hk => ?_, fun fuel => ?_⟩
      · rw [pmem k hk, Bool.true_and]
        by_cases e : k = n0
        · subst e
          rw [decide_eq_true rfl, Bool.or_true]
          exact at_put (hD2.sub (o' := L.d + 3196 + k) (n' := 1) (by omega) (by omega))
            (le_refl _)
        · rw [decide_eq_false e, Bool.or_false]
          refine (h256 k hk).put ?_
          simp only [Disj, List.length_singleton]
          omega
      · have st := set_step E L x u.j u.i hj16 hi16 m2 hD2
        rw [← hn0, ← hm3] at st
        rw [show fuel + (3 + k) = fuel + 1 + 1 + 1 + k by omega, run, run_step_succ, htake]
        dsimp only
        rw [xi', xj', run_step_succ, st]
        dsimp only
        rw [run_step_succ, inc_step E L x u.j hj16]
  obtain ⟨m3, c3, hc3, F3, hbits, go⟩ := store
  have F3' : Frame (MapW L) m2 m3 := F3.mono fun _ _ ⟨c1, c2, c3⟩ => ⟨c1, by omega, by omega⟩
  have hcore3 := Core.frame_map (L := L) hf'.core F3'
  have hr3 := Reader.frame_map hf'.reader hf'.core F3'
  have mapOwn : ∀ {a b : Mem}, Frame (MapsW L) a b → Frame (Own L s) a b := fun F =>
    F.mono fun b k ⟨c1, c2, c3⟩ => Or.inl ⟨c1, by omega, by omega⟩
  have F03 : Frame (Own L s) m m3 := (own hf'.frame).trans
    (F3.mono fun b k ⟨c1, c2, c3⟩ => Or.inl ⟨c1, by omega, by omega⟩)
  have h16' : ∀ k < 16, At m3 L.db (L.d + 3452 + k) [boolByte u.inUse16[k]!] := fun k hk => by
    refine F3.at_ (h16 k hk) fun j j1 j2 c => ?_
    obtain ⟨_, c2, c3⟩ := c
    simp only [List.length_singleton] at j2
    omega
  have hlevel := keep_header F3' (B.level (by decide)) (by rw [enc32_length]; omega)
  have hcrc := keep_header F3' (B.blockCrc (by decide) (by decide))
    (by rw [enc32_length]; omega)
  have hrand := keep_header F3' (B.randomised (by decide) (by decide))
    (by simp only [List.length_singleton]; omega)
  have horig := keep_header F3' (B.origPtr (by decide) (by decide))
    (by rw [enc32_length]; omega)
  have go2 := fun fuel => (show (Step.run (step E) (fuel + 1 + (c3 + k))
      (labelBlock L x .mapping2)).run m = (Step.run (step E) fuel
        (if u.j + 1 < 16 then
          labelBlock L { x with j := n32 (u.j + 1), i := n32 u.i } .mapping2
          else Mapping1.skipBlock L x (n32 (u.j + 1)) (n32 u.i))).run m3 by
    rw [go (fuel + 1), run_step_succ, head_step E L x (u.j + 1) (by omega)])
  by_cases hj : u.j + 1 = 16
  case neg =>
    rw [ite_eq_right hj]
    refine ⟨1 + (c3 + k), by omega,
      labelBlock L { x with j := n32 (u.j + 1), i := n32 u.i } .mapping2, m3,
      fun fuel => ?_, F03, g, { x with j := n32 (u.j + 1), i := n32 u.i },
      rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [show fuel + (1 + (c3 + k)) = fuel + 1 + (c3 + k) by omega, go2,
        ite_eq_left (by omega : u.j + 1 < 16)]
    · exact
        { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
          inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
          noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
          origPtrRead := fun _ b => absurd b (by decide),
          origPtr := fun _ _ => I.origPtr (by decide) (by decide),
          map1 := fun a => absurd a (by decide),
          map2 := fun _ => ⟨hi16, show u.j + 1 < 16 by omega, hsz, hbit, pinc,
            fun k hk => show used[k]!.toNat < 16 * u.i + (u.j + 1) by
              have := plt k hk
              omega⟩,
          used := fun a => absurd a (by decide), nGroups := fun a => absurd a (by decide),
          nSelectorsRead := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide),
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
          finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
    · refine ⟨hcore3.congr rfl rfl rfl rfl rfl,
        Straight.reader_congr hr3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      exact
        { allocator := fun a => absurd a (by decide), level := fun _ => hlevel,
          blockCrc := fun _ _ => hcrc, randomised := fun _ _ => hrand,
          origPtr := fun _ _ => horig, combinedCrc := fun a => absurd a (by decide),
          map1 := fun a => absurd a (by decide),
          map2 := fun _ => ⟨rfl, rfl, h16', hbits⟩,
          seqToUnseq := fun a => absurd a (by decide), nInUse := fun a => absurd a (by decide),
          nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }
  -- the last of the sixteen: the next `i` with `inUse16[i]`
  rw [ite_eq_left hj]
  obtain ⟨i', hi'⟩ : ∃ i', i' = firstSet u.inUse16 (u.i + 1) := ⟨_, rfl⟩
  rw [← hi']
  obtain ⟨c, hc, jv, srun⟩ := Mapping1.search_run E L x u.inUse16 m3 hcore3.dreg h16'
    (15 - u.i) (u.i + 1) (n32 (u.j + 1)) (by omega)
  rw [← hi'] at srun
  have go3 : ∀ fuel, (Step.run (step E) (fuel + (c + 1 + (1 + (c3 + k))))
      (labelBlock L x .mapping2)).run m = (Step.run (step E) fuel
        (if i' < 16 then
          labelBlock L { x with i := n32 i', j := n32 0 } .mapping2
          else Mapping1.mapsBlock L x jv (n32 16))).run m3 := by
    intro fuel
    rw [show fuel + (c + 1 + (1 + (c3 + k))) = fuel + c + 1 + 1 + (c3 + k) by omega, go2,
      ite_eq_right (by omega : ¬ u.j + 1 < 16), run_step_succ,
      skip_step E L x (n32 (u.j + 1)) u.i hi16]
    exact srun fuel
  have hbelow' : ∀ k < used.size, used[k]!.toNat < 16 * (u.i + 1) := fun k hk => by
    have := plt k hk
    omega
  by_cases ci : i' < 16
  · rw [ite_eq_left ci]
    have hge := (firstSet_ge u.inUse16 (15 - u.i) (u.i + 1) (by omega)).1
    rw [← hi'] at hge
    have hset : u.inUse16[i']! = true := by
      rw [hi']
      exact firstSet_spec u.inUse16 (15 - u.i) (u.i + 1) (by omega) (hi' ▸ ci)
    refine ⟨c + 1 + (1 + (c3 + k)), by omega,
      labelBlock L { x with i := n32 i', j := n32 0 } .mapping2, m3,
      fun fuel => by rw [go3, ite_eq_left ci], F03, g,
      { x with i := n32 i', j := n32 0 }, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact
        { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
          inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
          noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
          origPtrRead := fun _ b => absurd b (by decide),
          origPtr := fun _ _ => I.origPtr (by decide) (by decide),
          map1 := fun a => absurd a (by decide),
          map2 := fun _ => ⟨ci, show 0 < 16 by omega, hsz, hset, pinc,
            fun k hk => show used[k]!.toNat < 16 * i' + 0 by
              have := hbelow' k hk
              omega⟩,
          used := fun a => absurd a (by decide), nGroups := fun a => absurd a (by decide),
          nSelectorsRead := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide),
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
          finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
    · refine ⟨hcore3.congr rfl rfl rfl rfl rfl,
        Straight.reader_congr hr3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      exact
        { allocator := fun a => absurd a (by decide), level := fun _ => hlevel,
          blockCrc := fun _ _ => hcrc, randomised := fun _ _ => hrand,
          origPtr := fun _ _ => horig, combinedCrc := fun a => absurd a (by decide),
          map1 := fun a => absurd a (by decide),
          map2 := fun _ => ⟨rfl, rfl, h16', hbits⟩,
          seqToUnseq := fun a => absurd a (by decide), nInUse := fun a => absurd a (by decide),
          nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }
  -- no more: `makeMaps_d`
  rw [ite_eq_right ci]
  obtain ⟨m4, F4, hseq, hnuse, c4, hc4, mrun⟩ := maps_run E callees L g x
    { u with usedBytes := used } m3 (hcore3.congr rfl rfl rfl rfl rfl) (F03.stackRoom hroom)
    pinc hbits jv (n32 16)
  have go4 : ∀ fuel, (Step.run (step E) (fuel + (c4 + (c + 1 + (1 + (c3 + k)))))
      (labelBlock L x .mapping2)).run m = (Step.run (step E) fuel
        (if used.size = 0 then
          exitBlock L { x with i := n32 16, j := jv } (BitVec.ofInt 32 (-4))
          else labelBlock L { x with alphaSize := n32 (used.size + 2), j := jv, i := n32 16 }
            .selector1)).run m4 := by
    intro fuel
    rw [show fuel + (c4 + (c + 1 + (1 + (c3 + k)))) =
      fuel + c4 + (c + 1 + (1 + (c3 + k))) by omega, go3, ite_eq_right ci]
    exact mrun fuel
  have F04 : Frame (Own L s) m m4 := F03.trans (mapOwn F4)
  by_cases z : used.size = 0
  · rw [ite_eq_left z]
    refine ⟨c4 + (c + 1 + (1 + (c3 + k))), by omega, _, m4,
      fun fuel => by rw [go4, ite_eq_left z]; rfl, F04,
      { x with i := n32 16, j := jv }, rfl,
      ((hf'.failed.frame F3' fun k ⟨_, _, _⟩ => by omega).frame F4
        fun k ⟨_, _, _⟩ => by omega).congr rfl rfl rfl rfl⟩
  · rw [ite_eq_right z]
    have hcore4 := core_maps hcore3 F4
    have hr4 := reader_maps hr3 hcore3 F4
    have keep : ∀ o bs, At m3 L.db (L.d + o) bs → o + bs.length ≤ 3192 →
        At m4 L.db (L.d + o) bs := fun o bs ha h => keep_maps F4 ha (Or.inl (by omega))
    refine ⟨c4 + (c + 1 + (1 + (c3 + k))), by omega,
      labelBlock L { x with alphaSize := n32 (used.size + 2), j := jv, i := n32 16 } .selector1,
      m4, fun fuel => by rw [go4, ite_eq_right z], F04, g,
      { x with alphaSize := n32 (used.size + 2), j := jv, i := n32 16 },
      rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have size := increasing_size used pinc
      exact
        { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
          inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
          noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
          origPtrRead := fun _ b => absurd b (by decide),
          origPtr := fun _ _ => I.origPtr (by decide) (by decide),
          map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
          used := fun _ _ => ⟨show 1 ≤ used.size by omega, size, pinc⟩,
          nGroups := fun a => absurd a (by decide),
          nSelectorsRead := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide),
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
          finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
    · refine ⟨hcore4.congr rfl rfl rfl rfl rfl,
        Straight.reader_congr hr4 rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      exact
        { allocator := fun a => absurd a (by decide),
          level := fun _ => keep _ _ hlevel (by rw [enc32_length]; omega),
          blockCrc := fun _ _ => keep _ _ hcrc (by rw [enc32_length]; omega),
          randomised := fun _ _ => keep _ _ hrand (by simp only [List.length_singleton]; omega),
          origPtr := fun _ _ => keep _ _ horig (by rw [enc32_length]; omega),
          combinedCrc := fun a => absurd a (by decide),
          map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
          seqToUnseq := fun _ _ => hseq, nInUse := fun _ _ => ⟨hnuse, rfl⟩,
          nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }

end Mapping2

end Bzip2.Bridge.Fn.BZ2_decompress

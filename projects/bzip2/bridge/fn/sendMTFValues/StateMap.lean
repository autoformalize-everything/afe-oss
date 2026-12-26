import fn.sendMTFValues.StateFrame

/-!
# `sendMTFValues`: the map's first 16 bits (`compress.c:504-505`)

* `Writing`: the memory holds the bit writer `(Z, buff, live)`, with what a call of `bsW` needs
  besides room;
* `call_bsW`: a call `bsW (s, n, v)` through `bsW.Spec`, from `Writing` to `Writing`;
* `map16`: the loop that writes one bit per `inUse16[i]`, 16 calls of `bsW`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.BitIO

/-- The memory holds the bit writer `(Z, buff, live)` in the `EState` and `zbits`, with its
invariant: all that `bsW.Hyps` asks of the memory but room for the next bytes. -/
structure Writing (m : Mem) (c : Call) (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    Prop where
  s_obj : Obj8 m c.sb (c.so + 55768)
  s_align : c.so % 8 = 0
  z_obj : Obj8 m c.zb c.zo
  z_ne : c.zb ≠ c.sb
  holds : bsW.Holds m c.sb c.so c.zb c.zo Z buff live
  live_le : live ≤ 32
  buff_low : buff.toNat % 2 ^ (32 - live) = 0

theorem AtCut.writing {E : Env} {c : Call} {st : Nat} {m : Mem} (h : AtCut E c st m) :
    Writing m c c.Z c.buff c.live :=
  ⟨h.hyps.s_obj, h.hyps.s_align, h.hyps.z_obj, h.hyps.z_ne, h.hyps.writer, h.hyps.live_le,
    h.hyps.buff_low⟩

/-- What a call of `bsW` writes, from the writer `(Z, ..)`: `numZ`, `bsBuff`, `bsLive` and
`zbits` from `numZ` on. -/
def bsWWrites (c : Call) (Z : List UInt8) (b i : Nat) : Prop :=
  InField c 116 4 b i ∨ InField c 640 8 b i ∨ (b = c.zb ∧ c.zo + Z.length ≤ i)

/-- The memory `bsW.after` leaves changes only `bsWWrites`. -/
private theorem unchanged_after {m : Mem} {c : Call} {os oz : Obj} {Z : List UInt8}
    {buff : BitVec 32} {live n : Nat} {v : UInt32}
    (h : bsW.Hyps m c.sb c.so c.zb c.zo os oz Z buff live n v) :
    Unchanged (bsWWrites c Z) m
      (bsW.after m c.sb c.so c.zb c.zo os oz Z buff live n v) := by
  unfold bsW.after
  refine (Unchanged.set h.s_obj bsW.est_size ?_).trans (Unchanged.set ?_ ?_ ?_)
  · intro i hi
    rcases Nat.lt_or_ge i os.bytes.size with hlt | hge
    · have h1 : ¬ (c.so + 116 ≤ i ∧ i < c.so + 120) := fun x =>
        hi (Or.inl ⟨rfl, by omega, by omega⟩)
      have h2 : ¬ (c.so + 640 ≤ i ∧ i < c.so + 644) := fun x =>
        hi (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
      have h3 : ¬ (c.so + 644 ≤ i ∧ i < c.so + 648) := fun x =>
        hi (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
      rw [bsW.est_get! hlt, bsW.estByte, if_neg h1, if_neg h2, if_neg h3]
    · rw [getElem!_neg _ i (by simpa using hge), getElem!_neg os.bytes i (by omega)]
  · rw [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h.z_ne)]
    exact h.z_obj
  · simp [bsW.zbk]
  · intro i hi
    rcases Nat.lt_or_ge i oz.bytes.size with hlt | hge
    · have h1 : ¬ (c.zo + Z.length ≤ i ∧ i < c.zo + (bsW.newZ Z buff live).length) := fun x =>
        hi (Or.inr (Or.inr ⟨rfl, x.1⟩))
      rw [bsW.zbk_get! hlt, bsW.zbkByte, if_neg h1]
    · rw [getElem!_neg _ i (by simpa [bsW.zbk] using hge), getElem!_neg oz.bytes i (by omega)]

/-- **A call of `bsW`** (`compress.c:71-78`) through `bsW.Spec`: from the writer
`(Z, buff, live)`, with room in `zbits` for the `live / 8` bytes it moves, `bsW (s, n, v)` with
`1 ≤ n ≤ 24` and `v < 2 ^ n` leaves a writer that is the Oracle's `writeBits n v` of the old one,
holding `n` more bits, and changes only the writer's fields and `zbits` from `numZ` on. -/
theorem call_bsW (E : Env) (hb : bsW.Spec E (E.call "bsW")) (c : Call) (m : Mem)
    (Z : List UInt8) (buff : BitVec 32) (live : Nat) (w : Writing m c Z buff live)
    (hs : StackRoom E m 0) (n v : Nat) (hn : 1 ≤ n) (hn' : n ≤ 24) (hv : v < 2 ^ n)
    (hroom : c.zo + Z.length + live / 8 ≤ (bytesOf m c.zb).size ∧
      Z.length + live / 8 < 2 ^ 31) :
    ∃ m' Z' buff' live',
      (E.call "bsW" [.ptr (.mem c.sb c.so), .int 32 (BitVec.ofNat 32 n),
        .int 32 (BitVec.ofNat 32 v)]).run m = .ok (.void, m') ∧
      Writing m' c Z' buff' live' ∧ Unchanged (bsWWrites c Z) m m' ∧
      bsW.writer Z' buff' live' = (bsW.writer Z buff live).writeBits n (UInt32.ofNat v) ∧
      8 * Z'.length + live' = 8 * Z.length + live + n ∧ Z.length ≤ Z'.length := by
  obtain ⟨os, hos, osl, osw, ossz⟩ := w.s_obj
  obtain ⟨oz, hoz, ozl, ozw, -⟩ := w.z_obj
  obtain ⟨⟨os', hos', -, hptr, hnz, hbb, hbl⟩, ⟨oz', hoz', -, hz⟩⟩ := w.holds
  rw [hos] at hos'
  rw [hoz] at hoz'
  cases Option.some.inj hos'
  cases Option.some.inj hoz'
  have hv32 : (UInt32.ofNat v).toNat = v := by
    have : v < 2 ^ 32 :=
      lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    simp
    omega
  have h : bsW.Hyps m c.sb c.so c.zb c.zo os oz Z buff live n (UInt32.ofNat v) :=
    { s_obj := hos, s_live := osl, s_writable := osw, s_align := w.s_align
      s_size := by omega
      zbits_ptr := hptr
      z_obj := hoz, z_live := ozl, z_writable := ozw, z_ne := w.z_ne
      numZ_bytes := hnz
      z_bytes := hz
      z_room := by rw [← bytesOf_eq hoz]; exact hroom.1
      numZ_lt := hroom.2
      buff_bytes := hbb
      live_bytes := hbl
      live_le := w.live_le
      buff_low := w.buff_low
      n_pos := by omega
      n_le := by omega
      v_lt := by rw [hv32]; exact hv }
  obtain ⟨r, m', hrun, hpost⟩ := hb (bsW.callArgs c.sb c.so n (UInt32.ofNat v)) m hs
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, h⟩
  obtain ⟨rfl, rfl⟩ := hpost _ _ _ _ _ _ _ _ _ _ _ rfl h
  have u := unchanged_after h
  have hl := w.live_le
  refine ⟨_, bsW.newZ Z buff live, bsW.newBuff buff live n (UInt32.ofNat v), live % 8 + n, hrun,
    ?_, u, bsW.writer_after h, ?_, ?_⟩
  · exact
      { s_obj := u.obj8 w.s_obj
        s_align := w.s_align
        z_obj := u.obj8 w.z_obj
        z_ne := w.z_ne
        holds := bsW.holds_after h
        live_le := by omega
        buff_low := bsW.low_or _ _ _ _ (by omega) (bsW.low_loop buff live hl w.buff_low) }
  · simp only [bsW.newZ, List.length_append, bsW.length_topBytes]
    omega
  · simp [bsW.newZ]

section
variable (E : Env) (c : Call) (st : Nat) (nBytes : BitVec 32)

/-- The test of the loop (`compress.c:504`), at `i`. -/
private def mapHead (i : Nat) : Label :=
  .bb2245 (BitVec.ofNat 32 i) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
    (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors) nBytes

/-- The bit `compress.c:505` writes for `used`. -/
def mapBit (used : Bool) : Nat := if used then 1 else 0

/-- The Oracle's writer after the bits for `used i, .., used (i + n - 1)`. -/
def writeMap (used : Nat → Bool) (i n : Nat) (w : BitWriter) : BitWriter :=
  (List.range' i n).foldl (fun w k => w.writeBits 1 (UInt32.ofNat (mapBit (used k)))) w

private theorem map_loop (hb : bsW.Spec E (E.call "bsW")) (used : Nat → Bool)
    (hsb : c.sb < st) (hzb : c.zb < st) :
    ∀ n i, i + n = 16 → ∀ (m : Mem) (Z : List UInt8) (buff : BitVec 32) (live : Nat),
      Writing m c Z buff live → Room m c → StackRoom E m 0 → Obj8 m (st + 3) 16 →
      (∀ k < 16, (bytesOf m (st + 3))[k]! = .val (if used k then 1 else 0)) →
      8 * Z.length + live + n ≤ 8 * c.Z.length + c.live + writeBound c →
      c.Z.length ≤ Z.length →
      ∃ m' Z' buff' live', Reach E (4 * n + 1) (mapHead c st nBytes i) m
          (.bb2258 (BitVec.ofNat 32 0) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
            nBytes) m' ∧
        Writing m' c Z' buff' live' ∧ Unchanged (bsWWrites c c.Z) m m' ∧
        bsW.writer Z' buff' live' = writeMap used i n (bsW.writer Z buff live) ∧
        8 * Z'.length + live' = 8 * Z.length + live + n := by
  intro n
  induction n with
  | zero =>
    intro i hi m Z buff live w _ _ _ _ _ _
    refine ⟨m, Z, buff, live, Reach.block ?_, w, Unchanged.refl _ _, rfl, rfl⟩
    simp only [step, mapHead, bb2245, run_bind,
      show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, br_slt i 16 (by omega) (by omega),
      show ¬ i < 16 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | succ n ih =>
    intro i hi m Z buff live w room hs hobj hbytes hbits hZ
    have hlt : i < 16 := by omega
    obtain ⟨m', Z', buff', live', hrun, w', u, hw, hcount, hle⟩ :=
      call_bsW E hb c m Z buff live w hs 1 (mapBit (used i)) le_rfl (by omega)
        (by unfold mapBit; split <;> omega) (room.at_call (by omega))
    have st3 : st + 3 < m.size := hobj.lt
    have keep : ∀ k < 16, (bytesOf m' (st + 3))[k]! = .val (if used k then 1 else 0) := by
      intro k hk
      rw [u.byte st3 (by unfold bsWWrites InField; omega)]
      exact hbytes k hk
    obtain ⟨m'', Z'', buff'', live'', r, w'', u', hw', hcount'⟩ :=
      ih (i + 1) (by omega) m' Z' buff' live' w' (room.unchanged u w.z_obj.lt) (u.stackRoom hs)
        (u.obj8 hobj) keep (by omega) (by omega)
    have h1 : Reach E 1 (mapHead c st nBytes i) m
        (.bb2247 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
          nBytes (BitVec.ofNat 32 i)) m := by
      refine Reach.block ?_
      simp only [step, mapHead, bb2245, run_bind,
        show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, br_slt i 16 (by omega) (by omega),
        hlt, decide_true, ↓reduceIte, run_pure]
    have g : (gep (.mem (st + 3 : Nat) 0) [(i : Int)]).run m =
        .ok (.mem (st + 3) (i : Nat), m) := by
      rw [gep1 hobj _ _ (by omega) (by omega) (by omega) (by omega)]
      congr 3; omega
    have l : (load 8 (.mem (st + 3) (i : Nat)) 1).run m =
        .ok (Bits.ofBitVec (if used i then 1 else 0), m) :=
      load_8 hobj _ _ (by omega) (hbytes i hlt)
    have h3 : Reach E 1 (.bb2255 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
          nBytes (BitVec.ofNat 32 i)) m' (mapHead c st nBytes (i + 1)) m' := by
      refine Reach.block ?_
      simp only [step, bb2255, mapHead, run_bind, run_pure, bits_simp, inc32 i (by omega)]
    have h2 : Reach E 2 (.bb2247 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
          nBytes (BitVec.ofNat 32 i)) m
        (.bb2255 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
          nBytes (BitVec.ofNat 32 i)) m' := by
      cases hu : used i
      · rw [hu] at l hrun
        refine (Reach.block (l' := .bb2253 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
          (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors) nBytes (BitVec.ofNat 32 i)) (m' := m) ?_).trans
          (Reach.block ?_)
        · have e : ((0 : BitVec 8) != 0) = false := rfl
          simp only [Bool.false_eq_true, ↓reduceIte] at l
          simp only [step, bb2247, run_bind, run_pure, bits_simp, Bits.run_branch,
            idx32 i (by omega), g, l, e, Bool.false_eq_true, ↓reduceIte]
        · have call : (E.call "bsW" [.ptr (.mem c.sb c.so),
              .int 32 (Bits.ofBitVec (1 : BitVec 32)),
              .int 32 (Bits.ofBitVec (0 : BitVec 32))]).run m = .ok (.void, m') := hrun
          simp only [step, bb2253, run_bind, run_pure, call, bits_simp]
      · rw [hu] at l hrun
        refine (Reach.block (l' := .bb2252 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0)
          (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors) nBytes (BitVec.ofNat 32 i)) (m' := m) ?_).trans
          (Reach.block ?_)
        · have e : ((1 : BitVec 8) != 0) = true := rfl
          simp only [↓reduceIte] at l
          simp only [step, bb2247, run_bind, run_pure, bits_simp, Bits.run_branch,
            idx32 i (by omega), g, l, e, ↓reduceIte]
        · have call : (E.call "bsW" [.ptr (.mem c.sb c.so),
              .int 32 (Bits.ofBitVec (1 : BitVec 32)),
              .int 32 (Bits.ofBitVec (1 : BitVec 32))]).run m = .ok (.void, m') := hrun
          simp only [step, bb2252, run_bind, run_pure, call, bits_simp]
    refine ⟨m'', Z'', buff'', live'', ?_, w'', (u.mono ?_).trans u', ?_, by omega⟩
    · rw [show 4 * (n + 1) + 1 = 1 + 2 + 1 + (4 * n + 1) by omega]
      exact ((h1.trans h2).trans h3).trans r
    · rintro b k (x | x | ⟨e1, e2⟩)
      · exact Or.inl x
      · exact Or.inr (Or.inl x)
      · exact Or.inr (Or.inr ⟨e1, by omega⟩)
    · rw [hw', hw]
      simp [writeMap, List.range'_succ]

end

/-- **The map's first 16 bits** (`compress.c:504-505`): at a cut's facts, with `inUse16` holding
`used`, the run from `bb2242` (which keeps `numZ`, `compress.c:503`, for the message of
`compress.c:514`) writes one bit per entry through `bsW.Spec`, 16 calls, and reaches
`compress.c:507` (`bb2258`) after 66 blocks. The writer is the Oracle's after the 16
`writeBits 1`, 16 bits longer; only the writer's fields and `zbits` from `numZ` on change. -/
theorem map16 (E : Env) (hb : bsW.Spec E (E.call "bsW")) (c : Call) (st : Nat) (m : Mem)
    (h : AtCut E c st m) (used : Nat → Bool)
    (hu : ∀ k < 16, (bytesOf m (st + 3))[k]! = .val (if used k then 1 else 0)) :
    ∃ m' Z' buff' live', Reach E 66
        (.bb2242 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)) m
        (.bb2258 (BitVec.ofNat 32 0) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
          (BitVec.ofNat 32 c.Z.length)) m' ∧
      Writing m' c Z' buff' live' ∧ Unchanged (writeWrites c st) m m' ∧
      bsW.writer Z' buff' live' = writeMap used 0 16 (bsW.writer c.Z c.buff c.live) ∧
      8 * Z'.length + live' = 8 * c.Z.length + c.live + 16 := by
  have H := h.hyps
  have w := h.writing
  have so8 := H.s_align
  have hobj : Obj8 m (st + 3) 16 := by
    obtain ⟨o, ho, hl, hw, -, hs⟩ := h.locals.inUse16
    exact ⟨o, ho, hl, hw, by omega⟩
  have hbound : 16 ≤ writeBound c := by unfold writeBound; omega
  obtain ⟨m', Z', buff', live', r, w', u, hw, hcount⟩ :=
    map_loop E c st (BitVec.ofNat 32 c.Z.length) hb used h.locals.s_lt h.locals.z_lt 16 0 rfl m
      c.Z c.buff c.live w h.room (by have := h.stack; unfold StackRoom at *; omega) hobj hu
      (by omega) le_rfl
  have hnz : readBytes (bytesOf m c.sb) (c.so + 116) 4 =
      encode 32 (BitVec.ofNat 32 c.Z.length) := by
    obtain ⟨os, ho, -, -, hnz, -⟩ := h.hyps.writer.s
    rw [bytesOf_eq ho]
    exact hnz
  have g : (gep (.mem c.sb c.so) [116]).run m = .ok (.mem c.sb (c.so + 116 : Nat), m) := by
    exact_mod_cast gep1 H.s_obj c.so 116 (by omega) (by omega) (by omega) (by omega)
  have l : (load 32 (.mem c.sb (c.so + 116 : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.Z.length), m) :=
    load_32 H.s_obj (c.so + 116) 4 _ (by omega) (by omega) hnz
  have h1 : Reach E 1 (.bb2242 (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)) m
      (mapHead c st (BitVec.ofNat 32 c.Z.length) 0) m := by
    refine Reach.block ?_
    simp only [step, bb2242, mapHead, run_bind, run_pure, bits_simp, g, l]
    rfl
  refine ⟨m', Z', buff', live', h1.trans r, w', u.mono ?_, hw, hcount⟩
  rintro b k (x | x | x)
  · exact Or.inl x
  · exact Or.inr (Or.inl x)
  · exact Or.inr (Or.inr (Or.inl x))

end Bzip2.Bridge.Fn.sendMTFValues

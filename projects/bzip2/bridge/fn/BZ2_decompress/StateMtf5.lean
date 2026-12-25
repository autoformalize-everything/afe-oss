import fn.BZ2_decompress.StateArm

/-!
# The first bits of a symbol: `mtf5` up to `lookup`

`GET_MTF_VAL(BZ_X_MTF_5, BZ_X_MTF_6, nextSym)` (`decompress.c:489`, the macro at `74-102`): the
block `bb3397` sets the state, `bb3399` to `bb3464` are the loop of `GET_BITS(.., zvec, zn)`, and
`bb3403` takes the `zn` bits and goes to the lookup, `bb3466`. `mtf5_first_bits` is the arm up
to there; `Parser.lookup` is what the lookup block has to be matched with.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The loop of `GET_BITS` of `mtf5`, for `zn = n`. -/
theorem mtf5_loop (E : Env) (L : Layout) (x : Locals) (n : BitVec 32)
    (hzn : x.zn = Bits.ofBitVec n) :
    GbLoop (step E) L.dp n
      (.g1 (.bb3399 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
          x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))
      (.g1 (.bb3403 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zn x.curr x.N x.es
          x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))
      (.g1 (.bb3416 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
          x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))
      (.g1 (.bb3423 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
          x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))
      (.g1 (.bb3458 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
          x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))
      (.g1 (.bb3464 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
          x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))
      (exitBlock L x 0) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rw [← hzn]
  rfl

/-- What `lookup` of `mtf5` reads is what `mtf5` has: `zvec` is the only new field. -/
theorem Body.mtf5_lookup {L g x x' s m} (h : Body L g .mtf5 x s m) (zvec : Nat)
    (hx : x' = { x with zvec := Bits.ofBitVec (BitVec.ofNat 32 zvec) }) :
    Body L g .mtf6 x' { s with zvec } m := by
  subst hx
  have y := h.symbols (by decide) (by decide)
  exact
    { allocator := fun a => absurd a (by decide),
      level := fun _ => h.level (by decide),
      blockCrc := fun _ _ => h.blockCrc (by decide) (by decide),
      randomised := fun _ _ => h.randomised (by decide) (by decide),
      origPtr := fun _ _ => h.origPtr (by decide) (by decide),
      combinedCrc := fun a => absurd a (by decide),
      map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
      seqToUnseq := fun _ _ => h.seqToUnseq (by decide) (by decide),
      nInUse := fun _ a => absurd a (by decide), nGroups := fun _ a => absurd a (by decide),
      nSelectors := fun _ _ => h.nSelectors (by decide) (by decide),
      selectorMtf := fun a => absurd a (by decide),
      selector := fun _ _ => h.selector (by decide) (by decide),
      coding := fun _ a => absurd a (by decide), row := fun _ a => absurd a (by decide),
      symbols := fun _ _ =>
        ⟨y.eob, y.nblockMAX, y.nblock, y.groupNo, y.groupPos, y.gSel, y.gMinlen, y.gLimit,
          y.gBase, y.gPerm, y.zn,
          fun t t1 =>
            let r := y.tables t t1
            ⟨r.limit, r.base, r.perm, r.minLen⟩,
          y.unzftab,
          let ⟨base, r⟩ := y.mtf
          ⟨base, ⟨r.1, r.2, r.3, r.4, r.5⟩⟩,
          y.tt, y.ll16⟩,
      run := fun a => absurd a (by decide), zvec := fun _ => rfl }

theorem InvCommon.mtf5_lookup {s} (h : InvCommon .mtf5 s) (zvec : Nat) :
    InvCommon .mtf6 { s with zvec } := by
  have y := h.symbols (by decide) (by decide)
  exact
    { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
      inUse16_size := h.inUse16_size,
      level := fun _ => h.level (by decide), noArrays := fun a => absurd a (by decide),
      arrays := fun _ => h.arrays (by decide), origPtrRead := fun _ a => absurd a (by decide),
      origPtr := fun _ _ => h.origPtr (by decide) (by decide),
      map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
      used := fun _ _ => h.used (by decide) (by decide),
      nGroups := fun _ _ => h.nGroups (by decide) (by decide),
      nSelectorsRead := fun a => absurd a (by decide),
      nSelectors := fun _ _ => h.nSelectors (by decide) (by decide),
      selectorMtf := fun a => absurd a (by decide),
      selector := fun _ _ => h.selector (by decide) (by decide),
      coding := fun _ a => absurd a (by decide), row := fun _ a => absurd a (by decide),
      symbols := fun _ _ =>
        ⟨y.tables_size, y.tables_ok, y.groupsUsed_pos, y.groupsUsed_le, y.groupPos_lt, y.gSel,
          y.nblockMAX, y.nblock_le, y.tt_lt, y.unzftab_size, y.unzftab_le, y.histogram,
          y.mtf_size, y.mtf_onto,
          y.mtf_used⟩,
      run := fun a => absurd a (by decide) }

/-- **`mtf5` up to `lookup`.** With `zn` bits to be had, the run is at the lookup block, with
the locals `x'` (`zvec` set) and `Rep` for the state `s'` on which `Parser.arm` calls
`lookup .mtf6`: the tables of the group are at `gLimit`, `gBase` and `gPerm` (`Rep`'s
`Symbols`). Otherwise the call returns `BZ_OK`. -/
theorem mtf5_first_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState) (m : Mem)
    (hinv : Inv .mtf5 s) (hrep : Rep L g .mtf5 x s m) :
    ∃ k ≤ 19, ∃ m', Frame (Own L s) m m' ∧
      if s.zn ≤ (fill { s with pc := .mtf5 } s.zn).bsLive then
        let v := gbValue (fill { s with pc := .mtf5 } s.zn) s.zn
        let s' : PState := { gbDrop (fill { s with pc := .mtf5 } s.zn) s.zn with zvec := v.toNat }
        let x' : Locals := { x with zvec := Bits.ofBitVec v.toBitVec }
        (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .mtf5)).run m =
          (Step.run (step E) fuel (lookupBlock L x')).run m') ∧
        (armF .mtf5).run.run s = (lookupF .mtf6).run.run s' ∧
        Rep L g .mtf6 x' s' m' ∧ InvCommon .mtf6 s' ∧ s'.zn = s'.tables[s'.gSel]!.minLen ∧
        s'.zvec < 2 ^ s'.zn ∧ At m' L.db (L.d + 8) (encode 32 (pcCode .mtf5))
      else
        (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .mtf5)).run m =
          (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
        Post .mtf5 L g ((armF .mtf5).run.run s).1 ((armF .mtf5).run.run s).2 (exitBlock L x 0) m' := by
  have hzn1 : s.zn = s.tables[s.gSel]!.minLen := hinv.first (Or.inr (Or.inr rfl)) rfl
  have htab := (hinv.symbols (by decide) (by decide)).tables_ok
  have hsym := hinv.symbols (by decide) (by decide)
  have hsel : s.gSel < s.nGroups := by
    have h1 := hinv.selector (by decide) (by decide)
    have h2 := hsym.groupsUsed_pos
    have h3 := hsym.groupsUsed_le
    have h4 := (hinv.nSelectors (by decide) (by decide))
    rw [hsym.gSel]
    exact h1.2 _ (by omega)
  have hzn : s.zn ≤ 20 := by
    rw [hzn1]
    exact (htab _ hsel).minLen_le
  have hx : x.zn = Bits.ofBitVec (BitVec.ofNat 32 s.zn) :=
    (hrep.body.symbols (by decide) (by decide)).zn
  have hstep : step E (labelBlock L x .mtf5) =
      gbSet L.dp (pcCode .mtf5)
        (.g1 (.bb3399 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr
          x.N x.es x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ :=
    label_bits hstep (mtf5_loop E L x _ hx) hinv hrep (by omega)
  have harm : (armF .mtf5).run.run s =
      if s.zn ≤ (fill { s with pc := .mtf5 } s.zn).bsLive then
        (lookupF .mtf6).run.run
          { gbDrop (fill { s with pc := .mtf5 } s.zn) s.zn with
            zvec := (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toNat }
      else (.error .needInput, fill { s with pc := .mtf5 } s.zn) := by
    have e : (armF .mtf5).run.run s = ((getBits .mtf5 s.zn >>= fun v => do
        modify fun m => { m with zvec := v.toNat }
        lookupF .mtf6) : OM Next).run.run s := rfl
    rw [e, run_getBits_bind]
    split <;> rfl
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : s.zn ≤ (fill { s with pc := .mtf5 } s.zn).bsLive
  case neg =>
    refine ⟨k, by omega, m', own hf.frame, ?_⟩
    rw [ite_eq_right h]
    refine ⟨fun fuel => by rw [run, ite_eq_right h], ?_⟩
    rw [harm, ite_eq_right h]
    exact post_needInput hf
  have hbl : (fill { s with pc := .mtf5 } s.zn).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTakeVar_run (L := L) (g := g) (nn := s.zn)
    (fun v => pure (.jump (lookupBlock L { x with zvec := v })))
    _ m' hf.core hf.reader hbl h (by omega)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g1 (.bb3403 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zn x.curr x.N x.es
          x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups
          x.alphaSize x.t x.j x.i))).run m' =
      (gbTakeVar L.dp (BitVec.ofNat 32 s.zn)
        (fun v => pure (.jump (lookupBlock L { x with zvec := v })))).run m' := by
    rw [hx]
    rfl
  rw [htake, run_pure] at hblock
  refine ⟨k + 1, by omega, m'', own hf'.frame, ?_⟩
  rw [ite_eq_left h]
  have hlt := gbValue_lt (fill { s with pc := .mtf5 } s.zn) s.zn (by omega) (by omega)
  have ev : BitVec.ofNat 32 (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toNat =
      (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toBitVec := by
    rw [← UInt32.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbody := Body.mtf5_lookup
    (x' := { x with zvec := (Bits.ofBitVec (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toBitVec) })
    hf'.body (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toNat (by rw [ev])
  have hinv' := InvCommon.mtf5_lookup hf'.inv.toInvCommon
    (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toNat
  have hs : ∀ f : PState, f = withReader s .mtf5 f.bsBuff f.bsLive f.pos →
      f.zn = s.zn ∧ f.tables = s.tables ∧ f.gSel = s.gSel := by
    intro f e
    rw [e]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3⟩ := hs _ hf'.eq
  refine ⟨fun fuel => ?_, ?_, ?_, hinv', ?_, ?_, hf'.state⟩
  · rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
  · rw [harm, ite_eq_left h]
  · exact ⟨hf'.core.congr rfl rfl rfl rfl rfl,
      ⟨hf'.reader.buff, hf'.reader.live, hf'.reader.availIn, hf'.reader.totalLo,
        hf'.reader.totalHi, hf'.reader.nextIn,
        fun c => ⟨(hf'.reader.input c).obj, (hf'.reader.input c).bytes, (hf'.reader.input c).d,
          (hf'.reader.input c).s_, (hf'.reader.input c).work⟩⟩,
      hbody⟩
  · show (gbDrop (fill { s with pc := .mtf5 } s.zn) s.zn).zn =
      (gbDrop (fill { s with pc := .mtf5 } s.zn) s.zn).tables[
        (gbDrop (fill { s with pc := .mtf5 } s.zn) s.zn).gSel]!.minLen
    rw [e1, e2, e3]
    exact hzn1
  · show (gbValue (fill { s with pc := .mtf5 } s.zn) s.zn).toNat <
      2 ^ (gbDrop (fill { s with pc := .mtf5 } s.zn) s.zn).zn
    rw [e1]
    exact hlt

end Bzip2.Bridge.Fn.BZ2_decompress

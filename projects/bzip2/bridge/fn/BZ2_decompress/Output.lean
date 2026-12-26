import fn.BZ2_decompress.OutputSmallEnd
import fn.unRLE_obuf_to_output_FAST.Proof
import fn.unRLE_obuf_to_output_SMALL.Proof

/-!
# `BZ2_decompress`, part `output`: the end of a block

`decompress.c:497-584` on the lifted blocks, against `Parser.finishBlock`, from `AtFinish` to the
common exit.

* `output_run`: from `AtFinish`, within `7 * nblock + 4400` blocks, the run is at the common exit
  with the Oracle's return code. On `BZ_DATA_ERROR` the Oracle stops the same way. On a block,
  memory holds what the output loop reads: `FastExit` for the Oracle's `Ret.block`, or
  `SmallExit` for `smallState`.
* `FastExit.hyps`, `SmallExit.hyps`: after the exit block's save (`exit_run`), memory meets
  `Hyps` of `unRLE_obuf_to_output_FAST`, or of `_SMALL`, given what the caller supplies: the
  output buffer and the stream's output fields, and the two constant tables.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block
  Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Proofs.Bwt.Links (cum cumArr)
open Bzip2.Proofs.Rle.Symbols (blockOf unzOf)

/-! ## The Oracle's side -/

/-- The block's bytes, from the parser's `tt` before the links are made. -/
def block (s : PState) : List UInt8 := s.tt.toList.map UInt32.toUInt8

/-- `decompress.c:497-498`. -/
theorem finish_origPtr_error (s : PState) (h : s.origPtr ≥ s.tt.size) :
    Parser.finishBlock.run.run s = (.error .dataError, s) := by
  unfold Parser.finishBlock
  rw [Bzip2.Proofs.StreamInvariance.Symbols.Run.gets_bind_run]
  simp only [h, ↓reduceIte]
  rfl

theorem block_length (s : PState) : (block s).length = s.tt.size := by simp [block]

theorem tt_mem_lt (s : PState) (h : ∀ k < s.tt.size, s.tt[k]!.toNat < 256) :
    ∀ e ∈ s.tt.toList, e.toNat < 256 := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Array.length_toList] at hk
  have := h k hk
  rwa [getElem!_pos s.tt k hk] at this

theorem blockOf_tt (s : PState) (h : ∀ k < s.tt.size, s.tt[k]!.toNat < 256) :
    (blockOf (block s)).tt = s.tt := by
  have e : (block s).map UInt8.toUInt32 = s.tt.toList := by
    rw [block, List.map_map]
    conv_rhs => rw [← List.map_id s.tt.toList]
    refine List.map_congr_left fun x hx => ?_
    apply UInt32.toNat_inj.mp
    have := tt_mem_lt s h x hx
    simp only [Function.comp_apply, id_eq, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
    omega
  simp [blockOf, e]

theorem count_toUInt8 (a : List UInt32) (h : ∀ e ∈ a, e.toNat < 256) (k : Nat) (hk : k < 256) :
    (a.map UInt32.toUInt8).count (UInt8.ofNat k) = a.count k.toUInt32 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have e : (x.toUInt8 == UInt8.ofNat k) = (x == k.toUInt32) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj, ← UInt32.toNat_inj,
        UInt32.toNat_toUInt8, UInt8.toNat_ofNat', UInt32.toNat_ofNat']
      omega
    rw [List.map_cons, List.count_cons, List.count_cons, e,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem unzOf_block (s : PState) (h : ∀ k < s.tt.size, s.tt[k]!.toNat < 256)
    (hs : s.unzftab.size = 256) (hh : ∀ k < 256, s.unzftab[k]!.toNat = s.tt.toList.count k.toUInt32)
    (hn : s.tt.size < 2 ^ 32) : s.unzftab = unzOf (block s) := by
  apply Array.ext
  · simp [unzOf, hs]
  · intro k h1 h2
    have hk : k < 256 := by omega
    have c := count_toUInt8 s.tt.toList (tt_mem_lt s h) k hk
    have le : s.tt.toList.count k.toUInt32 ≤ s.tt.size := by
      have := List.count_le_length (a := k.toUInt32) (l := s.tt.toList)
      rwa [Array.length_toList] at this
    apply UInt32.toNat_inj.mp
    have := hh k hk
    rw [getElem!_pos s.unzftab k h1] at this
    simp only [unzOf, Array.getElem_ofFn, Nat.toUInt32, UInt32.toNat_ofNat', block]
    rw [this, c, Nat.mod_eq_of_lt (by omega)]

/-! ## What the output loop reads -/

/-- The bytes `output_run` changes: the output stage's fields of the `DState` (`DSw`: `s->state`,
`state_out_*`, `rNToGo`, `rTPos`, `tPos`, `k0`, `nblock_used`, `cftab`, `cftabCopy`,
`calculatedBlockCRC`) and the block's part of the array of its mode. The parse state that the
next block's headers read (`bsBuff`, `bsLive`, `blockSize100k`, `smallDecompress`,
`currBlockNo`, `verbosity`, the array pointers, the stream) is outside it. -/
def OutW (L : Layout) (s : PState) : Nat → Nat → Prop := fun b k =>
  DSw L b k ∨ (s.hasTt = true ∧ Bytes L.tb L.t (4 * s.tt.size) b k) ∨
    (s.hasLl16 = true ∧ Bytes L.tb L.t (2 * s.tt.size) b k) ∨
    (s.hasLl4 = true ∧ Bytes L.lb L.l ((s.tt.size + 1) / 2) b k)

theorem OutW.work {L : Layout} {s : PState} (hsz : s.tt.size ≤ cap s) {b k : Nat}
    (w : OutW L s b k) : DSw L b k ∨ WorkBytes L s b k := by
  rcases w with d | ⟨has, e, a, c⟩ | ⟨has, e, a, c⟩ | ⟨has, e, a, c⟩
  · exact Or.inl d
  · exact Or.inr (Or.inr (Or.inl ⟨has, e, a, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨has, e, a, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨has, e, a, by omega⟩)))

theorem OutW_Own (L : Layout) (s : PState) (hsz : s.tt.size ≤ cap s) :
    ∀ b k, OutW L s b k → Own L s b k := by
  intro b k h
  rcases OutW.work hsz h with ⟨e, c⟩ | h
  · exact Or.inl ⟨e, by omega, by omega⟩
  · exact Or.inr (Or.inr h)

/-- The `DState` fields and regions that both output loops read (`bzlib.c:536-804`), and the
bounds on the walk's state. -/
structure ExitState (L : Layout) (o : Output.State) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  sreg : Reg m L.sb L.s 80
  dalign : L.d % 8 = 0
  salign : L.s % 8 = 0
  apart : Disj L.db L.d 64144 L.sb L.s 80
  strm : At m L.db L.d (encodePtr L.sp)
  level : ∃ bs, bs ≤ 9 ∧ o.nblock ≤ 100000 * bs ∧
    At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 bs))
  nb : o.nblock + 8 < 2 ^ 31
  state : At m L.db (L.d + 8) (encode 32 (2 : BitVec 32))
  rnd : At m L.db (L.d + 20) [boolByte o.randomised]
  ch : At m L.db (L.d + 12) [.val o.stateOutCh.toBitVec]
  len : At m L.db (L.d + 16) (encode 32 (BitVec.ofNat 32 o.stateOutLen))
  first : FirstByte L o.walk o.k0 o.randomised m
  crc : At m L.db (L.d + 3184) (encode 32 o.crc.toBitVec)
  storedCrc : At m L.db (L.d + 3176) (encode 32 o.storedCrc.toBitVec)
  tposLt : o.walk.tPos < o.nblock
  usedLe : o.walk.used ≤ o.nblock + 2
  lenLt : o.stateOutLen < 2 ^ 31
  rnLt : o.randomised = true → o.walk.rand.rNToGo < 2 ^ 31
  rtLt : o.randomised = true → o.walk.rand.rTPos < 512

/-- Fast mode: `s->tt` holds the Oracle's table (`decompress.c:565-580`). -/
structure FastExit (L : Layout) (o : Output.State) (m : Mem) : Prop extends ExitState L o m where
  ttp : At m L.db (L.d + 3152) (encodePtr (.mem L.tb (L.t : Int)))
  table : Arr32 m L.tb L.t o.nblock (fun j => (o.tt[j]!).toBitVec)
  links : ∀ i < o.nblock, (o.tt[i]! >>> 8).toNat < o.nblock
  talign : L.t % 8 = 0
  treg : Reg m L.tb L.t (4 * o.nblock)
  tapartD : Disj L.tb L.t (4 * o.nblock) L.db L.d 64144
  tapartS : Disj L.tb L.t (4 * o.nblock) L.sb L.s 80

/-- Small mode: `ll16` and `ll4` hold the links of `smallState` and `cftab` its counts
(`decompress.c:532-561`). -/
structure SmallExit (L : Layout) (blk : List UInt8) (p : Nat) (o : Output.State) (m : Mem) :
    Prop extends ExitState L o m where
  eq : o = smallState blk p o.randomised o.storedCrc
  hp : p < blk.length
  hL : blk.length < 2 ^ 24
  mem : ∃ bs, SmallMem L blk.length p bs o.randomised blk m
  links : LLT L blk.length (fun z => (smallLinks blk p (cumArr blk))[z]!) m
  tapartS : Disj L.tb L.t (2 * blk.length) L.sb L.s 80
  lapartS : Disj L.lb L.l ((blk.length + 1) / 2) L.sb L.s 80

/-- `SmallExit` at any point of the block: an output call moves the walk, so `o` is then no longer
`smallState`, but its table and `nblock` are (`decompress.c:532-561`). -/
structure SmallTab (L : Layout) (blk : List UInt8) (p : Nat) (o : Output.State) (m : Mem) :
    Prop extends ExitState L o m where
  tt_eq : o.tt = smallTT blk p
  nblock_eq : o.nblock = blk.length
  hp : p < blk.length
  hL : blk.length < 2 ^ 24
  mem : ∃ bs, SmallMem L blk.length p bs o.randomised blk m
  links : LLT L blk.length (fun z => (smallLinks blk p (cumArr blk))[z]!) m
  tapartS : Disj L.tb L.t (2 * blk.length) L.sb L.s 80
  lapartS : Disj L.lb L.l ((blk.length + 1) / 2) L.sb L.s 80

theorem SmallExit.tab {L blk p o m} (h : SmallExit L blk p o m) : SmallTab L blk p o m :=
  { h with tt_eq := by rw [h.eq]; rfl, nblock_eq := by rw [h.eq]; rfl }

/-- The first step of the walk from a link, on either kind of block. -/
theorem first_walk (tt : Array UInt32) (rnd : Bool) (t : Nat) :
    let w := (Walk.next tt rnd { tPos := t, used := 0, rand := Rand.init }).2
    w.tPos = (tt[t]! >>> 8).toNat ∧ w.used = 1 ∧
      (rnd = true → w.rand.rNToGo = 618 ∧ w.rand.rTPos = 1) := by
  cases rnd
  · rw [next_plain]
    exact ⟨rfl, rfl, fun h => by simp at h⟩
  · rw [next_rand]
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem printGlobals_mono {E W W' m} (h : PrintGlobals E W m) (sub : ∀ b k, W' b k → W b k) :
    PrintGlobals E W' m := by
  obtain ⟨b, o, p, obj, hg, ha, hb, hl, hp, hu, hd⟩ := h.stderr
  exact ⟨⟨b, o, p, obj, hg, ha, hb, hl, hp, hu, fun k h1 h2 c => hd k h1 h2 (sub _ _ c)⟩,
    h.header, h.output⟩

theorem randHead_mono {E W W' m} (h : RandHead E W m) (sub : ∀ b k, W' b k → W b k) :
    RandHead E W' m := by
  obtain ⟨b, o, obj, hg, ha, hb, hl, hat, hd⟩ := h.table
  exact ⟨b, o, obj, hg, ha, hb, hl, hat, fun k h1 h2 c => hd k h1 h2 (sub _ _ c)⟩

/-! ## From `AtFinish` to the common exit -/

/-- **The end of a block** (`decompress.c:497-584`), from `AtFinish`, against
`Parser.finishBlock`.

`env` is `ArmEnv` at `mtf1`: here it only gives `PrintGlobals` for the verbose message
(`decompress.c:528`). `rand` says that a randomised block can read `BZ2_rNums[0]`, a constant
that the function never writes. -/
theorem output_run (E : Env) (hc : Callees E) (L : Layout) (g : Ghost) (s : PState) (l : Label)
    (m : Mem) (h : AtFinish L g s l m) (env : ArmEnv E .mtf1 L g s m) (hroom : StackRoom E m 0)
    (rand : s.blockRandomised = true → RandHead E (Own L s) m) :
    ∃ k ≤ 7 * s.tt.size + 4400, ∃ (x : Locals) (ret : BitVec 32) (m' : Mem),
      (∀ fuel, (Step.run (step E) (fuel + k) l).run m =
        (Step.run (step E) fuel (exitBlock L x ret)).run m') ∧
      Frame (OutW L s) m m' ∧
      match Parser.finishBlock.run.run s with
      | (.error .dataError, s') => s' = s ∧ ret = retCode .dataError ∧ Failed L s m'
      | (.error (.block o), s') => s' = { s with tt := #[] } ∧ ret = retCode (.block o) ∧
          x.nblock = Bits.ofBitVec (BitVec.ofNat 32 o.nblock) ∧
          (s.small = false → FastExit L o m') ∧
          (s.small = true → SmallExit L (block s) s.origPtr
            (smallState (block s) s.origPtr s.blockRandomised s.storedBlockCRC) m') ∧
          o = fastState (block s) s.origPtr s.blockRandomised s.storedBlockCRC
      | _ => False := by
  obtain ⟨x, rfl, rep⟩ := h.at_
  have ic := h.inv.toInvCommon
  have sym := ic.symbols (by decide) (by decide)
  have lvl := ic.level (by decide)
  have arr := ic.arrays (by decide)
  have hop := ic.origPtr (by decide) (by decide)
  have body := rep.body
  have core := rep.core
  have syms := body.symbols (by decide) (by decide)
  have horig := body.origPtr (by decide) (by decide)
  have hlevel := body.level (by decide)
  have hrnd := body.randomised (by decide) (by decide)
  have hcrc := body.blockCrc (by decide) (by decide)
  have hD := core.dreg
  have hd := core.dalign
  set bs := s.blockSize100k with hbs
  have hcap : cap s = 100000 * bs := rfl
  have hsize : s.tt.size ≤ 100000 * bs := by
    have := sym.nblock_le
    rwa [sym.nblockMAX] at this
  have hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 s.tt.size) := syms.nblock
  have lbl : finishLabel L x = l3567 L x := rfl
  rw [lbl]
  by_cases hp : s.origPtr ≥ s.tt.size
  · rw [finish_origPtr_error s hp]
    have g1 := run_origPtr_error E L x m s.origPtr s.tt.size hD hd horig syms.nblock hp (by omega)
    obtain ⟨k, hk, run⟩ := g1
    exact ⟨k, by omega, x, _, m, run, Frame.refl _ _, rfl, rfl, core.failed h.state⟩
  have hp : s.origPtr < s.tt.size := by omega
  -- the block's bytes
  set blk := block s with hblk
  have hlen : blk.length = s.tt.size := block_length s
  have htt := blockOf_tt s sym.tt_lt
  have hunz := unzOf_block s sym.tt_lt sym.unzftab_size sym.histogram (by omega)
  have fin := finishBlock_run s blk htt.symm hunz (by omega) (by omega)
  rw [fin]
  -- the checks and `cftab`
  have dsw_own : ∀ b k, DSw L b k → Own L s b k := by
    intro b k ⟨e, c⟩
    exact Or.inl ⟨e, by omega, by omega⟩
  have dsw_out : ∀ b k, DSw L b k → OutW L s b k := fun _ _ c => Or.inl c
  have C : CheckIn L blk s.origPtr m := by
    refine ⟨hD, hd, horig, fun k hk => ?_⟩
    have e : s.unzftab[k]!.toBitVec = BitVec.ofNat 32 (cnt blk k) := by
      have c : s.unzftab[k]!.toNat = cnt blk k := by
        rw [sym.histogram k hk, hblk]
        exact (count_toUInt8 _ (tt_mem_lt s sym.tt_lt) k hk).symm
      have := cnt_le_length blk k
      apply BitVec.eq_of_toNat_eq
      rw [UInt32.toNat_toBitVec, c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [← e]
    exact syms.unzftab k hk
  obtain ⟨m1, g1, F1, A1, st, ch, len, crc⟩ := run_check E L x m (Own L s) dsw_own hc s.small
    g.verbosity blk s.origPtr C (hlen ▸ syms.nblock) (by omega) (by omega) core.small
    core.verbosity (fun v => printGlobals_mono
      (env.printing (Or.inr ⟨by decide, by decide⟩) v) fun b k c => Or.inl c)
  have F1' : Frame (OutW L s) m m1 := F1.mono dsw_out
  -- what the check keeps
  have keep1 : ∀ o bs', At m L.db o bs' → L.d + 20 ≤ o ∧ o + bs'.length ≤ L.d + 24 ∨
      L.d + 32 ≤ o ∧ o + bs'.length ≤ L.d + 60 ∨
      L.d + 3152 ≤ o ∧ o + bs'.length ≤ L.d + 3184 ∨
      L.d ≤ o ∧ o + bs'.length ≤ L.d + 8 → At m1 L.db o bs' := by
    intro o bs' ha c
    refine F1.at_ ha fun k a b ⟨_, d⟩ => ?_
    omega
  have horig1 := keep1 _ _ horig (by rw [enc32_length]; omega)
  have hlevel1 := keep1 _ _ hlevel (by rw [enc32_length]; omega)
  have hrnd1 := keep1 _ _ hrnd (by simp)
  have hcrc1 := keep1 _ _ hcrc (by rw [enc32_length]; omega)
  have strm1 := keep1 _ _ core.strm (by rw [Layout.sp, encodePtr_length]; omega)
  have rand1 : s.blockRandomised = true → RandHead E (Own L s) m1 := fun e =>
    (rand e).frame F1 dsw_own
  have room1 := F1.stackRoom hroom
  have hsL : blk.length < 2 ^ 24 := by omega
  cases hsm : s.small with
  | false =>
    have has : s.hasTt = true := by rw [arr.1, hsm]; rfl
    obtain ⟨treg, td, ts, _⟩ := core.ttReg has
    have le4 : 4 * blk.length ≤ 4 * cap s := by omega
    have treg' : Reg m L.tb L.t (4 * blk.length) := treg.sub (Nat.le_refl _) (by omega)
    have td' : Disj L.tb L.t (4 * blk.length) L.db L.d 64144 := by
      unfold Disj at td ⊢; omega
    have ts' : Disj L.tb L.t (4 * blk.length) L.sb L.s 80 := by
      unfold Disj at ts ⊢; omega
    have tt_own : ∀ b k, Bytes L.tb L.t (4 * blk.length) b k → Own L s b k := by
      intro b k ⟨e, a, c⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨has, e, a, by omega⟩)))
    have mem1 : FastMem L blk.length m1 := by
      refine ⟨F1.reg hD, hd, core.talign, F1.reg treg', td', ?_⟩
      have := core.tt
      rw [has] at this
      exact keep1 _ _ this (by rw [encodePtr_length]; omega)
    have T1 : Arr32 m1 L.tb L.t blk.length (fun j => ((blockOf blk).tt[j]!).toBitVec) := by
      intro k hk
      rw [htt]
      refine F1.at_ (syms.tt hsm k (by omega)) fun y a b ⟨e, _⟩ => ?_
      rw [enc32_length] at b
      unfold Disj at td'
      omega
    rw [hsm] at g1
    simp only [Bool.false_eq_true, ↓reduceIte] at g1
    obtain ⟨m2, g2, F2, T2, W2⟩ := run_fast E L x m1 (Own L s) dsw_own blk tt_own s.origPtr bs
      s.blockRandomised hsL (by omega) lvl.2 (by omega) (hlen ▸ syms.nblock) mem1 T1 A1 horig1
      hlevel1 hrnd1 rand1
    have F2' : Frame (OutW L s) m1 m2 := F2.mono fun b k c => by
      rcases c with ⟨e, c⟩ | ⟨e, a, c⟩
      · exact Or.inl ⟨e, by omega⟩
      · exact Or.inr (Or.inl ⟨has, e, a, by omega⟩)
    obtain ⟨k, hk, run⟩ := g1.trans g2
    refine ⟨k, by omega, _, _, m2, run, F1'.trans F2', rfl, rfl, (by
      show _ = Bits.ofBitVec (BitVec.ofNat 32 blk.length)
      rw [hlen]
      exact syms.nblock),
      fun _ => ?_, fun c => by simp at c, rfl⟩
    -- the exit's memory
    have links := fastTT_links blk hsL
    have w := first_walk (fastTT blk) s.blockRandomised ((fastTT blk)[s.origPtr]! >>> 8).toNat
    have t1 := links s.origPtr (by omega)
    have t2 := links _ t1
    have keep2 : ∀ o bs', At m1 L.db o bs' → L.d ≤ o → o + bs'.length ≤ L.d + 24 ∨
        L.d + 32 ≤ o ∧ o + bs'.length ≤ L.d + 60 ∨
        L.d + 3152 ≤ o ∧ o + bs'.length ≤ L.d + 64144 → At m2 L.db o bs' := by
      intro o bs' ha h0 c
      refine F2.at_ ha fun k a b d => ?_
      unfold Disj at td'
      rcases d with ⟨_, d⟩ | ⟨e, d1, d2⟩
      · omega
      · omega
    have F12 : Frame (OutW L s) m m2 := F1'.trans F2'
    have X : ExitState L (fastState blk s.origPtr s.blockRandomised s.storedBlockCRC) m2 := by
      refine
        { dreg := F12.reg hD, sreg := F12.reg core.sreg, dalign := hd, salign := core.salign,
          apart := core.ds,
          strm := keep2 _ _ strm1 (by omega) (by rw [Layout.sp, encodePtr_length]; omega),
          level := ⟨bs, lvl.2, ?_, keep2 _ _ hlevel1 (by omega) (by rw [enc32_length]; omega)⟩,
          nb := ?_,
          state := keep2 _ _ st (by omega) (by rw [enc32_length]; omega),
          rnd := keep2 _ _ hrnd1 (by omega) (by simp),
          ch := keep2 _ _ ch (by omega) (by simp),
          len := keep2 _ _ len (by omega) (by rw [enc32_length]; omega),
          first := W2,
          crc := keep2 _ _ crc (by omega) (by rw [enc32_length]; omega),
          storedCrc := keep2 _ _ hcrc1 (by omega) (by rw [enc32_length]; omega),
          tposLt := ?_, usedLe := ?_, lenLt := ?_, rnLt := fun e => ?_, rtLt := fun e => ?_ }
      · show blk.length ≤ 100000 * bs
        omega
      · show blk.length + 8 < 2 ^ 31
        omega
      · show (Walk.next (fastTT blk) s.blockRandomised _).2.tPos < blk.length
        rw [w.1]; exact t2
      · show (Walk.next (fastTT blk) s.blockRandomised _).2.used ≤ blk.length + 2
        rw [w.2.1]; omega
      · show 0 < 2 ^ 31
        omega
      · show (Walk.next (fastTT blk) s.blockRandomised _).2.rand.rNToGo < 2 ^ 31
        rw [(w.2.2 e).1]; omega
      · show (Walk.next (fastTT blk) s.blockRandomised _).2.rand.rTPos < 512
        rw [(w.2.2 e).2]; omega
    have ttp2 : At m2 L.db (L.d + 3152) (encodePtr (.mem L.tb (L.t : Int))) :=
      keep2 _ _ mem1.ttp (by omega) (by rw [encodePtr_length]; omega)
    exact { X with
      ttp := ttp2, table := T2, links := links, talign := core.talign,
      treg := F12.reg treg', tapartD := td', tapartS := ts' }
  | true =>
    have has : s.hasLl16 = true := by rw [arr.2.1, hsm]
    have has4 : s.hasLl4 = true := by rw [arr.2.2, hsm]
    obtain ⟨treg, td, ts, _⟩ := core.llReg has
    obtain ⟨lreg, ld, ls, _, lt⟩ := core.ll4Reg has4
    have treg' : Reg m L.tb L.t (2 * blk.length) := treg.sub (Nat.le_refl _) (by omega)
    have lreg' : Reg m L.lb L.l ((blk.length + 1) / 2) := lreg.sub (Nat.le_refl _) (by omega)
    have td' : Disj L.tb L.t (2 * blk.length) L.db L.d 64144 := by
      unfold Disj at td ⊢; omega
    have ts' : Disj L.tb L.t (2 * blk.length) L.sb L.s 80 := by
      unfold Disj at ts ⊢; omega
    have ld' : Disj L.lb L.l ((blk.length + 1) / 2) L.db L.d 64144 := by
      unfold Disj at ld ⊢; omega
    have ls' : Disj L.lb L.l ((blk.length + 1) / 2) L.sb L.s 80 := by
      unfold Disj at ls ⊢; omega
    have lt' : Disj L.lb L.l ((blk.length + 1) / 2) L.tb L.t (2 * blk.length) := by
      unfold Disj at lt ⊢; omega
    have small_own : ∀ b k, SmallW L blk.length b k → Own L s b k := by
      intro b k c
      rcases c with ⟨e, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩
      · exact Or.inl ⟨e, by omega, by omega⟩
      · exact Or.inl ⟨e, by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨has, e, a, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨has4, e, a, by omega⟩))))
    have small_out : ∀ b k, SmallW L blk.length b k → OutW L s b k := by
      intro b k c
      rcases c with ⟨e, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩
      · exact Or.inl ⟨e, by omega⟩
      · exact Or.inl ⟨e, by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨has, e, a, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨has4, e, a, by omega⟩))
    have l16p := core.ll16
    have l4p := core.ll4
    rw [has] at l16p
    rw [has4] at l4p
    have mem1 : SmallMem L blk.length s.origPtr bs s.blockRandomised blk m1 :=
      ⟨F1.reg hD, hd, core.talign, F1.reg treg', F1.reg lreg', td', ld', lt',
        keep1 _ _ l16p (by rw [encodePtr_length]; omega),
        keep1 _ _ l4p (by rw [encodePtr_length]; omega), horig1, hlevel1, hrnd1, A1⟩
    have h16 : ∀ j < blk.length,
        At m1 L.tb (L.t + 2 * j) (encode 16 (BitVec.ofNat 16 (blk.getD j 0).toNat)) := by
      intro j hj
      have e : s.tt[j]!.toBitVec.setWidth 16 = BitVec.ofNat 16 (blk.getD j 0).toNat := by
        have hj' : j < s.tt.size := by omega
        have a := sym.tt_lt j hj'
        have b : blk.getD j 0 = s.tt[j]!.toUInt8 := by
          rw [hblk, block, getElem!_pos s.tt j hj']
          simp [List.getD, hj']
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, UInt32.toNat_toBitVec, BitVec.toNat_ofNat, b,
          UInt32.toNat_toUInt8]
        omega
      rw [← e]
      refine F1.at_ (syms.ll16 hsm j (by omega)) fun y a b ⟨c, _⟩ => ?_
      rw [enc16_length] at b
      unfold Disj at td'
      omega
    have h4 : IntBytes m1 L.lb L.l ((blk.length + 1) / 2) := by
      intro i hi
      obtain ⟨y, hy, ok⟩ := core.ll4Bits has4 i (by omega)
      refine ⟨y, F1.at_ hy fun z a b ⟨c, _⟩ => ?_, ok⟩
      rw [List.length_singleton] at b
      unfold Disj at ld'
      omega
    rw [hsm] at g1
    simp only [↓reduceIte] at g1
    obtain ⟨m2, jv, g2, F2, mem2, ll2, W2⟩ := run_small E hc L x m1 (Own L s) blk s.origPtr bs
      s.blockRandomised small_own rand1 room1 lvl.2 (by omega) (by omega) (hlen ▸ syms.nblock)
      mem1 h16 h4
    obtain ⟨k, hk, run⟩ := g1.trans g2
    have hk7 : k ≤ 7 * s.tt.size + 4400 := Nat.le_trans hk (by rw [hlen]; omega)
    refine ⟨k, hk7, _, _, m2, run, F1'.trans (F2.mono small_out), rfl, rfl,
      (by
      show _ = Bits.ofBitVec (BitVec.ofNat 32 blk.length)
      rw [hlen]
      exact syms.nblock), fun c => by simp at c, fun _ => ?_, rfl⟩
    -- the exit's memory
    have w := first_walk (smallTT blk s.origPtr) s.blockRandomised s.origPtr
    have parts := smallTT_parts blk s.origPtr (by omega) hsL s.origPtr (by omega)
    have t1 := smallLinks_lt blk s.origPtr (by omega) s.origPtr (by omega)
    have keep2 : ∀ o bs', At m1 L.db o bs' → L.d ≤ o → o + bs'.length ≤ L.d + 24 ∨
        L.d + 32 ≤ o ∧ o + bs'.length ≤ L.d + 60 ∨
        L.d + 3152 ≤ o ∧ o + bs'.length ≤ L.d + 64144 → At m2 L.db o bs' := by
      intro o bs' ha h0 c
      refine F2.at_ ha fun k a b d => ?_
      unfold Disj at td' ld'
      rcases d with ⟨_, d⟩ | ⟨e, d1, d2⟩ | ⟨e, d1, d2⟩ | ⟨e, d1, d2⟩
      · omega
      · omega
      · omega
      · omega
    have F12 : Frame (OutW L s) m m2 := F1'.trans (F2.mono small_out)
    have X : ExitState L
        (smallState blk s.origPtr s.blockRandomised s.storedBlockCRC) m2 := by
      refine
        { dreg := F12.reg hD, sreg := F12.reg core.sreg, dalign := hd, salign := core.salign,
          apart := core.ds,
          strm := keep2 _ _ strm1 (by omega) (by rw [Layout.sp, encodePtr_length]; omega),
          level := ⟨bs, lvl.2, ?_, keep2 _ _ hlevel1 (by omega) (by rw [enc32_length]; omega)⟩,
          nb := ?_,
          state := keep2 _ _ st (by omega) (by rw [enc32_length]; omega),
          rnd := keep2 _ _ hrnd1 (by omega) (by simp),
          ch := keep2 _ _ ch (by omega) (by simp),
          len := keep2 _ _ len (by omega) (by rw [enc32_length]; omega),
          first := W2,
          crc := keep2 _ _ crc (by omega) (by rw [enc32_length]; omega),
          storedCrc := keep2 _ _ hcrc1 (by omega) (by rw [enc32_length]; omega),
          tposLt := ?_, usedLe := ?_, lenLt := ?_, rnLt := fun e => ?_, rtLt := fun e => ?_ }
      · show blk.length ≤ 100000 * bs
        omega
      · show blk.length + 8 < 2 ^ 31
        omega
      · show (Walk.next (smallTT blk s.origPtr) s.blockRandomised _).2.tPos < blk.length
        rw [w.1, parts.2.2]; exact t1
      · show (Walk.next (smallTT blk s.origPtr) s.blockRandomised _).2.used ≤ blk.length + 2
        rw [w.2.1]; omega
      · show 0 < 2 ^ 31
        omega
      · show (Walk.next (smallTT blk s.origPtr) s.blockRandomised _).2.rand.rNToGo < 2 ^ 31
        rw [(w.2.2 e).1]; omega
      · show (Walk.next (smallTT blk s.origPtr) s.blockRandomised _).2.rand.rTPos < 512
        rw [(w.2.2 e).2]; omega
    exact { X with
      eq := rfl, hp := by omega, hL := hsL, mem := ⟨bs, mem2⟩, links := ll2, tapartS := ts',
      lapartS := ls' }

/-! ## `Hyps` of the output loops -/

theorem at_read {m : Mem} {b o : Nat} {bs : List Byte} {obj : Obj} (h : At m b o bs)
    (hb : m[b]? = some obj) : readBytes obj.bytes o bs.length = bs := by
  obtain ⟨obj', hb', _, hr⟩ := h.bytes
  rw [hb, Option.some.injEq] at hb'
  exact hb' ▸ hr

theorem at_read' {m : Mem} {b o n : Nat} {bs : List Byte} {obj : Obj} (h : At m b o bs)
    (hb : m[b]? = some obj) (e : bs.length = n) : readBytes obj.bytes o n = bs :=
  e ▸ at_read h hb

theorem reg_obj {m : Mem} {b o n : Nat} {obj : Obj} (h : Reg m b o n) (hb : m[b]? = some obj) :
    obj.live = true ∧ obj.writable = true ∧ o + n ≤ obj.bytes.size := by
  obtain ⟨obj', hb', h'⟩ := h
  rw [hb, Option.some.injEq] at hb'
  exact hb' ▸ h'

/-- The exit block's save (`decompress.c:619-646`) changes none of this. -/
theorem ExitState.save {L o m m'} (h : ExitState L o m) (F : Frame (SaveW L) m m') :
    ExitState L o m' := by
  have keep : ∀ q bs, At m L.db q bs → q + bs.length ≤ L.d + 64036 → At m' L.db q bs := by
    intro q bs ha c
    refine F.at_ ha fun k a b ⟨_, d, _⟩ => ?_
    omega
  have e32 : ∀ q (v : BitVec 32), At m L.db q (encode 32 v) → q + 4 ≤ L.d + 64036 →
      At m' L.db q (encode 32 v) := fun q v a c => keep q _ a (by rw [enc32_length]; exact c)
  have e8 : ∀ q (y : Byte), At m L.db q [y] → q + 1 ≤ L.d + 64036 → At m' L.db q [y] :=
    fun q y a c => keep q _ a (by rw [List.length_singleton]; exact c)
  obtain ⟨bs, hbs, hn, hl⟩ := h.level
  exact
    { h with
      dreg := F.reg h.dreg
      sreg := F.reg h.sreg
      strm := keep _ _ h.strm (by rw [Layout.sp, encodePtr_length]; omega)
      level := ⟨bs, hbs, hn, e32 _ _ hl (by omega)⟩
      state := e32 _ _ h.state (by omega)
      rnd := e8 _ _ h.rnd (by omega)
      ch := e8 _ _ h.ch (by omega)
      len := e32 _ _ h.len (by omega)
      first :=
        ⟨e32 _ _ h.first.tpos (by omega), e32 _ _ h.first.k0 (by omega),
          e32 _ _ h.first.used (by omega), fun r => e32 _ _ (h.first.rn r) (by omega),
          fun r => e32 _ _ (h.first.rt r) (by omega)⟩
      crc := e32 _ _ h.crc (by omega)
      storedCrc := e32 _ _ h.storedCrc (by omega) }

open Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST in
/-- What of fast mode's `Hyps` the caller supplies: the output buffer, the stream's output
fields, and the constant tables `BZ2_crc32Table` and `BZ2_rNums`. -/
structure CallerFast (glob : String → Ptr) (m : Mem) (U : Lay) (A : Nat) (lo hi : BitVec 32)
    (rnd : Bool) (nb : Nat) : Prop where
  rnums : rnd = true → RandOk glob m U
  b_ptr : U.oo < U.limit → U.nextOut = .mem U.ob U.oo
  b_obj : U.oo < U.limit → m[U.ob]? = some U.obuf
  b_live : U.oo < U.limit → U.obuf.live = true
  b_wr : U.oo < U.limit → U.obuf.writable = true
  b_size : U.oo < U.limit → U.limit ≤ U.obuf.bytes.size
  c_glob : glob "BZ2_crc32Table" = .mem U.cb U.co
  c_obj : m[U.cb]? = some U.ocrc
  c_live : U.ocrc.live = true
  c_align : U.co % 4 = 0
  c_size : U.co + 1024 ≤ U.ocrc.bytes.size
  c_entries : ∀ i < 256,
    readBytes U.ocrc.bytes (U.co + 4 * i) 4 = encode 32 (Crc.table[i]!).toBitVec
  s_b : Apart U.inState U.inBuffer
  z_b : Apart U.inStream U.inBuffer
  t_b : Apart (U.inTable nb) U.inBuffer
  c_s : U.cb ≠ U.sb
  c_z : U.cb ≠ U.zb
  c_b : U.oo < U.limit → U.cb ≠ U.ob
  next : readBytes U.oz.bytes (U.zo + 24) 8 = encodePtr U.nextOut
  avail : readBytes U.oz.bytes (U.zo + 32) 4 = encode 32 (BitVec.ofNat 32 A)
  lo : readBytes U.oz.bytes (U.zo + 36) 4 = encode 32 lo
  hi : readBytes U.oz.bytes (U.zo + 40) 4 = encode 32 hi
  A32 : A < 2 ^ 32
  room : U.oo + A = U.limit

open Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST in
/-- **Fast mode's `Hyps`** (`bzlib.c:536-682`), after the exit block has saved the locals. -/
theorem FastExit.hyps {L o m m'} (h : FastExit L o m) {x : Locals}
    (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 o.nblock)) (F : Frame (SaveW L) m m')
    (S : Saved L x m') (glob : String → Ptr) (U : Lay) (A : Nat) (lo hi : BitVec 32)
    (sb : U.sb = L.db) (so : U.so = L.d) (zb : U.zb = L.sb) (zo : U.zo = L.s)
    (tb : U.tb = L.tb) (tof : U.tof = L.t) (os : m'[L.db]? = some U.os)
    (oz : m'[L.sb]? = some U.oz) (ott : m'[L.tb]? = some U.ott)
    (c : CallerFast glob m' U A lo hi o.randomised o.nblock) : Hyps glob m' U o A lo hi := by
  have X := h.toExitState.save F
  have td := h.tapartD
  have ts := h.tapartS
  have ds := h.apart
  unfold Disj at td ts ds
  have S1 := reg_obj X.dreg os
  have S2 := reg_obj X.sreg oz
  have S3 := reg_obj (F.reg h.treg) ott
  have rd : ∀ q (v : BitVec 32), At m' L.db q (encode 32 v) →
      readBytes U.os.bytes q 4 = encode 32 v := fun q v a => at_read' a os (enc32_length v)
  have rd1 : ∀ q (y : Byte), At m' L.db q [y] → readBytes U.os.bytes q 1 = [y] :=
    fun q y a => at_read' a os rfl
  obtain ⟨bs, hbs, hn, hl⟩ := X.level
  have keep : ∀ q bs, At m L.db q bs → q + bs.length ≤ L.d + 64036 → At m' L.db q bs := by
    intro q bs ha c
    refine F.at_ ha fun k a b ⟨_, d, _⟩ => ?_
    omega
  have table : ∀ i < o.nblock, At m' L.tb (L.t + 4 * i) (encode 32 (o.tt[i]!).toBitVec) := by
    intro i hi
    refine F.at_ (h.table i hi) fun k a b ⟨e, d, f⟩ => ?_
    rw [enc32_length] at b
    omega
  have lay : LayOk glob m' U :=
    { s_obj := by rw [sb]; exact os
      s_live := S1.1
      s_wr := S1.2.1
      s_size := by rw [so]; exact Nat.le_trans (by omega) S1.2.2
      s_align := by rw [so]; exact h.dalign
      z_obj := by rw [zb]; exact oz
      z_live := S2.1
      z_wr := S2.2.1
      z_size := by rw [zo]; exact Nat.le_trans (by omega) S2.2.2
      z_align := by rw [zo]; exact h.salign
      b_ptr := c.b_ptr
      b_obj := c.b_obj
      b_live := c.b_live
      b_wr := c.b_wr
      b_size := c.b_size
      t_obj := by rw [tb]; exact ott
      t_live := S3.1
      t_align := by have := h.talign; rw [tof]; omega
      c_glob := c.c_glob
      c_obj := c.c_obj
      c_live := c.c_live
      c_align := c.c_align
      c_size := c.c_size
      c_entries := c.c_entries
      s_z := fun b p ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [sb] at e1; rw [so] at a1 a2; rw [zb] at e2; rw [zo] at b1 b2; omega
      s_b := c.s_b
      z_b := c.z_b
      c_s := c.c_s
      c_z := c.c_z
      c_b := c.c_b
      strm := by
        rw [so, zb, zo]
        exact at_read' X.strm os (encodePtr_length _)
      ttp := by
        rw [so, tb, tof]
        exact at_read' (keep _ _ h.ttp (by rw [encodePtr_length]; omega)) os (encodePtr_length _) }
  have tt : TT U o.tt o.nblock :=
    { size := by rw [tof]; exact S3.2.2
      entries := fun i hi => by rw [tof]; exact at_read' (table i hi) ott (enc32_length _)
      links := h.links
      t_s := fun b p ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [tb] at e1; rw [tof] at a1 a2; rw [sb] at e2; rw [so] at b1 b2; omega
      t_z := fun b p ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [tb] at e1; rw [tof] at a1 a2; rw [zb] at e2; rw [zo] at b1 b2; omega
      t_b := c.t_b }
  exact
    { lay := lay
      rnums := c.rnums
      tt := tt
      nb := X.nb
      bs := ⟨bs, hbs, hn, by rw [so]; exact rd _ _ hl⟩
      nbv := by
        have n := S.nblock
        rw [hx, bytes_ofBitVec] at n
        rw [so]
        exact rd _ _ n
      rnd := by rw [so]; exact rd1 _ _ X.rnd
      ch := by rw [so]; exact rd1 _ _ X.ch
      len := by rw [so]; exact rd _ _ X.len
      rn := fun r => by rw [so]; exact rd _ _ (X.first.rn r)
      rt := fun r => by rw [so]; exact rd _ _ (X.first.rt r)
      tpos := by rw [so]; exact rd _ _ X.first.tpos
      k0 := by rw [so]; exact rd _ _ X.first.k0
      used := by rw [so]; exact rd _ _ X.first.used
      crc := by rw [so]; exact rd _ _ X.crc
      next := c.next
      avail := c.avail
      lo := c.lo
      hi := c.hi
      A32 := c.A32
      room := c.room
      tposLt := X.tposLt
      usedLe := X.usedLe
      lenLt := X.lenLt
      rnLt := X.rnLt
      rtLt := X.rtLt }

open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL in
/-- What of small mode's `Hyps` the caller supplies, as `CallerFast`. -/
structure CallerSmall (glob : String → Ptr) (m : Mem) (U : Lay) (A : Nat) (lo hi : BitVec 32)
    (rnd : Bool) (nb : Nat) : Prop where
  rnums : rnd = true → RandOk glob m U
  b_ptr : U.oo < U.limit → U.nextOut = .mem U.ob U.oo
  b_obj : U.oo < U.limit → m[U.ob]? = some U.obuf
  b_live : U.oo < U.limit → U.obuf.live = true
  b_wr : U.oo < U.limit → U.obuf.writable = true
  b_size : U.oo < U.limit → U.limit ≤ U.obuf.bytes.size
  c_glob : glob "BZ2_crc32Table" = .mem U.cb U.co
  c_obj : m[U.cb]? = some U.ocrc
  c_live : U.ocrc.live = true
  c_align : U.co % 4 = 0
  c_size : U.co + 1024 ≤ U.ocrc.bytes.size
  c_entries : ∀ i < 256,
    readBytes U.ocrc.bytes (U.co + 4 * i) 4 = encode 32 (Crc.table[i]!).toBitVec
  s_b : Apart U.inState U.inBuffer
  z_b : Apart U.inStream U.inBuffer
  l_b : Apart (U.inLL16 nb) U.inBuffer
  q_b : Apart (U.inLL4 nb) U.inBuffer
  c_s : U.cb ≠ U.sb
  c_z : U.cb ≠ U.zb
  c_b : U.oo < U.limit → U.cb ≠ U.ob
  next : readBytes U.oz.bytes (U.zo + 24) 8 = encodePtr U.nextOut
  avail : readBytes U.oz.bytes (U.zo + 32) 4 = encode 32 (BitVec.ofNat 32 A)
  lo : readBytes U.oz.bytes (U.zo + 36) 4 = encode 32 lo
  hi : readBytes U.oz.bytes (U.zo + 40) 4 = encode 32 hi
  A32 : A < 2 ^ 32
  room : U.oo + A = U.limit

open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL in
/-- **Small mode's `Hyps`** (`bzlib.c:706-804`) at any point of the block, after a save of the
locals. -/
theorem SmallTab.hyps {L blk p o m m'} (h : SmallTab L blk p o m) {x : Locals}
    (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 o.nblock)) (F : Frame (SaveW L) m m')
    (S : Saved L x m') (glob : String → Ptr) (U : Lay) (A : Nat) (lo hi : BitVec 32)
    (sb : U.sb = L.db) (so : U.so = L.d) (zb : U.zb = L.sb) (zo : U.zo = L.s)
    (lb : U.lb = L.tb) (lof : U.lo = L.t) (qb : U.qb = L.lb) (qof : U.qo = L.l)
    (os : m'[L.db]? = some U.os) (oz : m'[L.sb]? = some U.oz) (oll : m'[L.tb]? = some U.oll)
    (oq : m'[L.lb]? = some U.oq) (c : CallerSmall glob m' U A lo hi o.randomised o.nblock) :
    Hyps glob m' U o A lo hi := by
  have X := h.toExitState.save F
  obtain ⟨mbs, M⟩ := h.mem
  have nbl : o.nblock = blk.length := h.nblock_eq
  have hp := h.hp
  have hL := h.hL
  have td := M.tapart
  have ld := M.lapart
  have ts := h.tapartS
  have ls := h.lapartS
  have ds := h.apart
  unfold Disj at td ld ts ls ds
  have S1 := reg_obj X.dreg os
  have S2 := reg_obj X.sreg oz
  have S3 := reg_obj (F.reg M.treg) oll
  have S4 := reg_obj (F.reg M.lreg) oq
  have rd : ∀ q (v : BitVec 32), At m' L.db q (encode 32 v) →
      readBytes U.os.bytes q 4 = encode 32 v := fun q v a => at_read' a os (enc32_length v)
  have rd1 : ∀ q (y : Byte), At m' L.db q [y] → readBytes U.os.bytes q 1 = [y] :=
    fun q y a => at_read' a os rfl
  obtain ⟨bs, hbs, hn, hl⟩ := X.level
  have keep : ∀ q bs, At m L.db q bs → q + bs.length ≤ L.d + 64036 → At m' L.db q bs := by
    intro q bs ha c
    refine F.at_ ha fun k a b ⟨_, d, _⟩ => ?_
    omega
  have lay : LayOk glob m' U :=
    { s_obj := by rw [sb]; exact os
      s_live := S1.1
      s_wr := S1.2.1
      s_size := by rw [so]; exact Nat.le_trans (by omega) S1.2.2
      s_align := by rw [so]; exact h.dalign
      z_obj := by rw [zb]; exact oz
      z_live := S2.1
      z_wr := S2.2.1
      z_size := by rw [zo]; exact Nat.le_trans (by omega) S2.2.2
      z_align := by rw [zo]; exact h.salign
      b_ptr := c.b_ptr
      b_obj := c.b_obj
      b_live := c.b_live
      b_wr := c.b_wr
      b_size := c.b_size
      l_obj := by rw [lb]; exact oll
      l_live := S3.1
      l_align := by have := M.talign; rw [lof]; omega
      q_obj := by rw [qb]; exact oq
      q_live := S4.1
      c_glob := c.c_glob
      c_obj := c.c_obj
      c_live := c.c_live
      c_align := c.c_align
      c_size := c.c_size
      c_entries := c.c_entries
      s_z := fun b p ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [sb] at e1; rw [so] at a1 a2; rw [zb] at e2; rw [zo] at b1 b2; omega
      s_b := c.s_b
      z_b := c.z_b
      c_s := c.c_s
      c_z := c.c_z
      c_b := c.c_b
      strm := by
        rw [so, zb, zo]
        exact at_read' X.strm os (encodePtr_length _)
      l16p := by
        rw [so, lb, lof]
        exact at_read' (keep _ _ M.l16p (by rw [encodePtr_length]; omega)) os (encodePtr_length _)
      l4p := by
        rw [so, qb, qof]
        exact at_read' (keep _ _ M.l4p (by rw [encodePtr_length]; omega)) os (encodePtr_length _) }
  have tab : LL U o.tt o.nblock (cum blk) := by
    have l16 : ∀ i < blk.length, readBytes U.oll.bytes (U.lo + 2 * i) 2 =
        encode 16 (BitVec.ofNat 16 (smallLinks blk p (cumArr blk))[i]!) := by
      intro i hi
      rw [lof]
      refine at_read' (F.at_ (h.links.lo i hi) fun k a b ⟨e, d, f⟩ => ?_) oll (enc16_length _)
      rw [enc16_length] at b
      omega
    have l4 : ∀ i < blk.length, Nibble i U.oq.bytes[U.qo + i / 2]!
        (BitVec.ofNat 8 ((smallLinks blk p (cumArr blk))[i]! >>> 16)) := by
      intro i hi
      obtain ⟨y, hy, n⟩ := h.links.hi i hi
      have hy' : At m' L.lb (L.l + i / 2) [y] := F.at_ hy fun k a b ⟨e, d, f⟩ => by
        rw [List.length_singleton] at b
        omega
      have r := at_read' hy' oq (n := 1) rfl
      obtain ⟨obj', hb', hs, _⟩ := hy'.bytes
      rw [oq, Option.some.injEq] at hb'
      subst hb'
      rw [List.length_singleton] at hs
      have e : U.oq.bytes[U.qo + i / 2]! = y := by
        obtain ⟨ob, h1, _, g1⟩ := hy'
        rw [oq, Option.some.injEq] at h1
        subst h1
        have := g1 0 (by simp)
        rw [Nat.add_zero] at this
        rw [qof, getElem!_def, this]
        rfl
      rw [e, Nat.shiftRight_eq_div_pow]
      exact n
    have cw : ∀ j ≤ 256, readBytes U.os.bytes (U.so + 1096 + 4 * j) 4 =
        encode 32 (BitVec.ofNat 32 (cumArr blk)[j]!) := by
      intro j hj
      rw [so, cumArr_get_nat blk j hj]
      refine rd _ _ (keep _ _ (M.cftab j (by omega)) (by rw [enc32_length]; omega))
    have T := smallState_LL U blk p hp hL o.randomised o.storedCrc
      (by rw [lof]; exact S3.2.2) (by rw [qof]; exact S4.2.2) l16 l4 cw
      (fun b k ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [lb] at e1; rw [lof] at a1 a2; rw [sb] at e2; rw [so] at b1 b2; omega)
      (fun b k ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [lb] at e1; rw [lof] at a1 a2; rw [zb] at e2; rw [zo] at b1 b2; omega)
      (nbl ▸ c.l_b)
      (fun b k ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [qb] at e1; rw [qof] at a1 a2; rw [sb] at e2; rw [so] at b1 b2; omega)
      (fun b k ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩ => by
        rw [qb] at e1; rw [qof] at a1 a2; rw [zb] at e2; rw [zo] at b1 b2; omega)
      (nbl ▸ c.q_b)
    rw [nbl, h.tt_eq]
    exact T
  exact
    { lay := lay
      rnums := c.rnums
      tab := ⟨_, tab⟩
      nb := X.nb
      bs := ⟨bs, hbs, hn, by rw [so]; exact rd _ _ hl⟩
      nbv := by
        have n := S.nblock
        rw [hx, bytes_ofBitVec] at n
        rw [so]
        exact rd _ _ n
      rnd := by rw [so]; exact rd1 _ _ X.rnd
      ch := by rw [so]; exact rd1 _ _ X.ch
      len := by rw [so]; exact rd _ _ X.len
      rn := fun r => by rw [so]; exact rd _ _ (X.first.rn r)
      rt := fun r => by rw [so]; exact rd _ _ (X.first.rt r)
      tpos := by rw [so]; exact rd _ _ X.first.tpos
      k0 := by rw [so]; exact rd _ _ X.first.k0
      used := by rw [so]; exact rd _ _ X.first.used
      crc := by rw [so]; exact rd _ _ X.crc
      next := c.next
      avail := c.avail
      lo := c.lo
      hi := c.hi
      A32 := c.A32
      room := c.room
      tposLt := X.tposLt
      usedLe := X.usedLe
      lenLt := X.lenLt
      rnLt := X.rnLt
      rtLt := X.rtLt }

open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL in
/-- **Small mode's `Hyps`** (`bzlib.c:706-804`), after the exit block has saved the locals. -/
theorem SmallExit.hyps {L blk p o m m'} (h : SmallExit L blk p o m) {x : Locals}
    (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 o.nblock)) (F : Frame (SaveW L) m m')
    (S : Saved L x m') (glob : String → Ptr) (U : Lay) (A : Nat) (lo hi : BitVec 32)
    (sb : U.sb = L.db) (so : U.so = L.d) (zb : U.zb = L.sb) (zo : U.zo = L.s)
    (lb : U.lb = L.tb) (lof : U.lo = L.t) (qb : U.qb = L.lb) (qof : U.qo = L.l)
    (os : m'[L.db]? = some U.os) (oz : m'[L.sb]? = some U.oz) (oll : m'[L.tb]? = some U.oll)
    (oq : m'[L.lb]? = some U.oq) (c : CallerSmall glob m' U A lo hi o.randomised o.nblock) :
    Hyps glob m' U o A lo hi :=
  h.tab.hyps hx F S glob U A lo hi sb so zb zo lb lof qb qof os oz oll oq c

end Bzip2.Bridge.Fn.BZ2_decompress

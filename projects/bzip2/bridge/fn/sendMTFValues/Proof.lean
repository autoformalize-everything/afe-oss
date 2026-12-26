import fn.sendMTFValues.StateEntry
import fn.sendMTFValues.Choose
import fn.sendMTFValues.Codes
import fn.sendMTFValues.Write

/-!
# `sendMTFValues`: the whole call (`compress.c:238-598`)

`sendMTFValues_refines` joins the entry block and the three sections of `State.lean`:

* `entry_reaches` (`StateEntry.lean`, `compress.c:239-266`): the four stack objects, `alphaSize`;
* `choose_sectK` (`Choose.lean`, `compress.c:267-452`): `len` and `selector` are the Oracle's
  `choose mtfv (nInUse + 2)`, through `BZ2_hbMakeCodeLengths`' `Spec`;
* `codes_sectK` (`Codes.lean`, `compress.c:455-492`): `selectorMtf` and `code`, through
  `BZ2_hbAssignCodes`' `Spec`;
* `write_sectK` (`Write.lean`, `compress.c:494-598`): the bits, through `bsW`'s `Spec`;

and the return under `frame`, which kills the four stack objects. Within `fuelBound` blocks, from
a memory that meets `Hyps` and `Room` with room for 5312 bytes of stack objects, the call returns
and leaves:

* `WriterAt`: the bit writer that `zbits[0..numZ)`, `bsBuff` and `bsLive` hold is the Oracle's
  `writeMap`, `writeSelectors`, `writeLengths` and `writeSymbols` (`Compress.Stream`) of the one
  at the entry, over the tables `choose mtfv (nInUse + 2)`, with as many whole bytes out of the
  buffer as `Stream.Compress.Block.closeBlock` releases: all but the last `bsW` call's bits;
* `TablesAt`: `len`, `code` and `selector` are those tables, `selectorMtf` the selectors' MTF
  positions;
* `Unchanged callWrites`: every other byte of the caller's objects as it was (only `numZ`,
  `bsBuff`, `bsLive`, `selector`, `selectorMtf`, `len`, `code`, `rfreq`, `len_pack` and `zbits`
  from `numZ` on are written), every object of the caller with its size, kind and flags, and the
  objects after them dead (the four stack objects, and the callees').

`sendMTFValues_spec` (L4) adds the `Bzip2.Spec` side of the tables: each is a complete prefix code
(`Spec.Huffman.Complete`) and `code` holds the spec's canonical code of its lengths
(`Spec.Huffman.code`), from `Proofs.Huffman.Tables.choose_lengths` and `choose_code_getElem`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.BitIO
open Bzip2.Oracle.Compress.Huffman (Tables choose)

/-! ## What the call leaves -/

/-- What the Oracle writes after `w` for the call's map, selectors, code lengths and symbols, with
the tables `T`: `Stream.Compress.Block.writeBlock`'s four writers. -/
def blockWrite (c : Call) (T : Tables) (w : BitWriter) : BitWriter :=
  Bzip2.Oracle.Compress.Stream.writeSymbols
    (Bzip2.Oracle.Compress.Stream.writeLengths
      (Bzip2.Oracle.Compress.Stream.writeSelectors
        (Bzip2.Oracle.Compress.Stream.writeMap w (inUseArr c)) T) T) c.mtfv T

/-- The width of the last `bsW` call, the code of the last symbol with the tables `T`, as
`Stream.Compress.Block.writeBlock` returns it. -/
def blockLast (c : Call) (T : Tables) : Nat :=
  (T.len[T.selector[(c.mtfv.size - 1) / Bzip2.Oracle.Compress.Huffman.groupSize]!]!)[
    (c.mtfv[c.mtfv.size - 1]!).toNat]!

theorem oracleWrite_eq (c : Call) : oracleWrite c = blockWrite c c.tables := rfl

theorem lastBits_eq (c : Call) : lastBits c = blockLast c c.tables := rfl

/-- The memory holds the bit writer `w` (`numZ`, `zbits[0..numZ)`, `bsBuff`, `bsLive`, with the
writer's invariant), with the whole bytes before its last `last` bits out of the buffer. -/
def WriterAt (m : Mem) (c : Call) (w : BitWriter) (last : Nat) : Prop :=
  ∃ (Z : List UInt8) (buff : BitVec 32) (live : Nat),
    bsW.Holds m c.sb c.so c.zb c.zo Z buff live ∧ live ≤ 32 ∧
    buff.toNat % 2 ^ (32 - live) = 0 ∧
    bsW.writer Z buff live = w ∧ Z.length = (w.bitLen - last) / 8

/-- The struct holds the tables `T`: `nGroups` tables of `alphaSize` lengths in `len`
(`UChar len[6][258]`), their codes in `code` (`Int32 code[6][258]`), the `nSelectors` selectors in
`selector` and their move-to-front positions in `selectorMtf`. -/
structure TablesAt (m : Mem) (c : Call) (T : Tables) : Prop where
  nGroups_eq : T.nGroups = c.nGroups
  nSelectors_eq : T.selector.size = c.nSelectors
  len_bytes : ∀ t < c.nGroups, ∀ v < c.alpha,
    (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! = .val (BitVec.ofNat 8 ((T.len[t]!)[v]!))
  code_words : ∀ t < c.nGroups, ∀ v < c.alpha,
    readBytes (bytesOf m c.sb) (c.so + 39256 + 1032 * t + 4 * v) 4 =
      encode 32 (BitVec.ofNat 32 ((T.code[t]!)[v]!))
  selector_bytes : ∀ i < c.nSelectors,
    (bytesOf m c.sb)[c.so + 1704 + i]! = .val (BitVec.ofNat 8 (T.selector[i]!))
  selectorMtf_bytes : ∀ i < c.nSelectors,
    (bytesOf m c.sb)[c.so + 19706 + i]! = .val (BitVec.ofNat 8
      ((Bzip2.Proofs.Compress.Selectors.positions (List.range c.nGroups) T.selector.toList)[i]!))

theorem Coded.tablesAt {m : Mem} {c : Call} (h : Coded m c) : TablesAt m c c.tables :=
  ⟨h.nGroups_eq, h.nSelectors_eq, h.len_bytes, h.code_words, h.selector_bytes,
    h.selectorMtf_bytes⟩

/-- The bytes a call writes: `numZ`, `bsBuff` and `bsLive`, `selector`, `selectorMtf`, `len`,
`code`, `rfreq` and `len_pack` in the struct, and `zbits` from `numZ` on. -/
def callWrites (c : Call) (b i : Nat) : Prop :=
  InField c 116 4 b i ∨ InField c 640 8 b i ∨ InField c 1704 18002 b i ∨
    InField c 19706 18002 b i ∨ InField c 37708 1548 b i ∨ InField c 39256 6192 b i ∨
    InField c 45448 6192 b i ∨ InField c 51640 4128 b i ∨ (b = c.zb ∧ c.zo + c.Z.length ≤ i)

/-- Blocks of fuel that are enough: two for the entry block, the three sections' bounds and one
for the return. -/
def fuelBound : Nat := 2 + 200000000 + 262502 + 3000000 + 1

/-! ## The frame -/

theorem killStack_get (n : Nat) (m : Mem) (b : Nat) :
    (killStack n m)[b]? =
      m[b]?.map fun o => if n ≤ b ∧ o.kind = .stack then { o with live := false } else o := by
  unfold killStack
  rw [Array.getElem?_mapIdx]

theorem killStack_old {n : Nat} {m : Mem} {b : Nat} (hb : b < n) :
    (killStack n m)[b]? = m[b]? := by
  rw [killStack_get]
  cases m[b]? with
  | none => rfl
  | some o =>
    have : ¬ n ≤ b := by omega
    simp [this]

theorem bytesOf_killStack {n : Nat} {m : Mem} {b : Nat} (hb : b < n) :
    bytesOf (killStack n m) b = bytesOf m b := by
  unfold bytesOf
  rw [killStack_old hb]

theorem WriterAt.killStack {m : Mem} {c : Call} {w : BitWriter} {last n : Nat}
    (h : WriterAt m c w last) (hs : c.sb < n) (hz : c.zb < n) :
    WriterAt (killStack n m) c w last := by
  obtain ⟨Z, buff, live, ⟨⟨os, ho, h'⟩, ⟨oz, hoz, h''⟩⟩, rest⟩ := h
  exact ⟨Z, buff, live, ⟨⟨os, by rw [killStack_old hs]; exact ho, h'⟩,
    ⟨oz, by rw [killStack_old hz]; exact hoz, h''⟩⟩, rest⟩

theorem TablesAt.killStack {m : Mem} {c : Call} {T : Tables} {n : Nat} (h : TablesAt m c T)
    (hs : c.sb < n) : TablesAt (killStack n m) c T := by
  have e := bytesOf_killStack (m := m) hs
  exact ⟨h.nGroups_eq, h.nSelectors_eq, by rw [e]; exact h.len_bytes,
    by rw [e]; exact h.code_words, by rw [e]; exact h.selector_bytes,
    by rw [e]; exact h.selectorMtf_bytes⟩

/-- The memory `frame` leaves: what the run changed in the caller's objects is in `W`, and every
object after them is dead, the four stack objects included. -/
theorem unchanged_killStack {c : Call} {m m1 m' : Mem} {W : Nat → Nat → Prop}
    (keep : ∀ b < m.size, m1[b]? = m[b]?) (hsz : m1.size = m.size + 4)
    (hl : Locals m1 c m.size) (u : Unchanged W m1 m')
    (hW : ∀ b i, b < m.size → W b i → callWrites c b i) :
    Unchanged (callWrites c) m (killStack m.size m') where
  size_le := by
    have := u.size_le
    simp only [Bzip2.Bridge.killStack, Array.size_mapIdx]
    omega
  old b o hb := by
    have hlt := lt_of_get? hb
    obtain ⟨bs, h1, h2, h3⟩ := u.old b o (by rw [keep b hlt]; exact hb)
    exact ⟨bs, by rw [killStack_old hlt]; exact h1, h2,
      fun i hi => h3 i fun hw => hi (hW b i hlt hw)⟩
  new b o hb h := by
    rw [killStack_get] at h
    cases e : m'[b]? with
    | none => rw [e] at h; cases h
    | some o0 =>
      rw [e, Option.map_some] at h
      cases Option.some.inj h
      by_cases hk : o0.kind = .stack
      · simp [hb, hk]
      · simp only [hb, hk, and_false, ite_false]
        rcases Nat.lt_or_ge b m1.size with hlt | hge
        · exfalso
          have hloc : ∃ n, Local m1 b n := by
            obtain e | e | e | e : b = m.size ∨ b = m.size + 1 ∨ b = m.size + 2 ∨
                b = m.size + 3 := by omega
            all_goals subst e
            exacts [⟨_, hl.cost⟩, ⟨_, hl.fave⟩, ⟨_, hl.pos⟩, ⟨_, hl.inUse16⟩]
          obtain ⟨n, x, hx, -, -, hxk, -⟩ := hloc
          obtain ⟨bs, h1, -, -⟩ := u.old b x hx
          rw [e] at h1
          cases Option.some.inj h1
          exact hk hxk
        · exact u.new b o0 hge e

/-! ## The run -/

/-- **The run of the body**: from the entry, the four sections in turn reach the return. -/
theorem body_reaches (E : Env) (hb : bsW.Spec E (E.call "bsW"))
    (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
    (hac : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) (c : Call) (m : Mem)
    (h : AtEntry E c m) :
    ∃ k, k + 1 ≤ fuelBound ∧ ∃ m', Reach E k (entryCut c) m returnCut m' ∧
      Unchanged (callWrites c) m (killStack m.size m') ∧ Written m' c ∧ Coded m' c ∧
      c.sb < m.size ∧ c.zb < m.size := by
  obtain ⟨m1, r1, h1, keep, hsz⟩ := entry_reaches E c m h
  obtain ⟨k2, hk2, m2, r2, u2, h2⟩ := choose_sectK E hmk c m.size m1 h1
  obtain ⟨k3, hk3, m3, r3, u3, h3⟩ := codes_sectK E hac c m.size m2 h2
  obtain ⟨k4, hk4, m4, r4, u4, h4⟩ := write_sectK E hb c m.size m3 h3
  have hsb := h.hyps.s_obj.lt
  have hzb := h.hyps.z_obj.lt
  refine ⟨2 + k2 + k3 + k4, by unfold fuelBound; omega, m4, ((r1.trans r2).trans r3).trans r4,
    ?_, h4, ?_, hsb, hzb⟩
  · have u : Unchanged (fun b i => chooseWrites c m.size b i ∨ codeWrites c m.size b i ∨
        writeWrites c m.size b i) m1 m4 :=
      ((u2.mono fun _ _ x => Or.inl x).trans (u3.mono fun _ _ x => Or.inr (Or.inl x))).trans
        (u4.mono fun _ _ x => Or.inr (Or.inr x))
    refine unchanged_killStack keep hsz h1.locals u ?_
    intro b i hb' hw
    unfold chooseWrites codeWrites writeWrites at hw
    unfold callWrites
    rcases hw with (x | x | x | x | x | x) | (x | x | x) | (x | x | x | x)
    all_goals first
      | (exfalso; omega)
      | tauto
  · -- `Coded` of the second section survives the third, which writes no table
    obtain ⟨hcut, hcoded⟩ := h3
    have hs := hcut.locals.s_lt
    have hz := hcut.hyps.z_ne
    have hg := nGroups_bounds c
    have ha : c.alpha ≤ 258 := (alpha_bounds hcut.hyps.toInputs).2
    have hn : c.nSelectors ≤ 18002 := (assert_bounds hcut.hyps.toInputs).2.2.1.2
    have hsb3 := hcut.hyps.s_obj.lt
    have nw : ∀ i, c.so + 1704 ≤ i → ¬ writeWrites c m.size c.sb i := by
      intro i hi hw
      unfold writeWrites InField at hw
      omega
    refine ⟨⟨hcoded.nGroups_eq, hcoded.nSelectors_eq, ?_, ?_⟩, ?_, ?_⟩
    · intro t ht v hv
      rw [u4.byte hsb3 (nw _ (by omega))]
      exact hcoded.len_bytes t ht v hv
    · intro i hi
      rw [u4.byte hsb3 (nw _ (by omega))]
      exact hcoded.selector_bytes i hi
    · intro t ht v hv
      rw [u4.read hsb3 fun i h1 _ => nw i (by omega)]
      exact hcoded.code_words t ht v hv
    · intro i hi
      rw [u4.byte hsb3 (nw _ (by omega))]
      exact hcoded.selectorMtf_bytes i hi

/-- **`sendMTFValues` refines the Oracle** (L2, L3). For every `E` whose `bsW`,
`BZ2_hbMakeCodeLengths` and `BZ2_hbAssignCodes` meet their `Spec`s, every call `c` and every
memory with room for 5312 bytes of stack objects that meets `Hyps` (the `EState` as
`generateMTFValues` leaves it, `verbosity < 2`, the bit writer's fields) and `Room` (room in
`zbits` for the bits it writes), the lifted function returns within `fuelBound` blocks, with the
same memory for every fuel past it, and that memory

* holds in `zbits[0..numZ)`, `bsBuff` and `bsLive` the bit writer the Oracle's `writeMap`,
  `writeSelectors`, `writeLengths` and `writeSymbols` leave after the one at the entry, with the
  tables `choose mtfv (nInUse + 2)`, and as many whole bytes out of the buffer as
  `Stream.Compress.Block.closeBlock` releases (`blockLast`: the last symbol's bits stay);
* holds those tables in `len`, `code`, `selector` and `selectorMtf`;
* is the entry's memory but for the bytes `callWrites` names, with every object after the
  caller's dead. -/
theorem sendMTFValues_refines (E : Env) (hb : bsW.Spec E (E.call "bsW"))
    (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
    (hac : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) (c : Call) (m : Mem)
    (hs : StackRoom E m 5312) (h : Hyps m c) (hr : Room m c) :
    ∃ m', (∀ fuel, fuelBound ≤ fuel →
        (lifted E fuel (.mem c.sb c.so)).run m = .ok ((), m')) ∧
      WriterAt m' c (blockWrite c (choose c.mtfv (c.nInUse + 2)) (bsW.writer c.Z c.buff c.live))
        (blockLast c (choose c.mtfv (c.nInUse + 2))) ∧
      TablesAt m' c (choose c.mtfv (c.nInUse + 2)) ∧
      Unchanged (callWrites c) m m' := by
  obtain ⟨k, hk, m', r, u, w, cd, hsb, hzb⟩ := body_reaches E hb hmk hac c m ⟨h, hr, hs⟩
  refine ⟨killStack m.size m', fun fuel hfuel => ?_, ?_, cd.tablesAt.killStack hsb, u⟩
  · have e := r (fuel - k - 1 + 1)
    rw [show fuel - k - 1 + 1 + k = fuel by omega, return_block] at e
    exact run_frame _ m () m' e
  · obtain ⟨Z, buff, live, hold, hl, hbuff, hw, hz⟩ := w
    exact WriterAt.killStack ⟨Z, buff, live, hold, hl, hbuff, hw, hz⟩ hsb hzb

end Bzip2.Bridge.Fn.sendMTFValues

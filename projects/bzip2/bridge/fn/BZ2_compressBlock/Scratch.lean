import fn.BZ2_compressBlock.Header
import Bzip2.Proofs.Compress.MtfFacts
import Bzip2.Proofs.Compress.Selectors

/-! # The other bytes a closing changes

`Leaves` (`Closed.lean`) says what `numZ`, `zbits`, `combinedCRC`, `bsBuff` and `bsLive` are after
the call. This file accounts for every other byte of the state and the workspaces.

* `Untouched`, for an empty block: no other byte of the caller's memory changes.
* `Scratch`, for a block with data. `Edited` names the bytes that may change (`stateWrites`), and
  `StateHolds` and `OrderHolds` give, in the Oracle's terms, what the call leaves in them:
  `blockCRC`, `origPtr`, `nInUse`, `unseqToSeq`, `nMTF`, `mtfFreq`, the four coding tables and
  `arr1`.

What `Scratch` does not give a value for is what the callees' `Spec`s do not: `ftab`, `arr2` from
`zbits[numZ]` on, `arr1` past the block's `nblock` words, `rfreq`, `len_pack`, and the entries of
the coding tables that the block does not use. Their size is unchanged.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress

/-- Byte `i` is one of the `n` bytes at offset `d` of the state. -/
def InField (L : Layout) (d n i : Nat) : Prop :=
  L.state.offset + d ≤ i ∧ i < L.state.offset + d + n

/-- The bytes of the state that the closing of a block with data may change
(`bzlib_private.h:195-266`). -/
def stateWrites (L : Layout) (s : State) (i : Nat) : Prop :=
  -- `origPtr`, `zbits`, `numZ`, `nInUse`
  InField L 48 4 i ∨ InField L 80 8 i ∨ InField L 116 4 i ∨ InField L 124 4 i ∨
  -- `unseqToSeq`, at the bytes in use
  (∃ x < 256, s.rl.inUse[x]! = true ∧ i = L.state.offset + 384 + x) ∨
  -- `bsBuff`, `bsLive`, `blockCRC`, `combinedCRC`
  InField L 640 16 i ∨
  -- `nMTF` and the used entries of `mtfFreq`
  InField L 668 (4 + 4 * ((blockSyms s).nInUse + 2)) i ∨
  -- `selector`, `selectorMtf`, `len`, `code`, `rfreq`, `len_pack`
  InField L 1704 54064 i

/-- The Oracle's coding tables for the block. -/
def blockTables (s : State) : Huffman.Tables :=
  Huffman.choose (blockSyms s).syms ((blockSyms s).nInUse + 2)

/-- What the closing of a block with data leaves in the state besides the fields of `Leaves`. -/
structure StateHolds (L : Layout) (s : State) (a : Array Byte) : Prop where
  /-- `blockCRC`, finalised (`compress.c:606`). -/
  crc : readBytes a (L.state.offset + 648) 4 =
    encode 32 (Bzip2.Oracle.Crc.finalise s.rl.crc).toBitVec
  /-- `origPtr` (`compress.c:616`). -/
  origPtr : decode 32 (readBytes a (L.state.offset + 48) 4) =
    some (BitVec.ofNat 32 (ExactBwt.bwt s.rl.block s.workFactor).2)
  /-- `nInUse`, and `unseqToSeq` at the bytes in use (`compress.c:651`). -/
  nInUse : readBytes a (L.state.offset + 124) 4 =
    encode 32 (BitVec.ofNat 32 (blockSyms s).nInUse)
  unseq : ∀ x < 256, s.rl.inUse[x]! = true →
    a[L.state.offset + 384 + x]! = .val ((Mtf.makeMaps s.rl.inUse).1[x]!).toBitVec
  /-- `nMTF` and `mtfFreq` (`compress.c:651`). -/
  nMTF : readBytes a (L.state.offset + 668) 4 =
    encode 32 (BitVec.ofNat 32 (blockSyms s).syms.size)
  freq : ∀ x < (blockSyms s).nInUse + 2, readBytes a (L.state.offset + 672 + 4 * x) 4 =
    encode 32 (BitVec.ofNat 32 (((blockSyms s).syms.toList.map UInt16.toNat).count x))
  /-- `len`, `code`, `selector` and `selectorMtf` (`compress.c:652`). -/
  len : ∀ t < (blockTables s).nGroups, ∀ v < (blockSyms s).nInUse + 2,
    a[L.state.offset + 37708 + 258 * t + v]! =
      .val (BitVec.ofNat 8 (((blockTables s).len[t]!)[v]!))
  code : ∀ t < (blockTables s).nGroups, ∀ v < (blockSyms s).nInUse + 2,
    readBytes a (L.state.offset + 39256 + 1032 * t + 4 * v) 4 =
      encode 32 (BitVec.ofNat 32 (((blockTables s).code[t]!)[v]!))
  selector : ∀ i < (blockTables s).selector.size,
    a[L.state.offset + 1704 + i]! = .val (BitVec.ofNat 8 ((blockTables s).selector[i]!))
  selectorMtf : ∀ i < (blockTables s).selector.size,
    a[L.state.offset + 19706 + i]! = .val (BitVec.ofNat 8
      ((Bzip2.Proofs.Compress.Selectors.positions (List.range (blockTables s).nGroups)
        (blockTables s).selector.toList)[i]!))

/-- What the closing of a block with data leaves in `arr1`: the symbols in `mtfv[0 .. nMTF)`, and
behind them what is left of `ptr[0 .. nblock)`, the sort's order of the rotations, whose last
column is the Oracle's. -/
def OrderHolds (L : Layout) (s : State) (P : Array Byte) : Prop :=
  (∀ i < (blockSyms s).syms.size, readBytes P (L.arr1.offset + 2 * i) 2 =
    encode 16 ((blockSyms s).syms[i]!).toBitVec) ∧
  ∃ p : Array Nat, p.toList.Perm (List.range s.rl.block.size) ∧
    (∀ i < s.rl.block.size, (ExactBwt.bwt s.rl.block s.workFactor).1.data[i]? =
      some (s.rl.block.get! ((p[i]! + s.rl.block.size - 1) % s.rl.block.size))) ∧
    ∀ i < s.rl.block.size, ∀ k < 4, 2 * (blockSyms s).syms.size ≤ 4 * i + k →
      P[L.arr1.offset + 4 * i + k]! = .val ((BitVec.ofNat 32 p[i]!).extractLsb' (8 * k) 8)

/-- `m'` is `m` with other bytes in the state and the workspaces: in the state at `stateWrites`
only, and in `arr2` from the end of the block on. -/
structure Edited (L : Layout) (s : State) (m m' : Mem) : Prop where
  state : ∀ o, m[L.state.block]? = some o → ∃ a : Array Byte,
    m'[L.state.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ stateWrites L s i → a[i]! = o.bytes[i]!
  arr1 : ∀ o, m[L.arr1.block]? = some o → ∃ a : Array Byte,
    m'[L.arr1.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size
  arr2 : ∀ o, m[L.arr2.block]? = some o → ∃ a : Array Byte,
    m'[L.arr2.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i < L.z s, a[i]! = o.bytes[i]!
  ftab : ∀ o, m[L.ftab.block]? = some o → ∃ a : Array Byte,
    m'[L.ftab.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size

/-- What the closing of a block with data does to the state and the workspaces. -/
structure Scratch (L : Layout) (s : State) (m m' : Mem) : Prop where
  edited : Edited L s m m'
  state : ∀ o, m'[L.state.block]? = some o → StateHolds L s o.bytes
  arr1 : ∀ o, m'[L.arr1.block]? = some o → OrderHolds L s o.bytes

/-- What the closing of an empty block that releases `n` bytes changes: `zbits`, `numZ`, `bsBuff`
and `bsLive` in the state, and `zbits[0 .. n)`. No object is added. -/
structure Untouched (L : Layout) (s : State) (n : Nat) (m m' : Mem) : Prop where
  size : m'.size = m.size
  other : ∀ b, b ≠ L.state.block → b ≠ L.arr2.block → m'[b]? = m[b]?
  state : ∀ o, m[L.state.block]? = some o → ∃ a : Array Byte,
    m'[L.state.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ InField L 80 8 i → ¬ InField L 116 4 i → ¬ InField L 640 8 i →
      a[i]! = o.bytes[i]!
  arr2 : ∀ o, m[L.arr2.block]? = some o → ∃ a : Array Byte,
    m'[L.arr2.block]? = some { o with bytes := a } ∧ a.size = o.bytes.size ∧
    ∀ i, ¬ (L.z s ≤ i ∧ i < L.z s + n) → a[i]! = o.bytes[i]!

/-- Every byte that the closing changes, for either kind of block. -/
structure Changed (L : Layout) (s : State) (n : Nat) (m m' : Mem) : Prop where
  full : 0 < s.rl.block.size → Scratch L s m m'
  empty : s.rl.block.size = 0 → Untouched L s n m m'

theorem nInUse_le (s : State) : (blockSyms s).nInUse ≤ 256 := by
  have e : (blockSyms s).nInUse = (Mtf.makeMaps s.rl.inUse).2 :=
    Bzip2.Proofs.Compress.MtfFacts.nInUse_eq _ _
  rw [e, (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1]
  exact Bzip2.Proofs.Rle.MtfEncode.length_usedOf_le _

section
variable {L : Layout} {s : State} {m m1 m2 m' : Mem}

theorem bytes_inj {o : Obj} {a b : Array Byte} {x : Option Obj}
    (h : x = some { o with bytes := a }) (h' : x = some { o with bytes := b }) : a = b :=
  congrArg Obj.bytes (Option.some.inj (h.symm.trans h'))

theorem Edited.trans (h : Edited L s m m1) (h' : Edited L s m1 m2) : Edited L s m m2 where
  state o ho := by
    obtain ⟨a, e, z, k⟩ := h.state o ho
    obtain ⟨a', e', z', k'⟩ := h'.state _ e
    exact ⟨a', e', z'.trans z, fun i hi => (k' i hi).trans (k i hi)⟩
  arr1 o ho := by
    obtain ⟨a, e, z⟩ := h.arr1 o ho
    obtain ⟨a', e', z'⟩ := h'.arr1 _ e
    exact ⟨a', e', z'.trans z⟩
  arr2 o ho := by
    obtain ⟨a, e, z, k⟩ := h.arr2 o ho
    obtain ⟨a', e', z', k'⟩ := h'.arr2 _ e
    exact ⟨a', e', z'.trans z, fun i hi => (k' i hi).trans (k i hi)⟩
  ftab o ho := by
    obtain ⟨a, e, z⟩ := h.ftab o ho
    obtain ⟨a', e', z'⟩ := h'.ftab _ e
    exact ⟨a', e', z'.trans z⟩

theorem Kept.edited (h : Kept L s m m') (ap : Apart L) : Edited L s m m' where
  state o ho := by
    obtain ⟨a, e, z, k⟩ := h.state o ho
    refine ⟨a, e, z, fun i hi => ?_⟩
    simp only [stateWrites, InField, not_or] at hi
    obtain ⟨-, h1, h2, -, -, h3, -⟩ := hi
    exact k i (by omega) (by omega) (by omega)
  arr1 o ho := ⟨o.bytes, (h.other _ (ap.other L.arr1.block (by simp)).1
    (ap.other L.arr1.block (by simp)).2).trans ho, rfl⟩
  arr2 := h.block
  ftab o ho := ⟨o.bytes, (h.other _ (ap.other L.ftab.block (by simp)).1
    (ap.other L.ftab.block (by simp)).2).trans ho, rfl⟩

/-- The writer's calls change none of what `StateHolds` speaks of. -/
theorem StateHolds.wrote {a b : Array Byte} (h : StateHolds L s a) (hs : b.size = a.size)
    (hz : L.state.offset + 55768 ≤ a.size) (hn : (blockSyms s).nInUse ≤ 256)
    (hg : (blockTables s).nGroups ≤ 6)
    (k : ∀ i, ¬ InField L 116 4 i → ¬ InField L 640 8 i → b[i]! = a[i]!) :
    StateHolds L s b := by
  have rd (o n : Nat) (hr : L.state.offset + o + n ≤ a.size)
      (hd : o + n ≤ 116 ∨ (120 ≤ o ∧ o + n ≤ 640) ∨ 648 ≤ o) :
      readBytes b (L.state.offset + o) n = readBytes a (L.state.offset + o) n :=
    bsW.readBytes_congr _ _ _ _ (by omega) (by omega) fun i hi =>
      k _ (by unfold InField; omega) (by unfold InField; omega)
  have gt (o : Nat) (ho : 648 ≤ o) : b[L.state.offset + o]! = a[L.state.offset + o]! :=
    k _ (by unfold InField; omega) (by unfold InField; omega)
  exact {
    crc := (rd 648 4 (by omega) (by omega)).trans h.crc
    origPtr := (congrArg (decode 32) (rd 48 4 (by omega) (by omega))).trans h.origPtr
    nInUse := (rd 124 4 (by omega) (by omega)).trans h.nInUse
    unseq := fun x hx hu => (k _ (by unfold InField; omega) (by unfold InField; omega)).trans
      (h.unseq x hx hu)
    nMTF := (rd 668 4 (by omega) (by omega)).trans h.nMTF
    freq := fun x hx => by
      have := rd (672 + 4 * x) 4 (by omega) (by omega)
      rw [← Nat.add_assoc] at this
      exact this.trans (h.freq x hx)
    len := fun t ht v hv => by
      have := gt (37708 + 258 * t + v) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at this
      exact this.trans (h.len t ht v hv)
    code := fun t ht v hv => by
      have := rd (39256 + 1032 * t + 4 * v) 4 (by omega) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at this
      exact this.trans (h.code t ht v hv)
    selector := fun i hi => by
      have := gt (1704 + i) (by omega)
      rw [← Nat.add_assoc] at this
      exact this.trans (h.selector i hi)
    selectorMtf := fun i hi => by
      have := gt (19706 + i) (by omega)
      rw [← Nat.add_assoc] at this
      exact this.trans (h.selectorMtf i hi) }

/-- The trailer keeps `Scratch`. -/
theorem Scratch.wrote (h : Scratch L s m m1) (w : Wrote L s m1 m2) (ap : Apart L)
    {o : Obj} (ho : m1[L.state.block]? = some o) (hz : L.state.offset + 55768 ≤ o.bytes.size)
    (hn : (blockSyms s).nInUse ≤ 256) : Scratch L s m m2 where
  edited := h.edited.trans (w.kept.edited ap)
  state o' ho' := by
    obtain ⟨a, e, z, k⟩ := w.state o ho
    rw [e] at ho'
    cases ho'
    refine (h.state o ho).wrote z hz hn ?_ fun i h1 h2 => k i ?_ ?_
    · exact (Bzip2.Proofs.Compress.Selectors.choose_nGroups_eq _ _).trans_le
        (Bzip2.Proofs.Compress.Selectors.numTables_bounds _).2
    · unfold InField at h1; omega
    · unfold InField at h2; omega
  arr1 o' ho' := h.arr1 o' ((w.other _ (ap.other L.arr1.block (by simp)).1
    (ap.other L.arr1.block (by simp)).2).symm.trans ho')

/-- The closing of an empty block, from the bytes its writer calls leave alone. -/
theorem Kept.untouched (h : Kept L s m m') {os ob os' : Obj} {n : Nat}
    (hs : m[L.state.block]? = some os) (hb : m[L.arr2.block]? = some ob)
    (h0 : readBytes os.bytes (L.state.offset + 116) 4 = encode 32 (BitVec.ofNat 32 0))
    (hs' : m'[L.state.block]? = some os') (hn : Count L os'.bytes n) : Untouched L s n m m' where
  size := h.size
  other := h.other
  state o ho := by
    obtain ⟨a, e, z, k⟩ := h.state o ho
    exact ⟨a, e, z, fun i h1 h2 h3 => k i (by unfold InField at h1; omega)
      (by unfold InField at h2; omega) (by unfold InField at h3; omega)⟩
  arr2 o ho := by
    obtain ⟨a, e, z, k⟩ := h.block o ho
    obtain ⟨o1, o2, n', e1, e2, c, -, k'⟩ := h.tail os ob 0 hs hb ⟨by decide, h0⟩
    rw [hs'] at e1
    cases e1
    rw [hb] at ho
    cases ho
    rw [e] at e2
    cases e2
    cases hn.unique c
    refine ⟨a, e, z, fun i hi => ?_⟩
    by_cases h1 : i < L.z s
    · exact k i h1
    · exact k' i (by omega)

end

end Bzip2.Bridge.Fn.BZ2_compressBlock

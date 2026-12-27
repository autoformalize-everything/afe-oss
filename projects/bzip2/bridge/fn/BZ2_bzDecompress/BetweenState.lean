import fn.BZ2_bzDecompress.Renew
import fn.BZ2_bzDecompress.BetweenWalk
import fn.BZ2_bzDecompressEnd.Spec

/-!
# `BZ2_bzDecompress`: the memory between two calls

`Handle L g s m`: the memory `m` holds the Oracle's decompressor state `s`
(`oracle/Bzip2/Oracle/Stream/Decompress.lean:68-78`). It has one case for each `s.stage`:

* `Parsing`: `BZ2_decompress` can go on at the label `s.parser.pc`;
* `Emitting` (`BZ_X_OUTPUT`): the output functions can go on with `s.out`, and after the block
  the parser at `blkhdr1`;
* `Idle` (`BZ_X_IDLE`);
* `halted`, after an error: only what `BZ2_bzDecompressEnd` reads (`Closeable`).

The relation says nothing of the input and output windows (`next_in`, `avail_in`, `next_out`,
`avail_out`), of `pos` or of the input buffer, which change between two calls. `L`'s fields for
them (`pb`, `ib`, `io`, `inputStart`, `initialNext`) are not read.

`Kept L p` are the decompressor's bytes: the `DState`, the stream's `total_in`, `total_out`,
`state` and allocator slots (`bzlib.h:61-73`), and the block arrays that exist. `OutBytes L` are
those an output call writes (the output state, `calculatedBlockCRC` at byte 3184, `total_out`);
`Stays L p` are the rest. `Handle.frame`: any frame that writes none of `Kept L s.parser` keeps
the relation. `Closeable.closePre` (`BetweenEnd.lean`): the relation gives
`BZ2_bzDecompressEnd`'s `ClosePre`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.Bwt.Links (cum cumArr)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv InvCommon Body Saved At Reg
  Frame GrowingFrame Bytes Disj cap idx pcCode IntBytes FirstByte Arr32 LLT Nib Related
  smallLinks Failed Blocks enc32_length encodePtr_length bytes_length32 boolByte)

/-- The Oracle's decompressor between calls (`Bzip2.Oracle.Stream.Decompress.State`). -/
abbrev OState := Bzip2.Oracle.Stream.Decompress.State

/-! ## The decompressor's bytes -/

/-- The bytes that belong to the decompressor between two calls: `Held` (the `DState`, `bzalloc`,
`bzfree`, `opaque` and the block arrays), and the stream's `total_in` (bytes 12 to 19),
`total_out` and `state` (bytes 36 to 55). -/
def Kept (L : Layout) (p : PState) : Nat → Nat → Prop := fun b k =>
  Held L p b k ∨ Bytes L.sb (L.s + 12) 8 b k ∨ Bytes L.sb (L.s + 36) 20 b k

/-- The bytes of `Kept` that an output call writes (`bzlib.c:544-554`, `664-679`, `761-801`):
`state_out_ch` and `state_out_len`, `rNToGo` and `rTPos`, `tPos` and `k0`, `nblock_used`,
`calculatedBlockCRC`, and `total_out`. -/
def OutBytes (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 12) 1 b k ∨ Bytes L.db (L.d + 16) 4 b k ∨ Bytes L.db (L.d + 24) 8 b k ∨
    Bytes L.db (L.d + 60) 8 b k ∨ Bytes L.db (L.d + 1092) 4 b k ∨
    Bytes L.db (L.d + 3184) 4 b k ∨ Bytes L.sb (L.s + 36) 8 b k

/-- What an output call keeps of the decompressor's bytes. -/
def Stays (L : Layout) (p : PState) : Nat → Nat → Prop := fun b k =>
  Kept L p b k ∧ ¬ OutBytes L b k

/-- A block array: live and writable, apart from the `DState` and the stream. -/
structure WorkArray (L : Layout) (m : Mem) (b o n : Nat) : Prop where
  reg : Reg m b o n
  d : Disj b o n L.db L.d 64144
  s : Disj b o n L.sb L.s 80

/-- `Closeable.blocks` for an allocator that says nothing of its objects: it is what `Base` says of
the arrays anyway (`ttArr`, `llArr`, `ll4Arr`, `llApart`), so it asks nothing new. -/
theorem blocks_of_arrays {L : Layout} {p : PState} {m : Mem}
    (tt : p.hasTt = true → WorkArray L m L.tb L.t (4 * cap p))
    (ll16 : p.hasLl16 = true → WorkArray L m L.tb L.t (2 * cap p))
    (ll4 : p.hasLl4 = true → WorkArray L m L.lb L.l ((1 + cap p) / 2))
    (apart : p.hasLl4 = true → Disj L.lb L.l ((1 + cap p) / 2) L.tb L.t (2 * cap p))
    (all : ∀ b o k z a, L.owns b o k z a) : Blocks L p m :=
  ⟨fun e => .of_reg (tt e).reg all, fun e => .of_reg (ll16 e).reg all,
    fun e => .of_reg (ll4 e).reg all, fun _ e => apart e⟩

theorem stays_d {L : Layout} {p : PState} {k : Nat} (ds : Disj L.db L.d 64144 L.sb L.s 80)
    (h1 : L.d ≤ k) (h2 : k < L.d + 64144)
    (h3 : k < L.d + 12 ∨ (L.d + 13 ≤ k ∧ k < L.d + 16) ∨ (L.d + 20 ≤ k ∧ k < L.d + 24) ∨
      (L.d + 32 ≤ k ∧ k < L.d + 60) ∨ (L.d + 68 ≤ k ∧ k < L.d + 1092) ∨
      (L.d + 1096 ≤ k ∧ k < L.d + 3184) ∨ L.d + 3188 ≤ k) : Stays L p L.db k := by
  refine ⟨Or.inl (held_d h1 h2), ?_⟩
  unfold Disj at ds
  unfold OutBytes Bytes
  omega

theorem stays_s {L : Layout} {p : PState} {k : Nat} (ds : Disj L.db L.d 64144 L.sb L.s 80)
    (h : (L.s + 12 ≤ k ∧ k < L.s + 20) ∨ (L.s + 44 ≤ k ∧ k < L.s + 80)) :
    Stays L p L.sb k := by
  constructor
  · unfold Kept Held Bytes
    by_cases c : k < L.s + 20
    · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    by_cases c' : k < L.s + 56
    · exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  · unfold Disj at ds
    unfold OutBytes Bytes
    omega

/-- A byte of a block array is not written by an output call. -/
theorem WorkArray.stays {L : Layout} {p : PState} {m : Mem} {b o n k : Nat}
    (h : WorkArray L m b o n) (h1 : o ≤ k) (h2 : k < o + n) (held : Held L p b k) :
    Stays L p b k := by
  refine ⟨Or.inl held, ?_⟩
  have d := h.d
  have s := h.s
  unfold Disj at d s
  unfold OutBytes Bytes
  omega

/-- Two `encode 32` values at the same place are equal. -/
theorem at_enc32_inj' {m : Mem} {b o : Nat} {v w : BitVec 32} (h1 : At m b o (encode 32 v))
    (h2 : At m b o (encode 32 w)) : v = w := by
  obtain ⟨x, hx, _, e1⟩ := h1
  obtain ⟨y, hy, _, e2⟩ := h2
  rw [hx] at hy
  cases hy
  have e : encode 32 v = encode 32 w := by
    refine List.ext_getElem? fun k => ?_
    rcases Nat.lt_or_ge k 4 with c | c
    · rw [← e1 k (by rw [enc32_length]; omega), ← e2 k (by rw [enc32_length]; omega)]
    · rw [List.getElem?_eq_none (by rw [enc32_length]; omega),
        List.getElem?_eq_none (by rw [enc32_length]; omega)]
  have d := Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.decode_encode32 v
  rw [e, Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.decode_encode32 w] at d
  exact (Option.some.inj d).symm

/-! ## What every stage keeps -/

/-- What `BZ2_bzDecompressEnd` reads (`bzlib.c:862-877`): the two objects, the pointers between
them and the three array pointers; and that the arrays can be freed (`bzlib.c:870-874`): each one
that `p` has is a region of a live, writable object that meets what the allocator says of its
objects (`L.owns`), and `ll16` and `ll4` share no byte (`Blocks`). -/
structure Closeable (L : Layout) (p : PState) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  sreg : Reg m L.sb L.s 80
  dalign : L.d % 8 = 0
  salign : L.s % 8 = 0
  ds : Disj L.db L.d 64144 L.sb L.s 80
  /-- `s->strm` (`bzlib.c:815`). -/
  strm : At m L.db L.d (encodePtr L.sp)
  /-- `strm->state` (`bzlib.c:813`). -/
  slot : At m L.sb (L.s + 48) (encodePtr L.dp)
  tt : At m L.db (L.d + 3152) (encodePtr (if p.hasTt then .mem L.tb L.t else .null))
  ll16 : At m L.db (L.d + 3160) (encodePtr (if p.hasLl16 then .mem L.tb L.t else .null))
  ll4 : At m L.db (L.d + 3168) (encodePtr (if p.hasLl4 then .mem L.lb L.l else .null))
  blocks : Blocks L p m

/-- What every stage but `halted` keeps. The allocator's bytes (`L.heap`) are apart from the
`DState` and the stream, as `HeapApart` says for the calls that allocate. -/
structure Base (L : Layout) (g : Ghost) (p : PState) (m : Mem) : Prop extends Closeable L p m where
  talign : L.t % 8 = 0
  verbosity : At m L.db (L.d + 52) (encode 32 g.verbosity)
  small : At m L.db (L.d + 44) [boolByte p.small]
  totalIn : ∃ lo hi : BitVec 32, At m L.sb (L.s + 12) (encode 32 lo) ∧
    At m L.sb (L.s + 16) (encode 32 hi)
  totalOut : ∃ lo hi : BitVec 32, At m L.sb (L.s + 36) (encode 32 lo) ∧
    At m L.sb (L.s + 40) (encode 32 hi)
  ttArr : p.hasTt = true → WorkArray L m L.tb L.t (4 * cap p)
  llArr : p.hasLl16 = true → WorkArray L m L.tb L.t (2 * cap p)
  ll4Arr : p.hasLl4 = true → WorkArray L m L.lb L.l ((1 + cap p) / 2)
  llApart : p.hasLl4 = true → Disj L.lb L.l ((1 + cap p) / 2) L.tb L.t (2 * cap p)
  heapD : ∀ k, L.heap L.db k → ¬ (L.d ≤ k ∧ k < L.d + 64144)
  heapS : ∀ k, L.heap L.sb k → ¬ (L.s ≤ k ∧ k < L.s + 80)
  /-- The caller's `opaque` stays usable (`AllocatorFields` at `BZ2_bzDecompressInit`). -/
  context : Usable m L.context

/-- What `BZ2_decompress` needs beyond `Base` to go on at the label `pc` with the locals `x`:
the bit reader, the fields it reads from the label on, and the saved locals. -/
structure Resume (L : Layout) (g : Ghost) (pc : Pc) (p : PState) (x : Locals) (m : Mem) :
    Prop where
  currBlockNo : At m L.db (L.d + 48) (encode 32 g.currBlockNo)
  combinedCRC : At m L.db (L.d + 3188) (encode 32 g.combinedCRC)
  buff : At m L.db (L.d + 32) (encode 32 p.bsBuff.toBitVec)
  live : At m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 p.bsLive))
  ll4Bits : p.hasLl4 = true → IntBytes m L.lb L.l ((1 + cap p) / 2)
  body : Body L g pc x p m
  saved : pc ≠ .magic1 → Saved L x m

/-! ## The output stage's fields -/

/-- The output state `o` in the `DState` (`bzlib.c:536-804`), for a block of at most `n`
bytes. -/
structure Walking (L : Layout) (n : Nat) (o : Output.State) (m : Mem) : Prop where
  le : o.nblock ≤ n
  nbv : At m L.db (L.d + 64080) (encode 32 (BitVec.ofNat 32 o.nblock))
  rnd : At m L.db (L.d + 20) [boolByte o.randomised]
  ch : At m L.db (L.d + 12) [.val o.stateOutCh.toBitVec]
  len : At m L.db (L.d + 16) (encode 32 (BitVec.ofNat 32 o.stateOutLen))
  first : FirstByte L o.walk o.k0 o.randomised m
  crc : At m L.db (L.d + 3184) (encode 32 o.crc.toBitVec)
  storedCrc : At m L.db (L.d + 3176) (encode 32 o.storedCrc.toBitVec)
  walk : WalkOk o.nblock o.randomised o.walk
  usedLe : o.walk.used ≤ o.nblock + 2
  lenLt : o.stateOutLen < 2 ^ 31

/-- The block's table in the mode `small`: `mo` is the state that the memory's fields hold and
`o` the Oracle's. In fast mode they are the same, and `tt` holds the table
(`decompress.c:565-580`). In small mode `mo` walks `ll16`, `ll4` and `cftab` one link behind
`o` (`Related`, `decompress.c:532-561`). -/
def Tables (L : Layout) (small : Bool) (mo o : Output.State) (m : Mem) : Prop :=
  if small then
    ∃ blk p, Related blk p mo o ∧ p < blk.length ∧ blk.length < 2 ^ 24 ∧ mo.nblock = blk.length ∧
      LLT L blk.length (fun z => (smallLinks blk p (cumArr blk))[z]!) m ∧
      Arr32 m L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j)) ∧
      At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 p))
  else
    mo = o ∧ Arr32 m L.tb L.t o.nblock (fun j => (o.tt[j]!).toBitVec) ∧ LinksLt o.tt o.nblock

/-- The block `o` being written out. -/
def Writing (L : Layout) (p : PState) (o : Output.State) (m : Mem) : Prop :=
  ∃ mo, Tables L p.small mo o m ∧ Walking L (cap p) mo m

/-! ## The relation -/

/-- The parser's state without the input of a call, as between two calls (`stepAt`,
`Decompress.lean:150-154`). -/
def idleParser (p : PState) : PState := renewState p ByteArray.empty 0 0 {}

/-- **The parsing stage.** -/
structure Parsing (L : Layout) (g : Ghost) (s : OState) (m : Mem) : Prop where
  base : Base L g s.parser m
  state : At m L.db (L.d + 8) (encode 32 (pcCode s.parser.pc))
  combined : g.combinedCRC = s.combinedCrc.toBitVec
  inv : Inv s.parser.pc (idleParser s.parser)
  resume : ∃ x, Resume L g s.parser.pc s.parser x m

/-- **The output stage**: `s->state` is `BZ_X_OUTPUT` (2), and after the block the parser goes
on at `blkhdr1` (`bzlib.c:836`, `Decompress.lean:113-116`). -/
structure Emitting (L : Layout) (g : Ghost) (s : OState) (m : Mem) : Prop where
  base : Base L g s.parser m
  state : At m L.db (L.d + 8) (encode 32 (2 : BitVec 32))
  combined : g.combinedCRC = s.combinedCrc.toBitVec
  inv : Inv .blkhdr1 (idleParser { s.parser with pc := .blkhdr1 })
  resume : ∃ x, Resume L g .blkhdr1 { s.parser with pc := .blkhdr1 } x m
  block : Writing L s.parser s.out m

/-- **The idle stage**: `s->state` is `BZ_X_IDLE` (1). -/
structure Idle (L : Layout) (g : Ghost) (s : OState) (m : Mem) : Prop where
  base : Base L g s.parser m
  state : At m L.db (L.d + 8) (encode 32 (1 : BitVec 32))

/-- **The memory between two calls of `BZ2_bzDecompress`** holds the Oracle's state `s`. -/
def Handle (L : Layout) (g : Ghost) (s : OState) (m : Mem) : Prop :=
  match s.stage with
  | .parsing => Parsing L g s m
  | .output => Emitting L g s m
  | .idle => Idle L g s m
  | .halted _ => Closeable L s.parser m

theorem Handle.parsing {L g s m} (h : Handle L g s m) (e : s.stage = .parsing) :
    Parsing L g s m := by
  unfold Handle at h
  rwa [e] at h

theorem Handle.output {L g s m} (h : Handle L g s m) (e : s.stage = .output) :
    Emitting L g s m := by
  unfold Handle at h
  rwa [e] at h

theorem Handle.idle {L g s m} (h : Handle L g s m) (e : s.stage = .idle) : Idle L g s m := by
  unfold Handle at h
  rwa [e] at h

theorem Handle.closeable {L g s m} (h : Handle L g s m) : Closeable L s.parser m := by
  unfold Handle at h
  split at h
  · exact h.base.toCloseable
  · exact h.base.toCloseable
  · exact h.base.toCloseable
  · exact h

theorem Handle.of_parsing {L g s m} (h : Parsing L g s m) (e : s.stage = .parsing) :
    Handle L g s m := by
  unfold Handle
  rw [e]
  exact h

theorem Handle.of_output {L g s m} (h : Emitting L g s m) (e : s.stage = .output) :
    Handle L g s m := by
  unfold Handle
  rw [e]
  exact h

theorem Handle.of_idle {L g s m} (h : Idle L g s m) (e : s.stage = .idle) : Handle L g s m := by
  unfold Handle
  rw [e]
  exact h

/-! ## Frames -/

section frame
variable {L : Layout} {g : Ghost} {p : PState} {m m' : Mem} {W : Nat → Nat → Prop}

/-- A frame keeps the bytes it does not write. -/
theorem keep_stays (F : GrowingFrame W m m') (hW : ∀ b k, W b k → ¬ Stays L p b k)
    {b o : Nat} {bs : List Byte} (ha : At m b o bs)
    (hk : ∀ k, o ≤ k → k < o + bs.length → Stays L p b k) : At m' b o bs :=
  F.at_ ha fun k k1 k2 w => hW _ _ w (hk k k1 k2)

theorem Closeable.frame (h : Closeable L p m) (F : GrowingFrame W m m')
    (hW : ∀ b k, W b k → ¬ Stays L p b k) : Closeable L p m' := by
  have ds := h.ds
  have keep : ∀ o bs, At m L.db o bs → o = L.d ∨ L.d + 3152 ≤ o ∧ o + 8 ≤ L.d + 3184 →
      bs.length = 8 → At m' L.db o bs := fun o bs ha ho hl =>
    keep_stays F hW ha fun k k1 k2 => stays_d ds (by omega) (by omega) (by omega)
  exact
    { dreg := F.reg h.dreg
      sreg := F.reg h.sreg
      dalign := h.dalign
      salign := h.salign
      ds := h.ds
      strm := keep _ _ h.strm (Or.inl rfl) (encodePtr_length _)
      slot := keep_stays F hW h.slot fun k k1 k2 => by
        rw [encodePtr_length] at k2
        exact stays_s ds (by omega)
      tt := keep _ _ h.tt (Or.inr (by omega)) (encodePtr_length _)
      ll16 := keep _ _ h.ll16 (Or.inr (by omega)) (encodePtr_length _)
      ll4 := keep _ _ h.ll4 (Or.inr (by omega)) (encodePtr_length _)
      blocks := h.blocks.preserves F.obj }

theorem WorkArray.frame {b o n : Nat} (h : WorkArray L m b o n) (F : GrowingFrame W m m') :
    WorkArray L m' b o n :=
  ⟨F.reg h.reg, h.d, h.s⟩

/-- `Base` over a frame that keeps what stays; `total_out`, which an output call writes, has to
be integers again. -/
theorem Base.frame (h : Base L g p m) (F : GrowingFrame W m m')
    (hW : ∀ b k, W b k → ¬ Stays L p b k)
    (out : ∃ lo hi : BitVec 32, At m' L.sb (L.s + 36) (encode 32 lo) ∧
      At m' L.sb (L.s + 40) (encode 32 hi)) : Base L g p m' := by
  have ds := h.ds
  have hin : ∀ o (v : BitVec 32), At m L.sb o (encode 32 v) → o = L.s + 12 ∨ o = L.s + 16 →
      At m' L.sb o (encode 32 v) := fun o v ha ho =>
    keep_stays F hW ha fun k k1 k2 => by
      rw [enc32_length] at k2
      exact stays_s ds (by omega)
  obtain ⟨lo, hi, h1, h2⟩ := h.totalIn
  exact
    { toCloseable := h.toCloseable.frame F hW
      talign := h.talign
      verbosity := keep_stays F hW h.verbosity fun k k1 k2 => by
        rw [enc32_length] at k2
        exact stays_d ds (by omega) (by omega) (by omega)
      small := keep_stays F hW h.small fun k k1 k2 => by
        rw [List.length_singleton] at k2
        exact stays_d ds (by omega) (by omega) (by omega)
      totalIn := ⟨lo, hi, hin _ _ h1 (Or.inl rfl), hin _ _ h2 (Or.inr rfl)⟩
      totalOut := out
      ttArr := fun e => (h.ttArr e).frame F
      llArr := fun e => (h.llArr e).frame F
      ll4Arr := fun e => (h.ll4Arr e).frame F
      llApart := h.llApart
      heapD := h.heapD
      heapS := h.heapS
      context := F.usable h.context }

/-- The bytes of `ll4` stay integers. -/
theorem ll4Bits_frame (h : Base L g p m) (bits : p.hasLl4 = true →
    IntBytes m L.lb L.l ((1 + cap p) / 2)) (F : GrowingFrame W m m')
    (hW : ∀ b k, W b k → ¬ Stays L p b k) :
    p.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap p) / 2) := fun e =>
  (bits e).frame F fun _ k1 k2 w =>
    hW _ _ w ((h.ll4Arr e).stays k1 k2 (held_ll4 e k1 k2))

/-- The parser's fields at `blkhdr1` in another memory: it reads the `DState`'s bytes from 32 to
60 (the bit reader, the level and `currBlockNo`), the saved locals, the combined CRC and `ll4`. -/
theorem Resume.keep_blkhdr1 {x : Locals} {g' : Ghost} (h : Resume L g .blkhdr1 p x m)
    (cb : g'.currBlockNo = g.currBlockNo)
    (keep : ∀ o bs, At m L.db o bs → L.d + 32 ≤ o →
      (o + bs.length ≤ L.d + 60 ∨ L.d + 3192 ≤ o ∧ o + bs.length ≤ L.d + 64144) → At m' L.db o bs)
    (cc : At m' L.db (L.d + 3188) (encode 32 g'.combinedCRC))
    (ll4 : p.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap p) / 2)) :
    Resume L g' .blkhdr1 p x m' := by
  have keep4 : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) → L.d + 32 ≤ o →
      (o + 4 ≤ L.d + 60 ∨ L.d + 3192 ≤ o ∧ o + 4 ≤ L.d + 64144) →
      At m' L.db o (encode 32 v) := fun o v ha h0 h1 =>
    keep o _ ha h0 (by rw [enc32_length]; exact h1)
  have saved : ∀ o bs, At m L.db o bs → L.d + 64036 ≤ o → o + bs.length ≤ L.d + 64144 →
      At m' L.db o bs := fun o bs ha h0 h1 => keep o bs ha (by omega) (by omega)
  refine ⟨cb ▸ keep4 _ _ h.currBlockNo (by omega) (by omega), cc,
    keep4 _ _ h.buff (by omega) (by omega), keep4 _ _ h.live (by omega) (by omega), ll4, ?_,
    fun c => ?_⟩
  · have hb := h.body
    refine
      { allocator := fun c => absurd c (by decide)
        level := fun c => keep4 _ _ (hb.level c) (by omega) (by omega)
        blockCrc := fun c => absurd c (by decide)
        randomised := fun c => absurd c (by decide)
        origPtr := fun c => absurd c (by decide)
        combinedCrc := fun c => absurd c (by decide)
        map1 := fun c => absurd c (by decide)
        map2 := fun c => absurd c (by decide)
        seqToUnseq := fun c => absurd c (by decide)
        nInUse := fun c => absurd c (by decide)
        nGroups := fun c => absurd c (by decide)
        nSelectors := fun c => absurd c (by decide)
        selectorMtf := fun c => absurd c (by decide)
        selector := fun c => absurd c (by decide)
        coding := fun c => absurd c (by decide)
        row := fun c => absurd c (by decide)
        symbols := fun c => absurd c (by decide)
        run := fun c => absurd c (by decide)
        zvec := fun c => absurd c (by decide) }
  · have s := h.saved c
    exact
      { i := saved _ _ s.i (by omega) (by rw [bytes_length32]; omega)
        j := saved _ _ s.j (by omega) (by rw [bytes_length32]; omega)
        t := saved _ _ s.t (by omega) (by rw [bytes_length32]; omega)
        alphaSize := saved _ _ s.alphaSize (by omega) (by rw [bytes_length32]; omega)
        nGroups := saved _ _ s.nGroups (by omega) (by rw [bytes_length32]; omega)
        nSelectors := saved _ _ s.nSelectors (by omega) (by rw [bytes_length32]; omega)
        EOB := saved _ _ s.EOB (by omega) (by rw [bytes_length32]; omega)
        groupNo := saved _ _ s.groupNo (by omega) (by rw [bytes_length32]; omega)
        groupPos := saved _ _ s.groupPos (by omega) (by rw [bytes_length32]; omega)
        nextSym := saved _ _ s.nextSym (by omega) (by rw [bytes_length32]; omega)
        nblockMAX := saved _ _ s.nblockMAX (by omega) (by rw [bytes_length32]; omega)
        nblock := saved _ _ s.nblock (by omega) (by rw [bytes_length32]; omega)
        es := saved _ _ s.es (by omega) (by rw [bytes_length32]; omega)
        N := saved _ _ s.N (by omega) (by rw [bytes_length32]; omega)
        curr := saved _ _ s.curr (by omega) (by rw [bytes_length32]; omega)
        zt := saved _ _ s.zt (by omega) (by rw [bytes_length32]; omega)
        zn := saved _ _ s.zn (by omega) (by rw [bytes_length32]; omega)
        zvec := saved _ _ s.zvec (by omega) (by rw [bytes_length32]; omega)
        zj := saved _ _ s.zj (by omega) (by rw [bytes_length32]; omega)
        gSel := saved _ _ s.gSel (by omega) (by rw [bytes_length32]; omega)
        gMinlen := saved _ _ s.gMinlen (by omega) (by rw [bytes_length32]; omega)
        gLimit := saved _ _ s.gLimit (by omega) (by rw [encodePtr_length]; omega)
        gBase := saved _ _ s.gBase (by omega) (by rw [encodePtr_length]; omega)
        gPerm := saved _ _ s.gPerm (by omega) (by simp) }

/-- At `blkhdr1` the parser reads no byte that an output call writes. -/
theorem Resume.frame_blkhdr1 {x : Locals} (h : Resume L g .blkhdr1 p x m) (b : Base L g p m)
    (F : GrowingFrame W m m') (hW : ∀ b k, W b k → ¬ Stays L p b k) :
    Resume L g .blkhdr1 p x m' := by
  have ds := b.ds
  have keep : ∀ o bs, At m L.db o bs → L.d + 32 ≤ o →
      (o + bs.length ≤ L.d + 60 ∨ L.d + 3188 ≤ o ∧ o + bs.length ≤ L.d + 64144) →
      At m' L.db o bs := fun o bs ha h0 h1 =>
    keep_stays F hW ha fun k k1 k2 => stays_d ds (by omega) (by omega) (by omega)
  exact h.keep_blkhdr1 rfl (fun o bs ha h0 h1 => keep o bs ha h0 (by omega))
    (keep _ _ h.combinedCRC (by omega) (by rw [enc32_length]; omega))
    (ll4Bits_frame b h.ll4Bits F hW)

/-- `Resume` reads nothing of the input or the allocator of the parser's state. -/
theorem Resume.input {pc : Pc} {x : Locals} (h : Resume L g pc p x m) (inp : ByteArray)
    (pos inEnd : Nat) (a : Bzip2.Oracle.Stream.Alloc) :
    Resume L g pc (renewState p inp pos inEnd a) x m :=
  ⟨h.currBlockNo, h.combinedCRC, h.buff, h.live, h.ll4Bits,
    Body.renew h.body L.pb L.ib L.io L.inputStart L.initialNext g.totalIn inp pos inEnd a, h.saved⟩

/-- The parser's fields, at any label, in a memory that keeps the bytes of `Held`. -/
theorem Resume.keep {pc : Pc} {x : Locals} (h : Resume L g pc p x m) (hi : InvCommon pc p)
    (K : Keeps L p m m') (ctx : idx pc ≤ 3 → Usable m' L.context)
    (ll4 : p.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap p) / 2)) :
    Resume L g pc p x m' := by
  have keep : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) → L.d ≤ o → o + 4 ≤ L.d + 64144 →
      At m' L.db o (encode 32 v) := fun o v ha h0 h1 => K.d ha h0 (by rw [enc32_length]; omega)
  refine ⟨keep _ _ h.currBlockNo (by omega) (by omega),
    keep _ _ h.combinedCRC (by omega) (by omega), keep _ _ h.buff (by omega) (by omega),
    keep _ _ h.live (by omega) (by omega), ll4,
    Body.keeps h.body hi K ctx, fun c => ?_⟩
  have s := h.saved c
  exact
    { i := K.d s.i (by omega) (by simp [bytes_length32])
      j := K.d s.j (by omega) (by simp [bytes_length32])
      t := K.d s.t (by omega) (by simp [bytes_length32])
      alphaSize := K.d s.alphaSize (by omega) (by simp [bytes_length32])
      nGroups := K.d s.nGroups (by omega) (by simp [bytes_length32])
      nSelectors := K.d s.nSelectors (by omega) (by simp [bytes_length32])
      EOB := K.d s.EOB (by omega) (by simp [bytes_length32])
      groupNo := K.d s.groupNo (by omega) (by simp [bytes_length32])
      groupPos := K.d s.groupPos (by omega) (by simp [bytes_length32])
      nextSym := K.d s.nextSym (by omega) (by simp [bytes_length32])
      nblockMAX := K.d s.nblockMAX (by omega) (by simp [bytes_length32])
      nblock := K.d s.nblock (by omega) (by simp [bytes_length32])
      es := K.d s.es (by omega) (by simp [bytes_length32])
      N := K.d s.N (by omega) (by simp [bytes_length32])
      curr := K.d s.curr (by omega) (by simp [bytes_length32])
      zt := K.d s.zt (by omega) (by simp [bytes_length32])
      zn := K.d s.zn (by omega) (by simp [bytes_length32])
      zvec := K.d s.zvec (by omega) (by simp [bytes_length32])
      zj := K.d s.zj (by omega) (by simp [bytes_length32])
      gSel := K.d s.gSel (by omega) (by simp [bytes_length32])
      gMinlen := K.d s.gMinlen (by omega) (by simp [bytes_length32])
      gLimit := K.d s.gLimit (by omega) (by simp)
      gBase := K.d s.gBase (by omega) (by simp)
      gPerm := K.d s.gPerm (by omega) (by simp) }

/-- A frame that writes none of `Held` keeps the parser's fields, at any label. -/
theorem Resume.keeps {pc : Pc} {x : Locals} (h : Resume L g pc p x m) (hi : InvCommon pc p)
    (F : GrowingFrame W m m') (hW : ∀ b k, W b k → ¬ Held L p b k)
    (ll4 : p.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap p) / 2)) :
    Resume L g pc p x m' :=
  h.keep hi (Keeps.growing F hW) (fun c => F.usable (h.body.allocator c).usable) ll4

/-- The block's table survives a frame that keeps what stays. -/
theorem Tables.frame {small : Bool} {mo o : Output.State} (h : Tables L small mo o m)
    (b : Base L g p m) (F : GrowingFrame W m m') (hW : ∀ b k, W b k → ¬ Stays L p b k)
    (mode : p.hasTt = !small ∧ p.hasLl16 = small ∧ p.hasLl4 = small) (le : mo.nblock ≤ cap p) :
    Tables L small mo o m' := by
  have ds := b.ds
  unfold Tables at h ⊢
  cases small with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h mode ⊢
    obtain ⟨e, tab, links⟩ := h
    have le' : o.nblock ≤ cap p := e ▸ le
    refine ⟨e, fun j hj => F.at_ (tab j hj) fun k k1 k2 w => ?_, links⟩
    rw [enc32_length] at k2
    exact hW _ _ w ((b.ttArr mode.1).stays (k := k) (by omega) (by omega)
      (held_tt mode.1 (by omega) (by omega)))
  | true =>
    simp only [↓reduceIte] at h mode ⊢
    obtain ⟨blk, q, rel, hq, hL, hnb, tab, cft, orig⟩ := h
    have le' : blk.length ≤ cap p := hnb ▸ le
    have l16 : ∀ k, L.t ≤ k → k < L.t + 2 * blk.length → ¬ W L.tb k := fun k k1 k2 w =>
      hW _ _ w ((b.llArr mode.2.1).stays k1 (by omega) (held_ll16 mode.2.1 k1 (by omega)))
    have l4 : ∀ k, L.l ≤ k → k < L.l + (blk.length + 1) / 2 → ¬ W L.lb k := fun k k1 k2 w =>
      hW _ _ w ((b.ll4Arr mode.2.2).stays k1 (by omega) (held_ll4 mode.2.2 k1 (by omega)))
    refine ⟨blk, q, rel, hq, hL, hnb, ?_, fun j hj => F.at_ (cft j hj) fun k k1 k2 w => ?_,
      F.at_ orig fun k k1 k2 w => ?_⟩
    · refine ⟨fun z hz => F.at_ (tab.lo z hz) fun k k1 k2 => ?_,
        tab.int.frame F l4, fun z hz => ?_, tab.lt⟩
      · simp only [BZ2_decompress.enc16_length] at k2
        exact l16 k (by omega) (by omega)
      · obtain ⟨y, hy, n⟩ := tab.hi z hz
        refine ⟨y, F.at_ hy fun k k1 k2 => ?_, n⟩
        rw [List.length_singleton] at k2
        exact l4 k (by omega) (by omega)
    · rw [enc32_length] at k2
      exact hW _ _ w (stays_d ds (by omega) (by omega) (by omega))
    · rw [enc32_length] at k2
      exact hW _ _ w (stays_d ds (by omega) (by omega) (by omega))

/-- A frame that keeps the `DState` keeps the output state. -/
theorem Walking.keep {n : Nat} {o : Output.State} (h : Walking L n o m)
    (K : ∀ q bs, At m L.db q bs → L.d ≤ q → q + bs.length ≤ L.d + 64144 → At m' L.db q bs) :
    Walking L n o m' := by
  have k4 : ∀ q (v : BitVec 32), At m L.db q (encode 32 v) → L.d ≤ q → q + 4 ≤ L.d + 64144 →
      At m' L.db q (encode 32 v) := fun q v a h0 h1 => K _ _ a h0 (by rw [enc32_length]; omega)
  have k1 : ∀ q (y : Byte), At m L.db q [y] → L.d ≤ q → q + 1 ≤ L.d + 64144 →
      At m' L.db q [y] := fun q y a h0 h1 => K _ _ a h0 (by rw [List.length_singleton]; omega)
  exact
    { le := h.le
      nbv := k4 _ _ h.nbv (by omega) (by omega)
      rnd := k1 _ _ h.rnd (by omega) (by omega)
      ch := k1 _ _ h.ch (by omega) (by omega)
      len := k4 _ _ h.len (by omega) (by omega)
      first :=
        ⟨k4 _ _ h.first.tpos (by omega) (by omega), k4 _ _ h.first.k0 (by omega) (by omega),
          k4 _ _ h.first.used (by omega) (by omega),
          fun r => k4 _ _ (h.first.rn r) (by omega) (by omega),
          fun r => k4 _ _ (h.first.rt r) (by omega) (by omega)⟩
      crc := k4 _ _ h.crc (by omega) (by omega)
      storedCrc := k4 _ _ h.storedCrc (by omega) (by omega)
      walk := h.walk
      usedLe := h.usedLe
      lenLt := h.lenLt }

end frame

/-- The array flags of a parser state past the header (`decompress.c:211-220`). -/
theorem Emitting.mode {L g s m} (h : Emitting L g s m) :
    s.parser.hasTt = !s.parser.small ∧ s.parser.hasLl16 = s.parser.small ∧
      s.parser.hasLl4 = s.parser.small :=
  h.inv.arrays (by decide)

theorem idleParser_ll4 (p : PState) : (idleParser p).hasLl4 = p.hasLl4 := rfl

/-- **A frame that writes none of the decompressor's bytes keeps the relation**: the caller may
set `next_in`, `avail_in`, `next_out` and `avail_out` (`bzlib.h:59-65`, stream bytes 0 to 11 and
24 to 35), write its buffers and anything else, and allocate. -/
theorem Handle.frame {L : Layout} {g : Ghost} {s : OState} {m m' : Mem} {W : Nat → Nat → Prop}
    (h : Handle L g s m) (F : GrowingFrame W m m') (hW : ∀ b k, W b k → ¬ Kept L s.parser b k) :
    Handle L g s m' := by
  have hs : ∀ b k, W b k → ¬ Stays L s.parser b k := fun b k w c => hW b k w c.1
  have hh : ∀ b k, W b k → ¬ Held L s.parser b k := fun b k w c => hW b k w (Or.inl c)
  have out : ∀ (_ : Base L g s.parser m), ∃ lo hi : BitVec 32,
      At m' L.sb (L.s + 36) (encode 32 lo) ∧ At m' L.sb (L.s + 40) (encode 32 hi) := by
    intro b
    obtain ⟨lo, hi, h1, h2⟩ := b.totalOut
    have keep : ∀ o (v : BitVec 32), At m L.sb o (encode 32 v) → o = L.s + 36 ∨ o = L.s + 40 →
        At m' L.sb o (encode 32 v) := fun o v ha ho =>
      F.at_ ha fun k k1 k2 w => by
        rw [enc32_length] at k2
        exact hW _ _ w (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
    exact ⟨lo, hi, keep _ _ h1 (Or.inl rfl), keep _ _ h2 (Or.inr rfl)⟩
  unfold Handle at h ⊢
  cases hst : s.stage with
  | parsing =>
    simp only [hst] at h ⊢
    obtain ⟨x, r⟩ := h.resume
    have b := h.base.frame F hs (out h.base)
    exact
      { base := b
        state := keep_stays F hs h.state fun k k1 k2 => by
          rw [enc32_length] at k2
          exact stays_d h.base.ds (by omega) (by omega) (by omega)
        combined := h.combined
        inv := h.inv
        resume := ⟨x, ((r.input ByteArray.empty 0 0 {}).keeps h.inv.toInvCommon F hh
          (ll4Bits_frame (p := s.parser) h.base r.ll4Bits F hs)).input s.parser.inp s.parser.pos
            s.parser.inEnd
            s.parser.alloc⟩ }
  | output =>
    simp only [hst] at h ⊢
    obtain ⟨x, r⟩ := h.resume
    obtain ⟨mo, tab, walk⟩ := h.block
    exact
      { base := h.base.frame F hs (out h.base)
        state := keep_stays F hs h.state fun k k1 k2 => by
          rw [enc32_length] at k2
          exact stays_d h.base.ds (by omega) (by omega) (by omega)
        combined := h.combined
        inv := h.inv
        resume := ⟨x, r.frame_blkhdr1 (p := { s.parser with pc := .blkhdr1 })
          (show Base L g { s.parser with pc := .blkhdr1 } m from { h.base with
            blocks := h.base.blocks.like rfl }) F hs⟩
        block := ⟨mo, tab.frame h.base F hs h.mode walk.le,
          walk.keep fun q bs ha h0 h1 =>
            F.at_ ha fun k k1 k2 w => hh _ _ w (held_d (by omega) (by omega))⟩ }
  | idle =>
    simp only [hst] at h ⊢
    exact
      { base := h.base.frame F hs (out h.base)
        state := keep_stays F hs h.state fun k k1 k2 => by
          rw [enc32_length] at k2
          exact stays_d h.base.ds (by omega) (by omega) (by omega) }
  | halted status =>
    simp only [hst] at h ⊢
    exact h.frame F hs

end Bzip2.Bridge.Fn.BZ2_bzDecompress

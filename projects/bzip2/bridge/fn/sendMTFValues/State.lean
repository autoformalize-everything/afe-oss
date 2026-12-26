import fn.sendMTFValues.StateMem
import Bzip2.Proofs.Compress.Selectors
import Bzip2.Proofs.Huffman.Tables
import Bzip2.Proofs.Huffman.Choose

/-!
# `sendMTFValues`: its sections and the memory between them

`sendMTFValues` (`compress.c:239-598`) is cut at four points; this file says what memory holds at
each, so that the three sections between them can be proved on their own and joined.

## The cuts

| cut | C | label | live values |
|---|---|---|---|
| entry | `compress.c:239` | `bb` | `s` (`entryCut`) |
| chosen | `compress.c:455` | `bb2110` | `s`, `pos`, `inUse16`, `mtfv`, `alphaSize`, `nGroups`, `nSelectors` (`chosenCut`) |
| coded | `compress.c:494` | `bb2218`, `i = 0` | `s`, `inUse16`, `mtfv`, `alphaSize`, `nGroups`, `nSelectors` (`codedCut`) |
| return | `compress.c:598` | `bb3027` | none (`returnCut`) |

The stack objects are `cost` (12 bytes, `compress.c:256`), `fave` (24, `compress.c:257`), `pos`
(6, `compress.c:463`) and `inUse16` (16, `compress.c:496`): objects `st` to `st + 3`, where `st`
is the size of the memory at the entry.

## Source lines and blocks

A block is named by its number in the IR; a range lists the blocks of `Lifted.lean` in that
range of numbers.

| C (`compress.c`) | what | blocks |
|---|---|---|
| 241-266 | the frame, `mtfv`, the first message, `alphaSize` | `bb`, `bb59`, `bb68` |
| 267-269 | the initial fill of `len` | `bb72`-`bb86` |
| 272-277 | `AssertH` 3001, `nGroups` | `bb88`-`bb108` |
| 283-316 | the initial tables | `bb117`-`bb195` |
| 322 | the test of the four iterations | `bb200`; the next one, `bb2108` |
| 324 | `fave` cleared | `bb203`, `bb205` |
| 326-328 | `rfreq` cleared | `bb211`-`bb225` |
| 334-340 | `len_pack` | `bb227`-`bb232` |
| 342-350 | the loop over the groups of 50 | `bb290`-`bb302` |
| 356 | `cost` cleared | `bb306`-`bb309` |
| 358-385 | the fast cost path | `bb314`-`bb320` |
| 388-393 | the slow cost loop | `bb1439`-`bb1465` |
| 399-401 | the best table | `bb1468`-`bb1483` |
| 402-410 | `fave`, `selector`, the test of the fast count path | `bb1485` |
| 410-427 | the fast count path | `bb1497`, `bb1501` |
| 429-434 | the slow count loop, the group's end | `bb2052`-`bb2069` |
| 436-442 | the iteration's message | `bb2071`-`bb2090` |
| 447-451 | the new code lengths | `bb2093`-`bb2096` |
| 455-458 | `AssertH` 3002, 3003 | `bb2110`-`bb2117` |
| 461-464 | `pos` | `bb2118`-`bb2121` |
| 465-477 | `selectorMtf` | `bb2128`-`bb2149` |
| 481-492 | the codes, `AssertH` 3004, 3005 | `bb2158`-`bb2206` |
| 497-501 | `inUse16` | `bb2218`-`bb2240` |
| 503-505 | the map's first 16 bits | `bb2242`-`bb2255` |
| 507-511 | the map's other bits | `bb2258`-`bb2283` |
| 513-514 | the map's message | `bb2285`, `bb2289` |
| 518-524 | the selectors | `bb2295`-`bb2311` |
| 525-526 | the selectors' message | `bb2314`, `bb2318` |
| 529-539 | the tables | `bb2324`-`bb2366` |
| 541-542 | the tables' message | `bb2368`, `bb2372` |
| 545-552 | the loop over the data's groups, `AssertH` 3006 | `bb2378`-`bb2403` |
| 554-579 | the fast data path | `bb2404`-`bb2977` |
| 583-592 | the slow data loop, the group's end | `bb2978`-`bb3011` |
| 594 | `AssertH` 3007 | `bb3014`, `bb3016` |
| 596-598 | the last message and the return | `bb3017`-`bb3027` |

## What a section's theorem is

`Sect E P src dst W Q`: from the cut `src`, with memory that meets `P`, the run reaches the cut
`dst` within a number of blocks that does not depend on the call, leaves every byte outside `W`
as it was, and `Q` holds. The sections' sets of written bytes are `chooseWrites`, `codeWrites`
and `writeWrites`; their preconditions at the cuts are `AtCut`, `AtChosen` and `AtCoded`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (Tables choose numTables)
open Bzip2.Proofs.Huffman.Choose (symbolFreq)

/-! ## A call -/

/-- What a call is about: where its arguments are and what they hold. -/
structure Call where
  /-- `s` points at byte `so` of object `sb`. -/
  sb : Nat
  so : Nat
  /-- `s->mtfv` points at byte `vo` of object `vb`. -/
  vb : Nat
  vo : Nat
  /-- `s->zbits` points at byte `zo` of object `zb`. -/
  zb : Nat
  zo : Nat
  /-- The `nMTF` symbols of `mtfv`. -/
  mtfv : Array UInt16
  /-- `s->nInUse`. -/
  nInUse : Nat
  /-- `s->inUse`. -/
  inUse : Nat → Bool
  /-- `s->verbosity`. -/
  verbosity : BitVec 32
  /-- The bit writer: `zbits[0..numZ)`, `bsBuff` and `bsLive`. -/
  Z : List UInt8
  buff : BitVec 32
  live : Nat

namespace Call

variable (c : Call)

/-- `nMTF`. -/
def nMTF : Nat := c.mtfv.size
/-- `alphaSize` (`compress.c:266`). -/
def alpha : Nat := c.nInUse + 2
/-- The Oracle's tables and selectors for the block. -/
def tables : Tables := choose c.mtfv c.alpha
/-- `nGroups` (`compress.c:273-277`). -/
def nGroups : Nat := numTables c.nMTF
/-- `nSelectors`: one per group of 50 symbols (`compress.c:342-405`). -/
def nSelectors : Nat := (c.nMTF + 49) / 50

end Call

/-! ## `Hyps`: what a call needs

The offsets are those of `EState`'s fields (`bzlib_private.h`): `mtfv` 72, `zbits` 80, `numZ` 116,
`nInUse` 124, `inUse` 128, `bsBuff` 640, `bsLive` 644, `verbosity` 656, `nMTF` 668, `mtfFreq` 672,
`selector` 1704, `selectorMtf` 19706, `len` 37708, `code` 39256, `rfreq` 45448, `len_pack` 51640,
and the struct ends at 55768. -/

/-- What a call reads and never writes, and the facts about it. `generateMTFValues`
(`compress.c:120-231`), called just before `sendMTFValues`, sets `nMTF` and `mtfFreq`, calls
`makeMaps_e` for `nInUse`, and writes the symbols where `mtfv` points; `inUse` is set as the
input is copied. The arrays the call writes (`selector`, `selectorMtf`, `len`, `code`, `rfreq`,
`len_pack`) are in the struct's object, which `s_obj` says is writable; their contents at the
entry do not matter. -/
structure Inputs (m : Mem) (c : Call) : Prop where
  /-- `s` points into a live, writable object that holds the whole struct, ... -/
  s_obj : Obj8 m c.sb (c.so + 55768)
  s_align : c.so % 8 = 0
  /-- `s->mtfv` points at `nMTF` 16-bit symbols, ... -/
  mtfv_ptr : readBytes (bytesOf m c.sb) (c.so + 72) 8 = encodePtr (.mem c.vb c.vo)
  v_obj : Obj8 m c.vb (c.vo + 2 * c.nMTF)
  v_align : c.vo % 2 = 0
  mtfv_bytes : ∀ i < c.nMTF,
    readBytes (bytesOf m c.vb) (c.vo + 2 * i) 2 = encode 16 (c.mtfv[i]!).toBitVec
  /-- ... `s->zbits` into a live, writable object, ... -/
  zbits_ptr : readBytes (bytesOf m c.sb) (c.so + 80) 8 = encodePtr (.mem c.zb c.zo)
  z_obj : Obj8 m c.zb c.zo
  /-- ... and the three objects are different ones. -/
  v_ne : c.vb ≠ c.sb
  z_ne : c.zb ≠ c.sb
  vz_ne : c.vb ≠ c.zb
  /-- `nMTF` is from 1 to 900001 (`compress.c:272`; EOB is always there). -/
  nMTF_pos : 1 ≤ c.nMTF
  nMTF_le : c.nMTF ≤ 900001
  nMTF_word : readBytes (bytesOf m c.sb) (c.so + 668) 4 = encode 32 (BitVec.ofNat 32 c.nMTF)
  /-- `nInUse` counts the bytes in use. -/
  nInUse_le : c.nInUse ≤ 256
  nInUse_count : c.nInUse = ((List.range 256).filter c.inUse).length
  nInUse_word : readBytes (bytesOf m c.sb) (c.so + 124) 4 = encode 32 (BitVec.ofNat 32 c.nInUse)
  inUse_bytes : ∀ i < 256,
    (bytesOf m c.sb)[c.so + 128 + i]! = .val (if c.inUse i then 1 else 0)
  /-- Every symbol is below `nInUse + 2`, ... -/
  sym_lt : ∀ i < c.nMTF, (c.mtfv[i]!).toNat < c.alpha
  /-- ... and `mtfFreq` holds their counts. -/
  mtfFreq_words : ∀ v < c.alpha,
    readBytes (bytesOf m c.sb) (c.so + 672 + 4 * v) 4 =
      encode 32 (BitVec.ofNat 32 (symbolFreq c.mtfv c.alpha)[v]!)
  /-- `verbosity < 2`: no message is printed. -/
  verbosity_lt : c.verbosity.toInt < 2
  verbosity_word : readBytes (bytesOf m c.sb) (c.so + 656) 4 = encode 32 c.verbosity
  /-- The bit writer's invariant, as `BZ2_bsInitWrite` and every `bsW` leave it. -/
  live_le : c.live ≤ 32
  buff_low : c.buff.toNat % 2 ^ (32 - c.live) = 0

/-- **`Hyps`**, what a call needs: `Inputs`, and the bit writer's fields and bytes (`bsW.Holds`:
`numZ`, `zbits[0..numZ)`, `bsBuff`, `bsLive`). The third section moves the writer, so what stays
true through it is `Inputs`. -/
structure Hyps (m : Mem) (c : Call) : Prop extends Inputs m c where
  writer : bsW.Holds m c.sb c.so c.zb c.zo c.Z c.buff c.live

/-! ## Room for what is written -/

/-- No more bits than `sendMTFValues` writes: the map is at most 16 + 256 bits
(`compress.c:503-511`), the two counts 3 + 15 (`compress.c:519-520`), a selector at most 6
(`compress.c:521-524`), a table 5 bits and, per symbol, at most 16 steps of 2 bits and 1 bit
(`compress.c:531-539`), a symbol of the data at most 17 (`compress.c:545-593`). -/
def writeBound (c : Call) : Nat :=
  290 + 6 * c.nSelectors + c.nGroups * (5 + c.alpha * 33) + 17 * c.nMTF

/-- **Room**: everything written fits in `zbits`, and `numZ` stays an `Int32`. -/
structure Room (m : Mem) (c : Call) : Prop where
  fits : c.zo + c.Z.length + (c.live + writeBound c) / 8 ≤ (bytesOf m c.zb).size
  lt : c.Z.length + (c.live + writeBound c) / 8 < 2 ^ 31

/-- `Room` in the form `bsW.Hyps` needs (`z_room`, `numZ_lt`): for the writer `(Z', live')` at
any call, when the bits it holds are those of the start and at most `writeBound` more. -/
theorem Room.at_call {m : Mem} {c : Call} (h : Room m c) {Z' : List UInt8} {live' : Nat}
    (hw : 8 * Z'.length + live' ≤ 8 * c.Z.length + c.live + writeBound c) :
    c.zo + Z'.length + live' / 8 ≤ (bytesOf m c.zb).size ∧ Z'.length + live' / 8 < 2 ^ 31 := by
  have h1 := h.fits
  have h2 := h.lt
  omega

/-! ## `Chosen` and `Coded` -/

/-- At the cut `compress.c:455`: `len` and `selector` are those of
`choose mtfv (nInUse + 2)`, and `nGroups` and `nSelectors` its sizes. -/
structure Chosen (m : Mem) (c : Call) : Prop where
  nGroups_eq : c.tables.nGroups = c.nGroups
  nSelectors_eq : c.tables.selector.size = c.nSelectors
  len_bytes : ∀ t < c.nGroups, ∀ v < c.alpha,
    (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! =
      .val (BitVec.ofNat 8 ((c.tables.len[t]!)[v]!))
  selector_bytes : ∀ i < c.nSelectors,
    (bytesOf m c.sb)[c.so + 1704 + i]! = .val (BitVec.ofNat 8 (c.tables.selector[i]!))

/-- The position of each selector in the move-to-front list of the tables
(`compress.c:463-477`). -/
def selectorPositions (c : Call) : List Nat :=
  Bzip2.Proofs.Compress.Selectors.positions (List.range c.nGroups) c.tables.selector.toList

/-- At the cut `compress.c:494`: also `code` and `selectorMtf`. -/
structure Coded (m : Mem) (c : Call) : Prop extends Chosen m c where
  code_words : ∀ t < c.nGroups, ∀ v < c.alpha,
    readBytes (bytesOf m c.sb) (c.so + 39256 + 1032 * t + 4 * v) 4 =
      encode 32 (BitVec.ofNat 32 ((c.tables.code[t]!)[v]!))
  selectorMtf_bytes : ∀ i < c.nSelectors,
    (bytesOf m c.sb)[c.so + 19706 + i]! = .val (BitVec.ofNat 8 ((selectorPositions c)[i]!))

/-- The two sizes `Chosen` speaks of are those of the Oracle's tables, for every call that meets
`Hyps`. -/
theorem sizes_of_hyps {m : Mem} {c : Call} (h : Hyps m c) :
    c.tables.nGroups = c.nGroups ∧ c.tables.selector.size = c.nSelectors :=
  ⟨Bzip2.Proofs.Compress.Selectors.choose_nGroups_eq _ _,
    (Bzip2.Proofs.Compress.Selectors.choose_selector _ _ h.nMTF_pos).1⟩

theorem nGroups_bounds (c : Call) : 2 ≤ c.nGroups ∧ c.nGroups ≤ 6 :=
  Bzip2.Proofs.Compress.Selectors.numTables_bounds _

/-- The bounds of the seven `AssertH` checks of the function (3001 to 3007), for every call that
meets `Inputs`, hence `Hyps`. -/
theorem assert_bounds {m : Mem} {c : Call} (h : Inputs m c) :
    -- 3001, `compress.c:272`
    0 < c.nMTF ∧
    -- 3002, `compress.c:455`
    c.nGroups < 8 ∧
    -- 3003, `compress.c:456-458`
    (c.nSelectors < 32768 ∧ c.nSelectors ≤ 18002) ∧
    -- 3004 and 3005, `compress.c:488-489`
    (∀ t < c.nGroups, ∀ v < c.alpha,
      1 ≤ (c.tables.len[t]!)[v]! ∧ (c.tables.len[t]!)[v]! ≤ 17) ∧
    -- 3006, `compress.c:552`
    (∀ i < c.nSelectors, c.tables.selector[i]! < c.nGroups) ∧
    -- 3007, `compress.c:594`: one selector per group of the data
    c.tables.selector.size = c.nSelectors := by
  have hpos := h.nMTF_pos
  have hle := h.nMTF_le
  have hin := h.nInUse_le
  have h2 : 2 ≤ c.alpha := by unfold Call.alpha; omega
  have h258 : c.alpha ≤ 258 := by unfold Call.alpha; omega
  have hg : c.tables.nGroups = c.nGroups :=
    Bzip2.Proofs.Compress.Selectors.choose_nGroups_eq _ _
  have hsel := Bzip2.Proofs.Compress.Selectors.choose_selector c.mtfv c.alpha hpos
  have hsize : c.tables.selector.size = c.nSelectors := hsel.1
  have hlen := (Bzip2.Proofs.Huffman.Tables.choose_lengths c.mtfv c.alpha h2 h258).2
  have h18002 : c.nSelectors ≤ 18002 := by unfold Call.nSelectors; omega
  refine ⟨hpos, by have := nGroups_bounds c; omega, ⟨by omega, h18002⟩, ?_, ?_, hsize⟩
  · intro t ht v hv
    obtain ⟨hs, hr, -⟩ := hlen t (by change t < c.tables.nGroups; omega)
    have hv' : v < (c.tables.len[t]!).size := by
      change v < ((choose c.mtfv c.alpha).len[t]!).size
      omega
    rw [getElem!_pos (c.tables.len[t]!) v hv']
    exact hr _ (Array.getElem_mem hv')
  · intro i hi
    have hi' : i < c.tables.selector.size := by omega
    rw [getElem!_pos c.tables.selector i hi', ← hg]
    exact hsel.2 _ (Array.getElem_mem_toList hi')

/-! ## The stack and the cuts -/

/-- A live, writable stack object of `n` bytes. -/
def Local (m : Mem) (b n : Nat) : Prop :=
  ∃ o : Obj, m[b]? = some o ∧ o.live = true ∧ o.writable = true ∧ o.kind = .stack ∧
    o.bytes.size = n

/-- The four stack objects, allocated after the caller's objects. -/
structure Locals (m : Mem) (c : Call) (st : Nat) : Prop where
  cost : Local m st 12
  fave : Local m (st + 1) 24
  pos : Local m (st + 2) 6
  inUse16 : Local m (st + 3) 16
  s_lt : c.sb < st
  v_lt : c.vb < st
  z_lt : c.zb < st

/-- The entry: `s` only. -/
def entryCut (c : Call) : Label := .bb (.mem c.sb c.so)

/-- The first block of the fill of `len` (`compress.c:267`), where the entry block leads. -/
def fillCut (c : Call) (st : Nat) : Label :=
  .bb72 (BitVec.ofNat 32 0) (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)

/-- The cut at `compress.c:455`, after the four iterations. -/
def chosenCut (c : Call) (st : Nat) : Label :=
  .bb2110 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
    (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)

/-- The cut at `compress.c:494`, after the codes are assigned: the loop over `inUse16` starts. -/
def codedCut (c : Call) (st : Nat) : Label :=
  .bb2218 (BitVec.ofNat 32 0) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
    (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)

/-- The return (`compress.c:598`). -/
def returnCut : Label := .bb3027

/-- What holds at the entry. The stack has room for the four objects (16, 32, 16 and 32 bytes as
reserved) and for the deepest callee, `BZ2_hbMakeCodeLengths` (5216 bytes). -/
structure AtEntry (E : Env) (c : Call) (m : Mem) : Prop where
  hyps : Hyps m c
  room : Room m c
  stack : StackRoom E m 5312

/-- What holds at every cut between the entry and the return: the objects of the call with the
writer as at the entry, the stack objects, and room for the callees. -/
structure AtCut (E : Env) (c : Call) (st : Nat) (m : Mem) : Prop where
  hyps : Hyps m c
  room : Room m c
  locals : Locals m c st
  stack : StackRoom E m 5216

/-- What holds at `compress.c:455`. -/
def AtChosen (E : Env) (c : Call) (st : Nat) (m : Mem) : Prop := AtCut E c st m ∧ Chosen m c

/-- What holds at `compress.c:494`. -/
def AtCoded (E : Env) (c : Call) (st : Nat) (m : Mem) : Prop := AtCut E c st m ∧ Coded m c

/-! ## What each section writes -/

/-- Byte `i` of object `b` is in the `n` bytes at offset `off` of the struct. -/
def InField (c : Call) (off n b i : Nat) : Prop := b = c.sb ∧ c.so + off ≤ i ∧ i < c.so + off + n

/-- `compress.c:267-452`: `selector`, `len`, `rfreq`, `len_pack`, `cost` and `fave`. -/
def chooseWrites (c : Call) (st b i : Nat) : Prop :=
  InField c 1704 18002 b i ∨ InField c 37708 1548 b i ∨ InField c 45448 6192 b i ∨
    InField c 51640 4128 b i ∨ b = st ∨ b = st + 1

/-- `compress.c:455-492`: `selectorMtf`, `code` and `pos`. -/
def codeWrites (c : Call) (st b i : Nat) : Prop :=
  InField c 19706 18002 b i ∨ InField c 39256 6192 b i ∨ b = st + 2

/-- `compress.c:494-598`: `numZ`, `bsBuff`, `bsLive`, `zbits` from `numZ` on, and `inUse16`. -/
def writeWrites (c : Call) (st b i : Nat) : Prop :=
  InField c 116 4 b i ∨ InField c 640 8 b i ∨ (b = c.zb ∧ c.zo + c.Z.length ≤ i) ∨ b = st + 3

/-! ## `Sect`: the shape of a section's theorem -/

/-- From the cut `src`, in a memory that meets `P`, the run reaches the cut `dst` within `K`
blocks, `K` the same for every call, changes only bytes in `W` (and adds only dead objects,
`Unchanged`), and leaves `Q`. `c` is the call and `st` the first stack object. -/
def Sect (E : Env) (P : Call → Nat → Mem → Prop) (src dst : Call → Nat → Label)
    (W : Call → Nat → Nat → Nat → Prop) (Q : Call → Nat → Mem → Prop) : Prop :=
  ∃ K : Nat, ∀ (c : Call) (st : Nat) (m : Mem), P c st m →
    ∃ k ≤ K, ∃ m', Reach E k (src c st) m (dst c st) m' ∧ Unchanged (W c st) m m' ∧ Q c st m'

/-- `Sect` with its bound `K` named, so that the whole call has a fuel bound that is a number. -/
def SectK (E : Env) (K : Nat) (P : Call → Nat → Mem → Prop) (src dst : Call → Nat → Label)
    (W : Call → Nat → Nat → Nat → Prop) (Q : Call → Nat → Mem → Prop) : Prop :=
  ∀ (c : Call) (st : Nat) (m : Mem), P c st m →
    ∃ k ≤ K, ∃ m', Reach E k (src c st) m (dst c st) m' ∧ Unchanged (W c st) m m' ∧ Q c st m'

theorem SectK.sect {E : Env} {K : Nat} {P Q : Call → Nat → Mem → Prop} {a b : Call → Nat → Label}
    {W : Call → Nat → Nat → Nat → Prop} (h : SectK E K P a b W Q) : Sect E P a b W Q :=
  ⟨K, h⟩

/-- Two sections in a row are one, which writes what either does. -/
theorem Sect.trans {E : Env} {P P' Q : Call → Nat → Mem → Prop} {a b d : Call → Nat → Label}
    {W1 W2 : Call → Nat → Nat → Nat → Prop} (h1 : Sect E P a b W1 P') (h2 : Sect E P' b d W2 Q) :
    Sect E P a d (fun c st x i => W1 c st x i ∨ W2 c st x i) Q := by
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K2, h2⟩ := h2
  refine ⟨K1 + K2, fun c st m hm => ?_⟩
  obtain ⟨k1, hk1, m1, r1, u1, q1⟩ := h1 c st m hm
  obtain ⟨k2, hk2, m2, r2, u2, q2⟩ := h2 c st m1 q1
  exact ⟨k1 + k2, by omega, m2, r1.trans r2,
    (u1.mono fun _ _ h => Or.inl h).trans (u2.mono fun _ _ h => Or.inr h), q2⟩

/-- The statement of the first section (`compress.c:267-452`), for `send-choose`: from `fillCut`,
where the entry block leads (`entry_reaches`), to `compress.c:455`. -/
def ChooseSect (E : Env) : Prop := Sect E (AtCut E) fillCut chosenCut chooseWrites (AtChosen E)

/-- The statement of the second section (`compress.c:455-492`), for `send-codes`. -/
def CodeSect (E : Env) : Prop := Sect E (AtChosen E) chosenCut codedCut codeWrites (AtCoded E)

/-- The shape of the third section (`compress.c:494-598`), for `send-write`, which says in `Q`
what is written. -/
def WriteSect (E : Env) (Q : Call → Nat → Mem → Prop) : Prop :=
  Sect E (AtCoded E) codedCut (fun _ _ => returnCut) writeWrites Q

/-- The last block returns and leaves memory as it was. -/
theorem return_block (E : Env) (m : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) returnCut).run m = .ok ((), m) := by
  rfl

end Bzip2.Bridge.Fn.sendMTFValues

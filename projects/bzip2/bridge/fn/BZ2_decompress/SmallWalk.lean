import fn.BZ2_decompress.SmallWalkLinks
import fn.BZ2_decompress.SmallWalkSim
import fn.unRLE_obuf_to_output_SMALL.Layout
import Bzip2.Oracle.Stream.Decompress.Parser
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Proofs.StreamInvariance.Symbols.Run

/-!
# `BZ2_decompress`, small mode: its links decode to the same bytes

In fast mode `BZ2_decompress` puts the links of the inverse transform in `tt`
(`decompress.c:565-572`), and so does the Oracle (`Parser.finishBlock`). In small mode it builds
`T`, reverses in place the cycle of `origPtr` (`decompress.c:532-551`), starts at `origPtr`
itself (`decompress.c:553-561`) and takes each byte from `cftab` with `BZ2_indexIntoF`
(`BZ_GET_SMALL`, `bzlib_private.h:475-479`). This module shows that the two give the same output.
It is about the Oracle's definitions and the C's algorithm only: no lifted code, no memory.

A block is its bytes `L` (the last column: `ll16[i]`, or `tt[i] & 0xff`, before the links are
built) and `p`, its `origPtr`. The hypotheses are `p < L.length` (`decompress.c:497-498`) and
`L.length < 2 ^ 24` (the decoder stops a block at `100000 * blockSize100k <= 900000` bytes).
The counts are those of `L` (`Rle.Symbols.unzOf L`), as the decoder keeps them in `unzftab`;
`cftab` accepts them and gives `cumArr L` (`Bwt.Links.cftab_blockOf`). Nothing assumes that the
links form one cycle, or that the block's CRC is right.

## How a caller uses it

The proof of `BZ2_decompress` starts from a parser state `m` at the end-of-block symbol, with
`m.tt = (blockOf L).tt` and `m.unzftab = unzOf L` (`sim_symbols`,
`Proofs/Decompress/Symbols.lean`: the block the symbol decoder returns is a `blockOf`).

1. The Oracle: `finishBlock_run` says that `Parser.finishBlock` returns
   `fastState L m.origPtr m.blockRandomised m.storedBlockCRC`.
2. The C, small mode: its loops compute, on numbers, `tPasses` (`decompress.c:536-540`, pass by
   pass), `revStart` and `revPasses` (`decompress.c:543-551`); `reversal_ends` gives the pass
   at which the `do ... while` stops, at most the `nblock`-th, and `smallLinks` is what it
   leaves in `ll16` and `ll4`. The state after `decompress.c:553-561` is
   `smallState L p randomised storedCrc`.
3. `smallState_LL` gives `unRLE_obuf_to_output_SMALL.LL` for that state from what `ll16`,
   `ll4` and `cftab` hold in memory. `tt` is not changed by output calls (`Related.run`), so the
   fact stays for the later calls.
4. `related_start` relates the two states; `Related.run` keeps the relation over one output call,
   with equal bytes, room and verdict; `Related.fields` gives the equal fields that
   `BZ2_bzDecompress` reads after it (`finished`, the CRCs; `bzlib.c:824-831`).
   `runCalls_small_eq_fast` is the same over any number of calls.

So a small-mode proof keeps `Related L p s f` between the state `s` that the C's memory holds
and the state `f` of the Oracle: `unRLE_obuf_to_output_SMALL`'s result speaks of `run true s`,
the Oracle of `run true f`, and `Related.run` equates them.

## Why it holds

`T[i] = slot L i`, the row byte `i` fills, so fast mode's links are `T`'s inverse, `next L`, on
every row. Small mode reverses only the cycle of `origPtr` (`smallLinks_get`). Its walk stays on
that cycle, one link behind fast mode's: at `tPos = t` it yields the bucket of `t`, which is the
byte at `next L t` (`indexIntoF_cumArr`), and moves to `next L t`; fast mode is at `next L t`,
yields the byte there and moves to `next L (next L t)`. The entries on other cycles keep their
`T` links and are never read.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.Bwt.Links Bzip2.Proofs.Bwt.Slots
open Bzip2.Proofs.Rle.Symbols (blockOf unzOf)

/-! ### The links are a permutation, and the walk from `origPtr` returns -/

/-- Small mode's links are a permutation of the entries: injective on them, and below
`nblock` (`smallLinks_lt`). -/
theorem smallLinks_injective (L : List UInt8) (p : Nat) (hp : p < L.length) (i j : Nat)
    (hi : i < L.length) (hj : j < L.length)
    (h : (smallLinks L p (cumArr L))[i]! = (smallLinks L p (cumArr L))[j]!) : i = j := by
  -- an entry off the cycle cannot link to the same place as one on it
  have mixed : ∀ a b, a < L.length → b < L.length → OnCycle L p a → ¬ OnCycle L p b →
      Spec.Bwt.next L a ≠ Spec.Bwt.slot L b := by
    intro a b _ hb ha hnb e
    refine hnb ?_
    have := onCycle_next hp (onCycle_next hp ha)
    rwa [e, next_slot L b hb] at this
  have hi' := smallLinks_get L p hp i hi
  have hj' := smallLinks_get L p hp j hj
  by_cases ci : OnCycle L p i <;> by_cases cj : OnCycle L p j
  · rw [hi'.1 ci, hj'.1 cj] at h
    exact next_injective L i j hi hj h
  · rw [hi'.1 ci, hj'.2 cj] at h
    exact absurd h (mixed i j hi hj ci cj)
  · rw [hi'.2 ci, hj'.1 cj] at h
    exact absurd h.symm (mixed j i hj hi cj ci)
  · rw [hi'.2 ci, hj'.2 cj] at h
    exact slot_injective L i j hi hj h

/-- The walk along small mode's links from `origPtr` returns to it, after at most `nblock`
steps. -/
theorem walk_returns (L : List UInt8) (p : Nat) (hp : p < L.length) :
    ∃ k, 0 < k ∧ k ≤ L.length ∧ (fun t => (smallLinks L p (cumArr L))[t]!)^[k] p = p := by
  obtain ⟨k, hk0, hkn, hk, -⟩ := cycle_exists L p hp
  have hback : ∀ j ≤ k, (fun t => (smallLinks L p (cumArr L))[t]!)^[j] p =
      (Spec.Bwt.slot L)^[k - j] p := by
    intro j
    induction j with
    | zero => intro _; exact hk.symm
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hlt := iterate_slot_lt L p hp (k - j)
      rw [(smallLinks_get L p hp _ hlt).1 ⟨k - j, rfl⟩,
        show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply',
        next_slot L _ (iterate_slot_lt L p hp _)]
  refine ⟨k, hk0, hkn, ?_⟩
  rw [hback k (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ### The two tables and the two states -/

/-- Small mode's block as the Oracle's `tt`: entry `i`'s byte is the bucket of `cftab` that holds
`i` (`BZ2_indexIntoF`, `BZ_GET_SMALL`), its link what `ll16` and `ll4` hold after
`decompress.c:532-551`. -/
def smallTT (L : List UInt8) (p : Nat) : Array UInt32 :=
  Array.ofFn (n := L.length) fun i =>
    (indexIntoF (cumArr L) i).toUInt32 ||| ((smallLinks L p (cumArr L))[i.val]!.toUInt32 <<< 8)

/-- Fast mode's `tt` (`decompress.c:565-570`), as `Parser.finishBlock` builds it. -/
def fastTT (L : List UInt8) : Array UInt32 := links (blockOf L).tt (cumArr L)

/-- The state small mode leaves for the output loop (`decompress.c:524-530`, `553-561`):
`tPos = origPtr`, `nblock_used = 0`, then one `BZ_GET_SMALL` into `k0`, with the mask applied in
a randomised block. -/
def smallState (L : List UInt8) (p : Nat) (randomised : Bool) (storedCrc : UInt32) :
    Output.State :=
  let w : Walk := { tPos := p, used := 0, rand := Rand.init }
  Bzip2.Proofs.StreamInvariance.Output.start (smallTT L p) randomised L.length
    (w.next (smallTT L p) randomised).2 (w.next (smallTT L p) randomised).1 storedCrc

/-- The state fast mode leaves (`decompress.c:524-530`, `563-580`): `tPos = tt[origPtr] >> 8`,
then one `BZ_GET_FAST`. -/
def fastState (L : List UInt8) (p : Nat) (randomised : Bool) (storedCrc : UInt32) :
    Output.State :=
  let w : Walk := { tPos := ((fastTT L)[p]! >>> 8).toNat, used := 0, rand := Rand.init }
  Bzip2.Proofs.StreamInvariance.Output.start (fastTT L) randomised L.length
    (w.next (fastTT L) randomised).2 (w.next (fastTT L) randomised).1 storedCrc

/-- **The Oracle's parser hands over `fastState`** (`decompress.c:497-584`), in either mode: at
the end-of-block symbol, on the bytes `L` and their counts, with `origPtr` inside the block. -/
theorem finishBlock_run (m : State) (L : List UInt8) (htt : m.tt = (blockOf L).tt)
    (hunz : m.unzftab = unzOf L) (hL : L.length < 2 ^ 24) (hp : m.origPtr < L.length) :
    Parser.finishBlock.run.run m =
      (.error (.block (fastState L m.origPtr m.blockRandomised m.storedBlockCRC)),
        { m with tt := #[] }) := by
  have hsize : m.tt.size = L.length := by simp [htt, blockOf]
  have hc : cftab m.unzftab L.length = .ok (cumArr L) := by
    rw [hunz]
    exact cftab_blockOf L (by omega)
  have hp' : ¬ m.origPtr ≥ L.length := by omega
  unfold Parser.finishBlock
  rw [Bzip2.Proofs.StreamInvariance.Symbols.Run.gets_bind_run]
  simp only [hsize, hp', ↓reduceIte, Bzip2.Proofs.StreamInvariance.Symbols.Run.gets_bind_run, hc,
    Bzip2.Proofs.StreamInvariance.Symbols.Run.modifyGet_bind_run,
    Bzip2.Proofs.StreamInvariance.Symbols.Run.stop_run]
  simp only [htt, fastState, fastTT, Bzip2.Proofs.StreamInvariance.Output.start]

/-! ### The entries of the two tables -/

/-- An entry made of a byte and a link below `2 ^ 24` gives both back. -/
theorem entry_parts (b l : Nat) (hb : b < 256) (hl : l < 2 ^ 24) :
    ((b.toUInt32 ||| (l.toUInt32 <<< 8)) &&& 0xff).toNat = b ∧
      ((b.toUInt32 ||| (l.toUInt32 <<< 8)) >>> 8).toNat = l := by
  have e : (b.toUInt32 ||| (l.toUInt32 <<< 8)).toNat = l <<< 8 ||| b := by
    have h1 : b.toUInt32.toNat = b := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat']
      omega
    have h2 : l.toUInt32.toNat = l := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat']
      omega
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    have h3 : l <<< 8 < 2 ^ 32 := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, h1, h2, h8, Nat.mod_eq_of_lt h3, Nat.or_comm]
  have e' : l <<< 8 ||| b = l * 256 + b := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show b < 2 ^ 8 by omega), Nat.shiftLeft_eq]
  constructor
  · have h255 : (0xff : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [UInt32.toNat_and, e, e', h255, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [UInt32.toNat_shiftRight, e, e', h8, Nat.shiftRight_eq_div_pow]
    omega

theorem smallTT_size (L : List UInt8) (p : Nat) : (smallTT L p).size = L.length := by
  simp [smallTT]

theorem smallTT_get (L : List UInt8) (p i : Nat) (hi : i < L.length) :
    (smallTT L p)[i]! = (indexIntoF (cumArr L) i).toUInt32 |||
      ((smallLinks L p (cumArr L))[i]!.toUInt32 <<< 8) := by
  rw [getElem!_pos _ i (by rwa [smallTT_size])]
  simp [smallTT]

/-- Entry `i` of small mode's table: its byte is the bucket of `cftab` that `BZ2_indexIntoF`
finds, which is the byte at `next L i`; its link is `smallLinks`'. -/
theorem smallTT_parts (L : List UInt8) (p : Nat) (hp : p < L.length) (hL : L.length < 2 ^ 24)
    (i : Nat) (hi : i < L.length) :
    ((smallTT L p)[i]! &&& 0xff).toNat = indexIntoF (cumArr L) i ∧
      indexIntoF (cumArr L) i = (L.getD (Spec.Bwt.next L i) 0).toNat ∧
      ((smallTT L p)[i]! >>> 8).toNat = (smallLinks L p (cumArr L))[i]! := by
  have hb := indexIntoF_cumArr L i hi
  have hb' : indexIntoF (cumArr L) i < 256 := by
    rw [hb]
    exact (L.getD (Spec.Bwt.next L i) 0).toNat_lt
  have h := entry_parts _ _ hb' (Nat.lt_trans (smallLinks_lt L p hp i hi) hL)
  rw [smallTT_get L p i hi]
  exact ⟨h.1, hb, h.2⟩

/-! ### What `LL` asks of its `tt` -/

/-- Every link of small mode's table is below `nblock` (`LL.links`). -/
theorem smallTT_links (L : List UInt8) (p : Nat) (hp : p < L.length) (hL : L.length < 2 ^ 24) :
    ∀ i < L.length, ((smallTT L p)[i]! >>> 8).toNat < L.length := by
  intro i hi
  rw [(smallTT_parts L p hp hL i hi).2.2]
  exact smallLinks_lt L p hp i hi

/-- Every entry of small mode's table is in its byte's bucket of `cftab` (`LL.bucket`); entry `j`
of `cftab` is `cum L j` (`cumArr_get_nat`). -/
theorem smallTT_bucket (L : List UInt8) (p : Nat) (hp : p < L.length) (hL : L.length < 2 ^ 24) :
    ∀ i < L.length, cum L ((smallTT L p)[i]! &&& 0xff).toNat ≤ i ∧
      i < cum L (((smallTT L p)[i]! &&& 0xff).toNat + 1) := by
  intro i hi
  obtain ⟨h1, h2, -⟩ := smallTT_parts L p hp hL i hi
  rw [h1, h2]
  have h := slot_bucket L (Spec.Bwt.next L i) (next_lt L (by omega) i)
  rwa [slot_next L i hi] at h

open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL in
/-- `LL` of `smallState`, from what the memory of `unRLE_obuf_to_output_SMALL`'s objects holds:
`ll16` and `ll4` the two halves of `smallLinks` (`SET_LL`, `bzlib_private.h:467-470`), `cftab`
the counts, and the two tables apart from the structures and the output. -/
theorem smallState_LL (lay : Lay) (L : List UInt8) (p : Nat) (hp : p < L.length)
    (hL : L.length < 2 ^ 24) (randomised : Bool) (storedCrc : UInt32)
    (l_size : lay.lo + 2 * L.length ≤ lay.oll.bytes.size)
    (q_size : lay.qo + (L.length + 1) / 2 ≤ lay.oq.bytes.size)
    (l_entries : ∀ i < L.length, readBytes lay.oll.bytes (lay.lo + 2 * i) 2 =
      encode 16 (BitVec.ofNat 16 (smallLinks L p (cumArr L))[i]!))
    (q_entries : ∀ i < L.length, Nibble i lay.oq.bytes[lay.qo + i / 2]!
      (BitVec.ofNat 8 ((smallLinks L p (cumArr L))[i]! >>> 16)))
    (c_words : ∀ j ≤ 256, readBytes lay.os.bytes (lay.so + 1096 + 4 * j) 4 =
      encode 32 (BitVec.ofNat 32 (cumArr L)[j]!))
    (l_s : Apart (lay.inLL16 L.length) lay.inState)
    (l_z : Apart (lay.inLL16 L.length) lay.inStream)
    (l_b : Apart (lay.inLL16 L.length) lay.inBuffer)
    (q_s : Apart (lay.inLL4 L.length) lay.inState)
    (q_z : Apart (lay.inLL4 L.length) lay.inStream)
    (q_b : Apart (lay.inLL4 L.length) lay.inBuffer) :
    LL lay (smallState L p randomised storedCrc).tt L.length (cum L) := by
  have htt : (smallState L p randomised storedCrc).tt = smallTT L p := rfl
  have hlink : ∀ i < L.length, ((smallTT L p)[i]! >>> 8).toBitVec =
      BitVec.ofNat 32 (smallLinks L p (cumArr L))[i]! := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_toBitVec, (smallTT_parts L p hp hL i hi).2.2, BitVec.toNat_ofNat]
    have := smallLinks_lt L p hp i hi
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [htt]
  refine
    { l_size, q_size, links := smallTT_links L p hp hL, l_entries := ?_, q_entries := ?_,
      c_words := ?_, c_mono := fun j _ => cum_mono L (Nat.le_succ j),
      c_top := (cum_256 L).le,
      bucket := smallTT_bucket L p hp hL, l_s, l_z, l_b, q_s, q_z, q_b }
  · intro i hi
    rw [l_entries i hi, hlink i hi, BitVec.setWidth_ofNat_of_le (by omega)]
  · intro i hi
    have e : ((BitVec.ofNat 32 (smallLinks L p (cumArr L))[i]!) >>> 16).setWidth 8 =
        BitVec.ofNat 8 ((smallLinks L p (cumArr L))[i]! >>> 16) := by
      have := smallLinks_lt L p hp i hi
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)]
    rw [hlink i hi, e]
    exact q_entries i hi
  · intro j hj
    rw [c_words j hj, cumArr_get_nat L j hj]

/-! ### The two walks -/

/-- Fast mode's walk, from small mode's: one link further. -/
def fastWalk (L : List UInt8) (w : Walk) : Walk := { w with tPos := Spec.Bwt.next L w.tPos }

/-- A step of fast mode's walk from `fastWalk w` follows a step of small mode's from `w`, for the
walks on the cycle of `origPtr`. -/
theorem small_sim (L : List UInt8) (p : Nat) (hp : p < L.length) (hL : L.length < 2 ^ 24) :
    Sim (smallTT L p) (fastTT L) (fastWalk L) (fun w => OnCycle L p w.tPos) := by
  -- what a step of each reads at a place on the cycle
  have reads : ∀ t, OnCycle L p t →
      ((smallTT L p)[t]! &&& 0xff).toUInt8 = L.getD (Spec.Bwt.next L t) 0 ∧
      ((smallTT L p)[t]! >>> 8).toNat = Spec.Bwt.next L t ∧
      ((fastTT L)[Spec.Bwt.next L t]! &&& 0xff).toUInt8 = L.getD (Spec.Bwt.next L t) 0 ∧
      ((fastTT L)[Spec.Bwt.next L t]! >>> 8).toNat = Spec.Bwt.next L (Spec.Bwt.next L t) := by
    intro t ht
    have htl := onCycle_lt hp ht
    obtain ⟨h1, h2, h3⟩ := smallTT_parts L p hp hL t htl
    have hf := (links_blockOf L hL).2 (Spec.Bwt.next L t) (next_lt L (by omega) t)
    refine ⟨?_, ?_, hf.1, hf.2⟩
    · apply UInt8.toNat_inj.mp
      rw [UInt32.toNat_toUInt8, h1, h2]
      exact Nat.mod_eq_of_lt (L.getD (Spec.Bwt.next L t) 0).toNat_lt
    · rw [h3, (smallLinks_get L p hp t htl).1 ht]
  refine { used := fun _ => rfl, next := ?_, keep := ?_ }
  · intro w rnd hw
    obtain ⟨h1, h2, h3, h4⟩ := reads w.tPos hw
    cases rnd <;>
      simp only [Walk.next, fastWalk, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  · intro w rnd hw
    have h2 := (reads w.tPos hw).2.1
    have e : (w.next (smallTT L p) rnd).2.tPos = Spec.Bwt.next L w.tPos := by
      cases rnd <;> simp only [Walk.next, h2, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    exact onCycle_next hp hw

/-! ### The same output -/

/-- The fast-mode state that stands where the small-mode state `s` does. -/
def toFast (L : List UInt8) (s : Output.State) : Output.State :=
  mapState (fastTT L) (fastWalk L) s

/-- Small mode's state `s` and fast mode's state `f` of the block `(L, p)` stand at the same place:
`s` walks `smallTT` on the cycle of `origPtr`, and `f` is `s` with fast mode's table and one link
further. -/
def Related (L : List UInt8) (p : Nat) (s f : Output.State) : Prop :=
  s.tt = smallTT L p ∧ OnCycle L p s.walk.tPos ∧ f = toFast L s

/-- The fields that the two states share: all but `tt` and `tPos`; so `BZ2_bzDecompress` finds
the block finished at the same call, with the same CRC (`bzlib.c:824-831`). -/
theorem Related.fields {L : List UInt8} {p : Nat} {s f : Output.State} (h : Related L p s f) :
    f.randomised = s.randomised ∧ f.nblock = s.nblock ∧ f.walk.used = s.walk.used ∧
      f.walk.rand = s.walk.rand ∧ f.k0 = s.k0 ∧ f.stateOutLen = s.stateOutLen ∧
      f.stateOutCh = s.stateOutCh ∧ f.crc = s.crc ∧ f.storedCrc = s.storedCrc ∧
      f.finished = s.finished := by
  obtain ⟨-, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The states small mode and fast mode hand to the output loop are related**, with and without
randomisation. -/
theorem related_start (L : List UInt8) (p : Nat) (hp : p < L.length) (hL : L.length < 2 ^ 24)
    (randomised : Bool) (storedCrc : UInt32) :
    Related L p (smallState L p randomised storedCrc) (fastState L p randomised storedCrc) := by
  have hsim := small_sim L p hp hL
  have hself := onCycle_self L p
  let w : Walk := { tPos := p, used := 0, rand := Rand.init }
  have hfast : ({ tPos := ((fastTT L)[p]! >>> 8).toNat, used := 0, rand := Rand.init } : Walk) =
      fastWalk L w := by
    simp only [fastWalk, w, fastTT]
    rw [((links_blockOf L hL).2 p hp).2]
  have hstep := hsim.next w randomised hself
  refine ⟨rfl, hsim.keep w randomised hself, ?_⟩
  unfold fastState smallState toFast mapState Bzip2.Proofs.StreamInvariance.Output.start
  simp only [hfast]
  rw [hstep]

/-- **One output call** (`unRLE_obuf_to_output_SMALL` when `small`, else `_FAST`), with any room,
on related states: the same bytes, the same room left, the same verdict on corruption, and the
states stay related. The table of each is unchanged. -/
theorem Related.run {L : List UInt8} {p : Nat} {s f : Output.State} (h : Related L p s f)
    (hp : p < L.length) (hL : L.length < 2 ^ 24) (small : Bool) (avail : Nat) :
    (Output.run small f avail).bytes = (Output.run small s avail).bytes ∧
      (Output.run small f avail).avail = (Output.run small s avail).avail ∧
      (Output.run small f avail).corrupt = (Output.run small s avail).corrupt ∧
      Related L p (Output.run small s avail).state (Output.run small f avail).state := by
  obtain ⟨htt, hon, rfl⟩ := h
  obtain ⟨e, htt', hon'⟩ := sim_run (small_sim L p hp hL) small s avail htt hon
  unfold toFast
  rw [e]
  exact ⟨rfl, rfl, rfl, htt', hon', rfl⟩

/-- Output calls one after the other, with the rooms `avails`: what each call gives (bytes, room
left, verdict), and the state after the last. -/
def runCalls (small : Bool) (o : Output.State) :
    List Nat → List (ByteArray × Nat × Bool) × Output.State
  | [] => ([], o)
  | a :: as =>
    let r := Output.run small o a
    let t := runCalls small r.state as
    ((r.bytes, r.avail, r.corrupt) :: t.1, t.2)

theorem Related.runCalls {L : List UInt8} {p : Nat} (hp : p < L.length) (hL : L.length < 2 ^ 24)
    (small : Bool) (avails : List Nat) :
    ∀ {s f : Output.State}, Related L p s f →
      (BZ2_decompress.runCalls small f avails).1 = (BZ2_decompress.runCalls small s avails).1 ∧
      Related L p (BZ2_decompress.runCalls small s avails).2
        (BZ2_decompress.runCalls small f avails).2 := by
  induction avails with
  | nil => intro s f h; exact ⟨rfl, h⟩
  | cons a as ih =>
    intro s f h
    obtain ⟨h1, h2, h3, h4⟩ := h.run hp hL small a
    obtain ⟨h5, h6⟩ := ih h4
    refine ⟨?_, h6⟩
    simp only [BZ2_decompress.runCalls, h1, h2, h3, h5]

/-- **Small mode decodes to the same bytes.** For any block, `origPtr` inside it, randomised or
not, and any rooms of any number of output calls: `Output.run` on `smallState` gives the bytes,
rooms and verdicts it gives on `fastState`, the state `Parser.finishBlock` returns
(`finishBlock_run`), and the states after are related. -/
theorem runCalls_small_eq_fast (L : List UInt8) (p : Nat) (hp : p < L.length)
    (hL : L.length < 2 ^ 24) (randomised : Bool) (storedCrc : UInt32) (small : Bool)
    (avails : List Nat) :
    (runCalls small (smallState L p randomised storedCrc) avails).1 =
        (runCalls small (fastState L p randomised storedCrc) avails).1 ∧
      Related L p (runCalls small (smallState L p randomised storedCrc) avails).2
        (runCalls small (fastState L p randomised storedCrc) avails).2 := by
  have h := Related.runCalls hp hL small avails (related_start L p hp hL randomised storedCrc)
  exact ⟨h.1.symm, h.2⟩

end Bzip2.Bridge.Fn.BZ2_decompress

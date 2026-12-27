import fn.BZ2_compressBlock.Spec

/-!
# The memory of a call of `handle_compress`

`handle_compress (strm)` (`bzlib.c:360-403`) works on two parts of the memory. The compressor's own
part is `Rep` (`fn/BZ2_compressBlock/StateMem.lean`). The other part is the caller's: the stream's
window fields and the two windows they point at.

| field | offset | written |
|---|---|---|
| `strm->next_in`, `avail_in` | 0, 8 | `copy_input_until_stop` |
| `strm->total_in_lo32`, `total_in_hi32` | 12, 16 | `copy_input_until_stop` |
| `strm->next_out`, `avail_out` | 24, 32 | `copy_output_until_stop` |
| `strm->total_out_lo32`, `total_out_hi32` | 36, 40 | `copy_output_until_stop` |

* `Buffers`: where `next_in` and `next_out` point when the call starts.
* `Windows`: what the call assumes of the caller's part.
* `Moved`: what the caller's part is after `used` bytes of input and the output `out`.
* `Layout.moved`: the layout with the totals moved on. Every address is as it was.
* `Setting`: what `BZ2_compressBlock` needs besides `Rep` and `Inv` (`Caller`), for every block the
  call closes.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Caller Reshaped)
open BZ2_bzCompressEnd (Address)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-- Where `next_in` and `next_out` point when the call starts. -/
structure Buffers where
  inp : Address
  out : Address

/-- The objects of the compressor that the calls write: the `EState` and the three workspaces. -/
def Own (L : Layout) (b : Nat) : Prop :=
  b = L.state.block ∨ b = L.arr1.block ∨ b = L.arr2.block ∨ b = L.ftab.block

/-- What the call assumes of the caller's windows, `avail_in = input.size` and
`avail_out = availOut`. A pointer need only be set if its count is not 0. The input and the output
share no byte with each other, with the `bz_stream`, or with the compressor's memory. Either may be
in the object that holds the `bz_stream`, as `bzf->buf` is (`bzlib.c:892-902`). -/
structure Windows (glob : String → Ptr) (L : Layout) (B : Buffers) (input : ByteArray)
    (availOut : Nat) (m : Mem) : Prop where
  in_lt : input.size < 2 ^ 32
  out_lt : availOut < 2 ^ 32
  /-- The four window fields of the stream. -/
  fields : ∃ o, m[L.stream.block]? = some o ∧
    readBytes o.bytes (L.stream.offset + 8) 4 = encode 32 (BitVec.ofNat 32 input.size) ∧
    readBytes o.bytes (L.stream.offset + 32) 4 = encode 32 (BitVec.ofNat 32 availOut) ∧
    (0 < input.size → readBytes o.bytes L.stream.offset 8 = encodePtr B.inp.ptr) ∧
    (0 < availOut → readBytes o.bytes (L.stream.offset + 24) 8 = encodePtr B.out.ptr)
  /-- The input: `input.size` defined bytes of a live object. -/
  inp : 0 < input.size → ∃ o, m[B.inp.block]? = some o ∧ o.live = true ∧
    B.inp.offset + input.size ≤ o.bytes.size ∧
    ∀ j < input.size, o.bytes[B.inp.offset + j]! = .val (input[j]!).toBitVec
  in_own : 0 < input.size → ¬ Own L B.inp.block
  in_stream : 0 < input.size → B.inp.block = L.stream.block →
    B.inp.offset + input.size ≤ L.stream.offset ∨ L.stream.offset + 80 ≤ B.inp.offset
  /-- The output: room for `availOut` bytes in a live, writable object. -/
  out : 0 < availOut → ∃ o, m[B.out.block]? = some o ∧ o.live = true ∧ o.writable = true ∧
    B.out.offset + availOut ≤ o.bytes.size
  out_own : 0 < availOut → ¬ Own L B.out.block
  out_stream : 0 < availOut → B.out.block = L.stream.block →
    B.out.offset + availOut ≤ L.stream.offset ∨ L.stream.offset + 80 ≤ B.out.offset
  /-- The library's constant tables `BZ2_crc32Table` and `incs` are not in the output's object. -/
  out_table : 0 < availOut → B.out.block ≠ L.table.block ∧
    ∀ g d, glob "blocksort.c:incs" = .mem g d → B.out.block ≠ g
  apart : 0 < input.size → 0 < availOut → B.inp.block = B.out.block →
    B.inp.offset + input.size ≤ B.out.offset ∨ B.out.offset + availOut ≤ B.inp.offset

/-- A window's pointer after `n` bytes: as the call found it (`old`) if none was used. -/
def movedPtr (old : List Byte) (a : Address) (n : Nat) : List Byte :=
  if n = 0 then old else encodePtr (.mem a.block ((a.offset + n : Nat) : Int))

/-- The caller's memory `m0` after the call has consumed `used` bytes of the input and handed out
the bytes `out`, in `m'`. -/
structure Moved (L : Layout) (B : Buffers) (input : ByteArray) (availOut used : Nat)
    (out : ByteArray) (m0 m : Mem) : Prop where
  used_le : used ≤ input.size
  out_le : out.size ≤ availOut
  /-- The four window fields are moved on. (`Rep` gives the totals.) -/
  fields : ∀ o0 o : Obj, m0[L.stream.block]? = some o0 → m[L.stream.block]? = some o →
    readBytes o.bytes (L.stream.offset + 8) 4 =
      encode 32 (BitVec.ofNat 32 (input.size - used)) ∧
    readBytes o.bytes (L.stream.offset + 32) 4 =
      encode 32 (BitVec.ofNat 32 (availOut - out.size)) ∧
    readBytes o.bytes L.stream.offset 8 =
      movedPtr (readBytes o0.bytes L.stream.offset 8) B.inp used ∧
    readBytes o.bytes (L.stream.offset + 24) 8 =
      movedPtr (readBytes o0.bytes (L.stream.offset + 24) 8) B.out out.size
  /-- The output is at the `next_out` the call found. -/
  written : ∀ o, m[B.out.block]? = some o → ∀ i < out.size,
    o.bytes[B.out.offset + i]! = .val (out.data.toList[i]!).toBitVec
  /-- Every object is there, with its size, kind, flags and address. -/
  shape : ∀ (b : Nat) (o : Obj), m0[b]? = some o →
    ∃ a : Array Byte, m[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size
  /-- Outside the compressor's objects, only the stream's window fields and totals and the output's
  bytes have changed. -/
  other : ∀ (b : Nat) (o o' : Obj), ¬ Own L b → m0[b]? = some o → m[b]? = some o' → ∀ i,
    ¬ (b = L.stream.block ∧ ((L.stream.offset ≤ i ∧ i < L.stream.offset + 20) ∨
      (L.stream.offset + 24 ≤ i ∧ i < L.stream.offset + 44))) →
    ¬ (b = B.out.block ∧ B.out.offset ≤ i ∧ i < B.out.offset + out.size) →
    o'.bytes[i]! = o.bytes[i]!
  /-- The live stack objects are the same. -/
  same : Mem.Same m0 m

/-- A 64-bit total from its two halves. -/
def total (lo hi : BitVec 32) : Nat := lo.toNat + 2 ^ 32 * hi.toNat

/-- The layout after `n` more bytes of input and `k` more of output: `total_in` and `total_out`
moved on, modulo `2 ^ 64`. -/
def _root_.Bzip2.Bridge.Fn.BZ2_compressBlock.Layout.moved (L : Layout) (n k : Nat) : Layout :=
  { L with
    totalInLo := BitVec.ofNat 32 (total L.totalInLo L.totalInHi + n)
    totalInHi := BitVec.ofNat 32 ((total L.totalInLo L.totalInHi + n) / 2 ^ 32)
    totalOutLo := BitVec.ofNat 32 (total L.totalOutLo L.totalOutHi + k)
    totalOutHi := BitVec.ofNat 32 ((total L.totalOutLo L.totalOutHi + k) / 2 ^ 32) }

theorem ofNat_total (lo hi : BitVec 32) :
    BitVec.ofNat 32 (total lo hi) = lo ∧ BitVec.ofNat 32 (total lo hi / 2 ^ 32) = hi := by
  have h1 := lo.isLt
  have h2 := hi.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat, total] <;> omega

theorem moved_zero (L : Layout) : L.moved 0 0 = L := by
  obtain ⟨h1, h2⟩ := ofNat_total L.totalInLo L.totalInHi
  obtain ⟨h3, h4⟩ := ofNat_total L.totalOutLo L.totalOutHi
  simp only [Layout.moved, Nat.add_zero, h1, h2, h3, h4]

/-- The memories the call can go through, as far as placements see them. From `m`, the bytes of
objects change, and `BZ2_compressBlock` closes blocks. -/
inductive Grows (E : Env) (L : Layout) (m : Mem) : Mem → Prop
  | refl : Grows E L m m
  | bytes {m1 m2 : Mem} : Grows E L m m1 → Reshaped m1 m2 → Grows E L m m2
  | close {m1 m2 : Mem} (v : BitVec 8) : Grows E L m m1 →
      (E.call "BZ2_compressBlock" (BZ2_compressBlock.callArgs L v)).run m1 = .ok (.void, m2) →
      Grows E L m m2

theorem Grows.trans {E : Env} {L : Layout} {m m1 m2 : Mem} (h : Grows E L m m1)
    (h' : Grows E L m1 m2) : Grows E L m m2 := by
  induction h' with
  | refl => exact h
  | bytes _ r ih => exact ih.bytes r
  | close v _ e ih => exact ih.close v e

/-- What closing blocks needs besides `Rep` and `Inv`: `BZ2_compressBlock`'s `Caller`, with its
condition `place` for every block that the call can close. -/
structure Setting (E : Env) (L : Layout) (m : Mem) : Prop where
  /-- The state and the workspaces start their objects, as `malloc`'s blocks do. -/
  state0 : L.state.offset = 0
  arr1_0 : L.arr1.offset = 0
  arr2_0 : L.arr2.offset = 0
  ftab_0 : L.ftab.offset = 0
  /-- No message is printed. -/
  quiet : L.verbosity.toInt < 2
  /-- `ftab` holds no byte of a stored pointer. It may be undefined. -/
  clean : ∀ o, m[L.ftab.block]? = some o → ∀ x : Nat, (o.bytes[x]!).bits ≠ none
  /-- The sort's constant table `incs` (`blocksort.c:480-482`) is linked in, apart from the
  stream, the state and the workspaces. -/
  incs : ∃ (kg : Nat) (obg : Obj), E.glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    ¬ Own L kg ∧ L.stream.block ≠ kg
  /-- Whenever `BZ2_blockSort` returns, the placement puts the 256-byte array `yy` of
  `generateMTFValues` (`compress.c:122`) inside the 64-bit address space. -/
  place : ∀ m1 m2 m3 : Mem, Grows E L m m1 →
    (E.call "BZ2_blockSort" [.ptr L.state.ptr]).run m1 = .ok (.void, m2) → Reshaped m2 m3 →
    E.stackPlace m3 256 + 256 < 2 ^ 64

/-- `Caller` for a block closed in the memory `m`. -/
theorem Setting.caller {E : Env} {L : Layout} {m : Mem} (h : Setting E L m) (n k : Nat) :
    Caller E (L.moved n k) m where
  state0 := h.state0
  arr1_0 := h.arr1_0
  arr2_0 := h.arr2_0
  ftab_0 := h.ftab_0
  quiet := h.quiet
  clean := h.clean
  incs := by
    obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6, -⟩ := h.incs
    simp only [Own, not_or] at h6
    exact ⟨kg, obg, h1, h2, h3, h4, h5, Ne.symm h6.1, Ne.symm h6.2.1, Ne.symm h6.2.2.1,
      Ne.symm h6.2.2.2⟩
  place := fun m1 m2 m3 r c r' => h.place m1 m2 m3 (Grows.refl.bytes r) c r'

/-- `Setting` carries over to a later memory that has `ftab` clean and `incs` as it was. -/
theorem Setting.later {E : Env} {L : Layout} {m m' : Mem} (h : Setting E L m)
    (g : Grows E L m m')
    (hc : ∀ o, m'[L.ftab.block]? = some o → ∀ x : Nat, (o.bytes[x]!).bits ≠ none)
    (hk : ∀ g d, E.glob "blocksort.c:incs" = .mem g d → ¬ Own L g → L.stream.block ≠ g →
      g < m.size → m'[g]? = m[g]?) : Setting E L m' :=
  { h with
    clean := hc
    incs := by
      obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6, h7⟩ := h.incs
      exact ⟨kg, obg, h1, (hk _ _ h1 h6 h7 (bsW.lt_size_of_get? h2)).trans h2, h3, h4, h5, h6, h7⟩
    place := fun m1 m2 m3 r => h.place m1 m2 m3 (g.trans r) }

/-- **`place` holds for real placements.** It is enough that the placement fits `yy` whenever the
live objects are those of `m`, with their sizes and addresses, and that the two calls add only dead
objects (their frames, once they have returned). The default placement (`Placement.reuse`) looks at
live objects only. -/
theorem place_of_dead {E : Env} {L : Layout} {m : Mem}
    (fits : ∀ m', (∀ (b : Nat) (o' : Obj), m'[b]? = some o' → o'.live = true →
      ∃ o : Obj, m[b]? = some o ∧ o'.addr = o.addr ∧ o'.bytes.size = o.bytes.size) →
      E.stackPlace m' 256 + 256 < 2 ^ 64)
    (dead : ∀ f ∈ ["BZ2_compressBlock", "BZ2_blockSort"], ∀ (args : List Val) (m1 m2 : Mem),
      (E.call f args).run m1 = .ok (.void, m2) →
      ∀ (b : Nat) (o' : Obj), m2[b]? = some o' → o'.live = true →
        ∃ o : Obj, m1[b]? = some o ∧ o.live = true ∧ o'.addr = o.addr ∧
          o'.bytes.size = o.bytes.size) :
    ∀ m1 m2 m3 : Mem, Grows E L m m1 →
      (E.call "BZ2_blockSort" [.ptr L.state.ptr]).run m1 = .ok (.void, m2) → Reshaped m2 m3 →
      E.stackPlace m3 256 + 256 < 2 ^ 64 := by
  have back {m1 m2 : Mem} (r : Reshaped m1 m2) (b : Nat) (o' : Obj) (h : m2[b]? = some o')
      (hl : o'.live = true) : ∃ o : Obj, m1[b]? = some o ∧ o.live = true ∧ o'.addr = o.addr ∧
        o'.bytes.size = o.bytes.size := by
    have hb : b < m1.size := by rw [← r.1]; exact bsW.lt_size_of_get? h
    obtain ⟨a, e, z⟩ := r.2 b m1[b] (Array.getElem?_eq_getElem hb)
    rw [h] at e
    cases e
    exact ⟨_, Array.getElem?_eq_getElem hb, hl, rfl, z⟩
  have live {m1 : Mem} (g : Grows E L m m1) : ∀ (b : Nat) (o' : Obj), m1[b]? = some o' →
      o'.live = true → ∃ o : Obj, m[b]? = some o ∧ o'.addr = o.addr ∧
        o'.bytes.size = o.bytes.size := by
    induction g with
    | refl => exact fun b o' h _ => ⟨o', h, rfl, rfl⟩
    | bytes _ r ih =>
      intro b o' h hl
      obtain ⟨o, h1, h2, h3, h4⟩ := back r b o' h hl
      obtain ⟨p, k1, k2, k3⟩ := ih b o h1 h2
      exact ⟨p, k1, h3.trans k2, h4.trans k3⟩
    | close v _ e ih =>
      intro b o' h hl
      obtain ⟨o, h1, h2, h3, h4⟩ := dead _ (by simp) _ _ _ e b o' h hl
      obtain ⟨p, k1, k2, k3⟩ := ih b o h1 h2
      exact ⟨p, k1, h3.trans k2, h4.trans k3⟩
  intro m1 m2 m3 g c r
  refine fits m3 fun b o' h hl => ?_
  obtain ⟨o, h1, h2, h3, h4⟩ := back r b o' h hl
  obtain ⟨q, j1, j2, j3, j4⟩ := dead _ (by simp) _ _ _ c b o h1 h2
  obtain ⟨p, k1, k2, k3⟩ := live g b q j1 j2
  exact ⟨p, k1, (h3.trans j3).trans k2, (h4.trans j4).trans k3⟩

end Bzip2.Bridge.Fn.handle_compress

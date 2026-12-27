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
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Caller Grown SortDead)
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

/-- What closing blocks needs besides `Rep` and `Inv`: `BZ2_compressBlock`'s `Caller`, with a
condition on the placement of stack objects, `fits`, for its `place`. -/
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
  /-- The address space has room for the 256-byte array `yy` of `generateMTFValues`
  (`compress.c:122`): the placement puts it below `2 ^ 64` whenever the live objects are those of
  `m`, with their sizes and addresses. This says nothing of what a function does. `fits_reuse`
  proves it for the default placement. -/
  fits : ∀ m' : Mem, Grown m m' → E.stackPlace m' 256 + 256 < 2 ^ 64

/-- `Caller` for a block closed in the memory `m`. `BZ2_blockSort` has added only dead objects when
`generateMTFValues` runs, so `fits` places `yy`. -/
theorem Setting.caller {E : Env} {L : Layout} {m : Mem} (h : Setting E L m)
    (hd : SortDead E (E.call "BZ2_blockSort")) (n k : Nat) : Caller E (L.moved n k) m where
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
  place := fun _ _ m3 r c r' => h.fits m3 ((r.grown.trans (c.grown hd)).trans r'.grown)

/-- `Setting` carries over to a later memory that has `ftab` clean and `incs` as it was. -/
theorem Setting.later {E : Env} {L : Layout} {m m' : Mem} (h : Setting E L m)
    (g : Grown m m')
    (hc : ∀ o, m'[L.ftab.block]? = some o → ∀ x : Nat, (o.bytes[x]!).bits ≠ none)
    (hk : ∀ g d, E.glob "blocksort.c:incs" = .mem g d → ¬ Own L g → L.stream.block ≠ g →
      g < m.size → m'[g]? = m[g]?) : Setting E L m' :=
  { h with
    clean := hc
    incs := by
      obtain ⟨kg, obg, h1, h2, h3, h4, h5, h6, h7⟩ := h.incs
      exact ⟨kg, obg, h1, (hk _ _ h1 h6 h7 (bsW.lt_size_of_get? h2)).trans h2, h3, h4, h5, h6, h7⟩
    fits := fun m1 r => h.fits m1 (g.trans r) }

/-- The objects of `m` have the addresses in `m'` that they have in `m`. -/
theorem addrOf_grown {m m' : Mem} (g : Grown m m') (base : Nat) {b : Nat} (hb : b < m.size) :
    Mem.addrOf base m' b = Mem.addrOf base m b := by
  have top : ∀ k ≤ m.size, Mem.top base m' k = Mem.top base m k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have e := Array.getElem?_eq_getElem (show k < m.size from hk)
      obtain ⟨a, e', z⟩ := g.old k _ e
      simp only [Mem.top, e, e', z, ih (Nat.le_of_lt hk)]
  have e := Array.getElem?_eq_getElem hb
  obtain ⟨a, e', -⟩ := g.old b _ e
  simp only [Mem.addrOf, e, e', top b (Nat.le_of_lt hb)]

/-- **`fits` holds for the default placement** (`Placement.reuse`), which looks at the live objects
only: it is enough that those of `m` lie below `2 ^ 62`, as `Placement.Room` asks of all. -/
theorem fits_reuse {E : Env} {m : Mem} (hp : E.stackPlace = Placement.reuse E.addrBase)
    (hb : E.addrBase < 2 ^ 62)
    (room : ∀ (b : Nat) (o : Obj), m[b]? = some o → o.live = true →
      E.addr m b + o.bytes.size < 2 ^ 62) :
    ∀ m' : Mem, Grown m m' → E.stackPlace m' 256 + 256 < 2 ^ 64 := by
  intro m' g
  have h : Placement.reuse E.addrBase m' 256 < 2 ^ 62 + 16 := by
    rw [Placement.reuse_eq]
    refine list_foldl_inv _ (fun t => t < 2 ^ 62 + 16) _ _ (Mem.first_lt _ hb) ?_
    intro t b _ ht
    unfold reuseStep
    cases e : m'[b]? with
    | none => exact ht
    | some o' =>
      by_cases hl : o'.live
      · by_cases hlt : b < m.size
        · have e0 := Array.getElem?_eq_getElem hlt
          obtain ⟨a, e1, z⟩ := g.old b _ e0
          obtain rfl := Option.some.inj (e1.symm.trans e)
          have hl' : m[b].live = true := hl
          have h1 := room b _ e0 hl'
          have h2 := Mem.past_le (Mem.addrOf E.addrBase m b) m[b].bytes.size
          simp only [hl', ite_true, addrOf_grown g E.addrBase hlt, z]
          unfold Env.addr at h1
          exact max_lt ht (by omega)
        · rw [g.new b o' (by omega) e] at hl
          cases hl
      · simpa [hl] using ht
  rw [hp]
  omega

end Bzip2.Bridge.Fn.handle_compress

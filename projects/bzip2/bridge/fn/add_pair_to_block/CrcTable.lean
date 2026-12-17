import fn.add_pair_to_block.Layout
import Bzip2.Bridge.Lifted.Globals

/-!
# The library's `BZ2_crc32Table` meets `Table`

`Table` (`Layout.lean`) assumes that `BZ2_crc32Table` holds `Oracle.Crc.table`, the table the
Oracle *generates* (`oracle/Bzip2/Oracle/Crc.lean`, eight shift-and-xor steps per entry). The
library's table is the literal one of `crctable.c`, which the lifter copies into
`Globals.BZ2_crc32Table`. This module shows that the two agree, so that the assumption can be met:

* `crcTable_ints`: the 256 values of `crctable.c` are the Oracle's, checked by the kernel;
* `crcTable_entries`: so the object `Global.obj` makes of the global holds, at bytes `4 * i`, the
  Oracle's entry `i`, little-endian;
* `table_of_obj`: in any memory where the global is still at object 10, its place in
  `Globals.all` (where `globalMem` and `globalAddr`, which the linked library starts from, put
  it), with the bytes it starts with, `Table` holds for every `EState` object other than 10.
  Nothing in libbz2 writes `BZ2_crc32Table`.
-/

namespace Bzip2.Bridge.Fn.add_pair_to_block

open Bzip2.Bridge Bzip2.Oracle

/-- The values of a global whose initializer is one array of 32-bit integers. -/
def ints32 : List Init → List Nat
  | [.ints 32 vs] => vs
  | _ => []

/-- `crctable.c`'s 256 values, as the lifter copied them, are the Oracle's table. -/
theorem crcTable_ints :
    ints32 Globals.BZ2_crc32Table.init = (List.range 256).map fun i => (Crc.table[i]!).toNat := by
  decide +kernel

theorem crcTable_init :
    Globals.BZ2_crc32Table.init = [.ints 32 (ints32 Globals.BZ2_crc32Table.init)] := rfl

theorem flatMap_encode32_length (xs : List (BitVec 32)) :
    (xs.flatMap (encode 32)).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, ih, encode32_length, List.length_cons]
    omega

theorem flatMap_encode32_get! (xs : List (BitVec 32)) (p : Nat) (hp : p < 4 * xs.length) :
    (xs.flatMap (encode 32))[p]! = (encode 32 xs[p / 4]!)[p % 4]! := by
  induction xs generalizing p with
  | nil => simp at hp
  | cons v vs ih =>
    rw [List.flatMap_cons]
    by_cases h : p < 4
    · rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by rw [encode32_length]; exact h),
        show p / 4 = 0 by omega, show p % 4 = p by omega, List.getElem!_cons_zero,
        List.getElem!_eq_getElem?_getD]
    · rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by rw [encode32_length]; omega), encode32_length,
        ← List.getElem!_eq_getElem?_getD, ih (p - 4) (by simp at hp; omega),
        show p / 4 = (p - 4) / 4 + 1 by omega, List.getElem!_cons_succ,
        show p % 4 = (p - 4) % 4 by omega]

/-- The Oracle's table as 32-bit values. -/
def tableVals : List (BitVec 32) := (List.range 256).map fun i => (Crc.table[i]!).toBitVec

/-- The bytes of the object the global starts as: the Oracle's table, little-endian. -/
theorem crcTable_bytes (glob : String → Ptr) :
    (Globals.BZ2_crc32Table.obj glob).bytes = (tableVals.flatMap (encode 32)).toArray := by
  have hv : ∀ i : Nat, BitVec.ofNat 32 (Crc.table[i]!).toNat = (Crc.table[i]!).toBitVec :=
    fun i => by
      apply BitVec.eq_of_toNat_eq
      simp
  unfold Global.obj
  rw [crcTable_init, crcTable_ints]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Init.bytes, tableVals,
    List.flatMap_map, hv]

theorem crcTable_size (glob : String → Ptr) :
    (Globals.BZ2_crc32Table.obj glob).bytes.size = 1024 := by
  rw [crcTable_bytes, List.size_toArray, flatMap_encode32_length]
  simp [tableVals]

/-- Entry `i` of the global, at bytes `4 * i`, is the Oracle's entry `i`. -/
theorem crcTable_entries (glob : String → Ptr) (i : Nat) (hi : i < 256) :
    readBytes (Globals.BZ2_crc32Table.obj glob).bytes (4 * i) 4 =
      encode 32 (Crc.table[i]!).toBitVec := by
  have hl : tableVals.length = 256 := by simp [tableVals]
  apply (readBytes_four_eq _ _ _ (by rw [crcTable_size]; omega)).mpr
  intro k hk
  rw [crcTable_bytes, List.getElem!_toArray, flatMap_encode32_get! _ _ (by omega),
    show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega,
    encode32_get! _ _ hk]
  have : tableVals[i]! = (Crc.table[i]!).toBitVec := by
    rw [List.getElem!_eq_getElem?_getD]
    simp [tableVals, List.getElem?_range hi]
  rw [this]

/-- Where `globalAddr` puts `BZ2_crc32Table`: object 10, byte 0. -/
theorem crcTable_addr (ext : String → Ptr) :
    globalAddr Globals.all ext "BZ2_crc32Table" = .mem 10 0 := rfl

/-- The globals' initial memory holds the global's object at 10. -/
theorem crcTable_globalMem (ext : String → Ptr) :
    (globalMem Globals.all ext)[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := rfl

/-- **`Table` can be met.** With the globals where the linked library puts them
(`glob = globalAddr Globals.all ext`), in any memory whose object 10 is still the one
`BZ2_crc32Table` starts as (`globalMem` gives one), `Table` holds for every `EState` object `sb`
other than 10. -/
theorem table_of_obj (ext : String → Ptr) (m : Mem) (sb : Nat)
    (hm : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext))) (hsb : sb ≠ 10) :
    Table (globalAddr Globals.all ext) m sb 10 0
      (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) where
  glob_eq := crcTable_addr ext
  obj := hm
  live := rfl
  ne := Ne.symm hsb
  align := rfl
  size := by rw [crcTable_size]
  entries := fun i hi => by rw [Nat.zero_add]; exact crcTable_entries _ i hi

end Bzip2.Bridge.Fn.add_pair_to_block

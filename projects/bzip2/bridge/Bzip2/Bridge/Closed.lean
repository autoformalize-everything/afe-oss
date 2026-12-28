import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress
import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress
import fn.mainSimpleSort.Example
import fn.add_pair_to_block.CrcTable

/-! Facts about the library's initial memory for closed buffer calls. -/

namespace Bzip2.Bridge.Closed

open Bzip2.Bridge
open private gaps from Bzip2.Oracle.Compress.MainSort

set_option maxRecDepth 100000

/-- The generated library image places the three compression and decompression
constant tables in consecutive global objects. -/
theorem table_addresses (ext : String → Ptr) :
    globalAddr Globals.all ext "blocksort.c:incs" = .mem 9 0 ∧
    globalAddr Globals.all ext "BZ2_crc32Table" = .mem 10 0 ∧
    globalAddr Globals.all ext "BZ2_rNums" = .mem 11 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem incs_object (ext : String → Ptr) :
    (globalMem Globals.all ext)[9]? =
      some (Globals.blocksort_incs.obj (globalAddr Globals.all ext)) := rfl

theorem incs_contents (ext : String → Ptr) :
    let o := Globals.blocksort_incs.obj (globalAddr Globals.all ext)
    o.live = true ∧ 56 ≤ o.bytes.size ∧
      ∀ k < 14, readBytes o.bytes (4 * k) 4 =
        encode 32 (BitVec.ofNat 32 gaps[k]!) := by
  simpa only [Fn.mainSimpleSort.Example.incs, Globals.blocksort_incs,
    Global.obj, List.flatMap_cons, List.flatMap_nil, List.append_nil, Init.bytes] using
      Fn.mainSimpleSort.Example.incs_ok

theorem crc_object (ext : String → Ptr) :
    (globalMem Globals.all ext)[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := rfl

theorem crc_contents (ext : String → Ptr) :
    let o := Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)
    o.live = true ∧ 1024 ≤ o.bytes.size ∧
      ∀ k < 256, readBytes o.bytes (4 * k) 4 =
        encode 32 (Bzip2.Oracle.Crc.table[k]!).toBitVec := by
  exact ⟨rfl, (Fn.add_pair_to_block.crcTable_size _).ge,
    Fn.add_pair_to_block.crcTable_entries _⟩

theorem rnums_object (ext : String → Ptr) :
    (globalMem Globals.all ext)[11]? =
      some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)) := rfl

private theorem rnums_init :
    Globals.BZ2_rNums.init =
      [.ints 32 Bzip2.Oracle.Decompress.Block.Rand.rNums.toList] := by
  rfl

private def rnums_values : List (BitVec 32) :=
  Bzip2.Oracle.Decompress.Block.Rand.rNums.toList.map (BitVec.ofNat 32)

private theorem rnums_bytes (glob : String → Ptr) :
    (Globals.BZ2_rNums.obj glob).bytes =
      (rnums_values.flatMap (encode 32)).toArray := by
  unfold Global.obj rnums_values
  rw [rnums_init]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Init.bytes, List.flatMap_map]

private theorem rnums_size (glob : String → Ptr) :
    (Globals.BZ2_rNums.obj glob).bytes.size = 2048 := by
  rw [rnums_bytes, List.size_toArray,
    Fn.add_pair_to_block.flatMap_encode32_length]
  decide

theorem rnums_entries (glob : String → Ptr) (i : Nat) (hi : i < 512) :
    readBytes (Globals.BZ2_rNums.obj glob).bytes (4 * i) 4 =
      encode 32 (BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) := by
  apply (Fn.add_pair_to_block.readBytes_four_eq _ _ _
    (by rw [rnums_size]; omega)).mpr
  intro k hk
  rw [rnums_bytes, List.getElem!_toArray,
    Fn.add_pair_to_block.flatMap_encode32_get! _ _ (by
      unfold rnums_values
      simp only [List.length_map, Array.length_toList]
      have : Bzip2.Oracle.Decompress.Block.Rand.rNums.size = 512 := by decide
      omega),
    show (4 * i + k) / 4 = i by omega,
    show (4 * i + k) % 4 = k by omega,
    Fn.add_pair_to_block.encode32_get! _ _ hk]
  have hs : Bzip2.Oracle.Decompress.Block.Rand.rNums.size = 512 := by decide
  have hi' : i < Bzip2.Oracle.Decompress.Block.Rand.rNums.size := by omega
  simp [rnums_values, hi']

/-- The two decoder tables follow from the unchanged global objects in a
caller memory. The output buffer may be elsewhere in the same allocation as
the input, but cannot be a constant table object when it has positive room. -/
theorem decoder_tables (ext : String → Ptr) (m : Mem)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hc : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)))
    (hr : m[11]? = some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)))
    (hout : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11) :
    Fn.BZ2_bzBuffToBuffDecompress.Table m a
      (globalAddr Globals.all ext "BZ2_crc32Table") 256
      (fun i => (Bzip2.Oracle.Crc.table[i]!).toBitVec) ∧
    Fn.BZ2_bzBuffToBuffDecompress.Table m a
      (globalAddr Globals.all ext "BZ2_rNums") 512
      (fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) := by
  constructor
  · refine ⟨10, 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pos eq; exact (hout pos).1 eq.symm
    · exact Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)
    · exact hc
    · rfl
    · exact (Fn.add_pair_to_block.crcTable_size _).ge
    · intro i hi
      simpa only [Nat.zero_add] using
        Fn.add_pair_to_block.crcTable_entries (globalAddr Globals.all ext) i hi
  · refine ⟨11, 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pos eq; exact (hout pos).2 eq.symm
    · exact Globals.BZ2_rNums.obj (globalAddr Globals.all ext)
    · exact hr
    · rfl
    · exact (rnums_size _).ge
    · intro i hi
      simpa only [Nat.zero_add] using rnums_entries (globalAddr Globals.all ext) i hi

/-- The sort gaps are present whenever the caller has preserved global object 9. -/
theorem incs_table (ext : String → Ptr) (m : Mem)
    (hm : m[9]? = some (Globals.blocksort_incs.obj (globalAddr Globals.all ext))) :
    ∃ b o, globalAddr Globals.all ext "blocksort.c:incs" = .mem b 0 ∧
      m[b]? = some o ∧ o.live = true ∧ 56 ≤ o.bytes.size ∧
      ∀ k < 14, readBytes o.bytes (4 * k) 4 =
        encode 32 (BitVec.ofNat 32 gaps[k]!) := by
  obtain ⟨live, size, entries⟩ := incs_contents ext
  exact ⟨9, _, rfl, hm, live, size, entries⟩

/-- The CRC table is ready for a fresh compressor state after the globals. -/
theorem compressor_crc (ext : String → Ptr) (m : Mem)
    (hm : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext))) :
    Fn.add_pair_to_block.Table (globalAddr Globals.all ext) m
      (m.size + 1) 10 0
      (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := by
  have lt : 10 < m.size := (Array.getElem?_eq_some_iff.mp hm).1
  exact Fn.add_pair_to_block.table_of_obj ext m (m.size + 1) hm (by omega)

/-- The caller's objects follow the library's generated initial globals. -/
def initial (ext : String → Ptr) (caller : Array Obj) : Mem :=
  globalMem Globals.all ext ++ caller

theorem initial_incs (ext : String → Ptr) (caller : Array Obj) :
    (initial ext caller)[9]? =
      some (Globals.blocksort_incs.obj (globalAddr Globals.all ext)) := by
  have h : 9 < (globalMem Globals.all ext).size := by
    simpa only [globalMem, List.size_toArray, List.length_map] using
      (show 9 < Globals.all.length by decide)
  rw [initial, Array.getElem?_append_left h]
  exact incs_object ext

theorem initial_crc (ext : String → Ptr) (caller : Array Obj) :
    (initial ext caller)[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := by
  have h : 10 < (globalMem Globals.all ext).size := by
    simpa only [globalMem, List.size_toArray, List.length_map] using
      (show 10 < Globals.all.length by decide)
  rw [initial, Array.getElem?_append_left h]
  exact crc_object ext

theorem initial_rnums (ext : String → Ptr) (caller : Array Obj) :
    (initial ext caller)[11]? =
      some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)) := by
  have h : 11 < (globalMem Globals.all ext).size := by
    simpa only [globalMem, List.size_toArray, List.length_map] using
      (show 11 < Globals.all.length by decide)
  rw [initial, Array.getElem?_append_left h]
  exact rnums_object ext

theorem initial_decoder_tables (ext : String → Ptr) (caller : Array Obj)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hout : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11) :
    Fn.BZ2_bzBuffToBuffDecompress.Table (initial ext caller) a
      (globalAddr Globals.all ext "BZ2_crc32Table") 256
      (fun i => (Bzip2.Oracle.Crc.table[i]!).toBitVec) ∧
    Fn.BZ2_bzBuffToBuffDecompress.Table (initial ext caller) a
      (globalAddr Globals.all ext "BZ2_rNums") 512
      (fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) :=
  decoder_tables ext _ a (initial_crc ext caller) (initial_rnums ext caller) hout


end Bzip2.Bridge.Closed

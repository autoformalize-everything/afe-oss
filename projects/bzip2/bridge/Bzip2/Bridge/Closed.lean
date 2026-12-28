import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress
import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress
import fn.mainSimpleSort.Example
import fn.add_pair_to_block.CrcTable
import fn.BZ2_bzBuffToBuffDecompress.DefaultMalloc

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

/-- API arguments and caller memory, apart from the two tables supplied by
`initial_decoder_tables`. -/
structure DecoderInputs (m : Mem) (a : Fn.BZ2_bzBuffToBuffDecompress.Args) : Prop where
  dest_usable : Usable m a.dest
  dest_nonnull : a.dest ≠ .null
  source_usable : Usable m a.source
  source_nonnull : a.source ≠ .null
  dest : 0 < a.room.toNat → a.dest = .mem a.ob a.oo ∧
    Fn.BZ2_decompress.Reg m a.ob a.oo a.room.toNat
  source_size : a.input.size < 2 ^ 32
  source : 0 < a.input.size → a.source = .mem a.ib a.io ∧
    ∃ x, m[a.ib]? = some x ∧ x.live = true ∧ a.io + a.input.size ≤ x.bytes.size
  source_bytes : ∀ k < a.input.size,
    Fn.BZ2_decompress.At m a.ib (a.io + k) [.val (a.input.get! k).toBitVec]
  destLen : Fn.BZ2_decompress.Reg m a.lb a.lo 4
  destLen_aligned : a.lo % 4 = 0
  destLen_value : Fn.BZ2_decompress.At m a.lb a.lo (encode 32 a.room)
  source_apart : ∀ b k, Fn.BZ2_decompress.Bytes a.ib a.io a.input.size b k →
    ¬ Fn.BZ2_decompress.Bytes a.ob a.oo a.room.toNat b k
  destLen_apart : ∀ b k, Fn.BZ2_decompress.Bytes a.lb a.lo 4 b k →
    ¬ Fn.BZ2_decompress.Bytes a.ob a.oo a.room.toNat b k
  tables_apart : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11
  verbosity : a.verbosity = 0 ∨ a.verbosity = 1

theorem decoder_api (base : Env) (ext : String → Ptr) (caller : Array Obj)
    (hg : base.glob = globalAddr Globals.all ext)
    (n : Nat)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (h : DecoderInputs (initial ext caller) a) :
    Fn.BZ2_bzBuffToBuffDecompress.ApiPre (Library.link base n)
      (initial ext caller) a := by
  obtain ⟨crc, rnums⟩ := initial_decoder_tables ext caller a h.tables_apart
  exact { h with
    crc := by simpa only [Bzip2.Bridge.Linked.link_glob, hg] using crc
    rnums := by simpa only [Bzip2.Bridge.Linked.link_glob, hg] using rnums }

theorem decompress_closed (base : Env) (ext : String → Ptr) (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 61)
    (hstack : base.stackPlace = Placement.reuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.fresh base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 112)
    (args : DecoderInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 61) :
    ∃ (st : Fn.BZ2_bzBuffToBuffDecompress.Answer) (rv : BitVec 32) (m' : Mem),
      Bzip2.Oracle.Stream.Decompress.run a.small a.input
        [(a.input.size, a.room.toNat)] =
          [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" a.vals).run
        (initial ext caller) = .ok (.int 32 (Bits.ofBitVec rv), m') ∧
      Fn.BZ2_bzBuffToBuffDecompress.Post (initial ext caller) a st rv m' ∧
      (rv = 0 → ∃ level out rest,
        Bzip2.Spec.Format.readStream .upstream (Bzip2.Spec.Format.bits a.input.data.toList) =
          .ok ((level, out), rest) ∧ out.length ≤ a.room.toNat ∧
        Fn.BZ2_decompress.At m' a.lb a.lo
          (encode 32 (BitVec.ofNat 32 out.length)) ∧
        (out ≠ [] → Fn.BZ2_decompress.At m' a.ob a.oo
          (out.map fun x => .val x.toBitVec))) := by
  let E := Library.link base n
  have pos : 0 < n := by
    have := hn
    unfold Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound at this
    omega
  have hcalls : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase := by
    intro f as hf
    have e : E.call f = base.call f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact Bzip2.Bridge.Linked.call_link_succ base k f (by
        rcases hf with rfl | rfl <;> intro E depth args <;> rfl)
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using congrFun e as |>.trans (hlibc f as hf)
  have place : E.stackPlace = Placement.reuse E.addrBase := by
    simpa only [E, Bzip2.Bridge.Linked.link_stackPlace,
      Bzip2.Bridge.Linked.link_addrBase] using hstack
  have small : E.addrBase < 2 ^ 61 := by
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using hb
  have below : ∀ b o, (initial ext caller)[b]? = some o →
      E.addr (initial ext caller) b + o.bytes.size < 2 ^ 61 := by
    intro b o hm
    simpa only [E, Env.addr, Bzip2.Bridge.Linked.link_addrBase] using hroom b o hm
  have pre : Fn.BZ2_bzBuffToBuffDecompress.Pre E (initial ext caller) a :=
    ⟨decoder_api base ext caller hg n a args,
      Fn.BZ2_bzBuffToBuffDecompress.heap_default (Or.inl rfl) hcalls place small below⟩
  obtain ⟨st, rv, m', oracle, run, post⟩ :=
    (Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.linked_spec base print n hn).2
      (initial ext caller) a hs pre
  refine ⟨st, rv, m', oracle, run, post, fun zero => ?_⟩
  have fin := Fn.BZ2_bzBuffToBuffDecompress.returned_zero (post.value.symm.trans zero)
  rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at oracle
  have eq : (Fn.BZ2_bzBuffToBuffDecompress.call a.small a.input a.room.toNat).1 = st := by
    simp only [List.cons.injEq] at oracle
    exact oracle.2.1
  obtain ⟨level, rest, read⟩ :=
    Fn.BZ2_bzBuffToBuffDecompress.readStream_of_streamEnd a.small a.input a.room.toNat
      (by rw [eq]; exact fin)
  rw [eq] at read
  have len : st.produced.data.toList.length = st.produced.size := Array.length_toList
  refine ⟨level, _, rest, read, by rw [len]; exact post.fits,
    by rw [len]; exact post.length fin, fun ne => post.bytes fun z => ne ?_⟩
  rw [← len] at z
  exact List.eq_nil_of_length_eq_zero z


end Bzip2.Bridge.Closed

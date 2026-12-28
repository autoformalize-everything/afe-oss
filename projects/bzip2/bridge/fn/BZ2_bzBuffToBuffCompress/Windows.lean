import fn.BZ2_bzBuffToBuffCompress.Api
import fn.BZ2_bzBuffToBuffCompress.Number
import fn.BZ2_hbCreateDecodeTables.Mem

/-! The stores at bzlib.c:1277-1280 establish both windows while
preserving the freshly initialized compressor. -/
namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region write run_gep_field run_gep_base
  run_store_ptr_field run_store_int_field)
open BZ2_bzCompressInit (get?_write_ne get?_write_same field field_write_other field_write_ptr
  field_write_int field_obj encodePtr_length)
open BZ2_bzCompress (Ready)
open BZ2_compressBlock (windows Layout)
open handle_compress (Windows)

variable {E : Env} {m t : Mem} {a : Args}

def setup (t : Mem) (s : Address) (a : Args) : Mem :=
  let t := write t s 0 (encodePtr a.src)
  let t := write t s 24 (encodePtr a.dest)
  let t := write t s 8 (encode 32 a.n)
  write t s 32 (encode 32 (BitVec.ofNat 32 a.cap))

theorem Made.setup (h : Made E m t) (a : Args) :
    Made E m (BZ2_bzBuffToBuffCompress.setup t (base m.size) a) := by
  unfold BZ2_bzBuffToBuffCompress.setup
  dsimp only
  iterate 4 apply Made.write _ (le_refl _)
  exact h

theorem swap (bs : Array Byte) (d : Ptr) (n : BitVec 32) :
    writeBytes (writeBytes bs 24 (encodePtr d)) 8 (encode 32 n) =
    writeBytes (writeBytes bs 8 (encode 32 n)) 24 (encodePtr d) := by
  apply ext!
  · simp only [bsW.writeBytes_size]
  intro i hi
  simp only [bsW.writeBytes_size] at hi
  rw [bsW.writeBytes_get! _ _ _ _ (by rw [bsW.writeBytes_size]; exact hi),
    bsW.writeBytes_get! (writeBytes bs 8 (encode 32 n)) _ _ _
      (by rw [bsW.writeBytes_size]; exact hi),
    bsW.writeBytes_get! _ _ _ _ hi, bsW.writeBytes_get! _ _ _ _ hi]
  rw [bsW.encode32_length, encodePtr_length]
  split_ifs <;> first | rfl | omega

theorem setup_eq (a : Args) {o : Obj} (ho : t[m.size]? = some o) :
    setup t (base m.size) a =
      t.set! m.size (windows (a.layout m) o a.src a.n a.dest (BitVec.ofNat 32 a.cap)) := by
  apply Array.ext_getElem?
  intro i
  by_cases e : i = m.size
  · subst i
    rw [copy_input_until_stop.get?_set!_eq ho]
    simp only [setup, write, Nat.zero_add, Array.getElem?_modify, ↓reduceIte, ho,
      Option.map_some, windows, Args.layout, BZ2_bzCompressInit.layout, BZ2_bzCompressInit.owner,
      BZ2_hbCreateDecodeTables.writeBytes_append, encodePtr_length, swap]
  · have ne : (base m.size).block ≠ i := Ne.symm e
    simp only [setup, get?_write_ne ne, copy_input_until_stop.get?_set!_ne e]

theorem ready_region (h : Ready E (a.layout m) a.initial t) :
    Region t (base m.size) 80 := by
  obtain ⟨_, _, r⟩ := h.rep
  obtain ⟨o, e, f⟩ := r.others.stream
  exact ⟨rfl, o, e, f.room.live, f.room.writable, f.room.fits⟩

theorem setup_fields {s : Address} (hr : Region t s 80) (a : Args) :
    field (setup t s a) s 8 4 = some (encode 32 a.n) ∧
    field (setup t s a) s 32 4 = some (encode 32 (BitVec.ofNat 32 a.cap)) ∧
    field (setup t s a) s 0 8 = some (encodePtr a.src) ∧
    field (setup t s a) s 24 8 = some (encodePtr a.dest) := by
  have h1 := hr.after_write s 0 (encodePtr a.src)
  have h2 := h1.after_write s 24 (encodePtr a.dest)
  have h3 := h2.after_write s 8 (encode 32 a.n)
  unfold setup
  dsimp only
  refine ⟨?_, field_write_int h3 (by decide) _, ?_, ?_⟩
  · rw [field_write_other h3 (by decide) (by omega)]
    exact field_write_int h2 (by decide) _
  · rw [field_write_other h3 (by decide) (by omega), field_write_other h2 (by decide) (by omega),
      field_write_other h1 (by decide) (by omega)]
    exact field_write_ptr hr (by decide) _
  · rw [field_write_other h3 (by decide) (by omega),
      field_write_other h2 (by decide) (by rw [bsW.encode32_length]; omega)]
    exact field_write_ptr h1 (by decide) _

theorem compressor_pre (h : Api E m a) (made : Made E m t)
    (ready : Ready E (a.layout m) a.initial t) :
    BZ2_bzCompress.Hyps E (a.layout m) a.buf a.initial 2 a.input a.cap
      (setup t (base m.size) a) := by
  have hr := ready_region ready
  obtain ⟨x, hx, _⟩ := hr.2
  refine ⟨?_, ?_, Number.bound (wf := a.wf.toNat) h.level h.in_lt a.cap⟩
  · rw [setup_eq a hx]
    exact ready.windows hx _ _ _ _
  have old := (made.setup a).old
  have ilt (nz : 0 < a.input.size) : a.buf.inp.block < m.size := by
    obtain ⟨_, _, ho, _⟩ := h.inp nz
    exact bsW.lt_size_of_get? ho
  refine ⟨h.in_lt, h.out_lt, ?_, ?_, fun nz => a.not_own (ilt nz),
    fun nz e => absurd e (Nat.ne_of_lt (ilt nz)), ?_, fun nz => a.not_own (h.out_lt_size nz),
    fun nz e => absurd e (Nat.ne_of_lt (h.out_lt_size nz)), h.tables, h.apart⟩
  · obtain ⟨q1, q2, q3, q4⟩ := setup_fields hr a
    have region : Region (setup t (base m.size) a) (base m.size) 80 := by
      unfold setup
      dsimp only
      iterate 4 apply Region.after_write
      exact hr
    obtain ⟨_, o, e, _⟩ := region
    refine ⟨o, e, field_obj e q1, field_obj e q2, fun nz => ?_, fun nz => ?_⟩
    · rw [← (h.inp nz).1]
      exact field_obj e q3
    · rw [← (h.out nz).1]
      exact field_obj e q4
  · intro nz
    rw [old _ (ilt nz)]
    exact (h.inp nz).2
  · intro nz
    rw [old _ (h.out_lt_size nz)]
    exact (h.out nz).2

theorem Length.load {p : Address} {n : Nat} (h : Length t p n) :
    (Bridge.load 32 p.ptr 4).run t = .ok (BitVec.ofNat 32 n, t) := by
  obtain ⟨al, x, e, l, _, sz, val⟩ := h
  apply run_load e l (by omega) (by omega) (by omega)
  rw [Int.toNat_natCast, show 32 / 8 = 4 from rfl, val, bsW.decode_encode32]

theorem Length.keep {p : Address} {n : Nat} (h : Length m p n)
    (e : t[p.block]? = m[p.block]?) : Length t p n := by
  unfold Length
  rw [e]
  exact h

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

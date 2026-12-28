import fn.BZ2_bzBuffToBuffCompress.Windows
import fn.BZ2_bzBuffToBuffCompress.Open

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region write run_gep_field run_gep_base
  run_store_ptr_field run_store_int_field)
open BZ2_bzCompress (Ready code)
open BZ2_compressBlock (Grown EndFields)
open handle_compress (Moved)
open Bzip2.Oracle.Stream (Status)

def branch (len s : Ptr) (st : Status) : Label :=
  if st = .finishOk then .bb54 s else if st = .streamEnd then .bb48 len s
  else .bb56 s (code st)

variable {E : Env} {m t u : Mem} {a : Args}

theorem call_block (h : Api E m a) (made : Made E m t)
    (hr : Region t (base m.size) 80) (st : Status)
    (call : (E.call "BZ2_bzCompress" [.ptr (base m.size).ptr, .int 32 (Bits.ofBitVec 2)]).run
      (setup t (base m.size) a) = .ok (.int 32 (code st), u)) :
    (bb36 E a.dest a.len.ptr a.src a.n (base m.size).ptr).run t =
      .ok (.jump (branch a.len.ptr (base m.size).ptr st), u) := by
  let s := base m.size
  have h1 := hr.after_write s 0 (encodePtr a.src)
  have h2 := h1.after_write s 24 (encodePtr a.dest)
  have h3 := h2.after_write s 8 (encode 32 a.n)
  have ld := (h.length.keep
    (((made.write (s := s) (le_refl _) 0 (encodePtr a.src)).write
      (s := s) (le_refl _) 24 (encodePtr a.dest) |>.write (s := s) (le_refl _) 8 (encode 32 a.n)
      ).old _ h.len_lt)).load
  have first : (storePtr a.src s.ptr 8).run t = .ok ((), write t s 0 (encodePtr a.src)) :=
    run_store_ptr_field hr (i := 0) (by decide) (by decide) _
  unfold setup at call
  dsimp only [s] at first h1 h2 h3 ld
  simp only [bb36, run_bind, run_gep_base hr, first,
    run_gep_field h1 (i := 24) (by decide),
    run_store_ptr_field h1 (i := 24) (by decide) (by decide),
    run_gep_field h2 (i := 8) (by decide), run_store_int_field h2 (i := 8) (align := 8)
      (w := 32) (by decide) (by simp),
    ld, run_gep_field h3 (i := 32) (by decide), run_store_int_field h3 (i := 32)
      (align := 8) (w := 32) (by decide) (by simp), Int.reduceToNat, call, Val.run_asInt,
    BZ2_bzCompress.code, Bits.run_switch]
  cases st <;> rfl

/-- Facts at the switch after the FINISH call. -/
structure Done (E : Env) (m : Mem) (a : Args) (t u : Mem) : Prop where
  made : Made E m t
  size : t.size = m.size + 5
  moved : Moved (a.layout m) a.buf a.input a.cap a.answer.consumed a.answer.produced t u
  grown : Grown t u
  fields : EndFields (a.layout m) u

theorem compress_call (h : Api E m a) (hs : StackRoom E m 5408)
    (hi : BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (hc : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    {o : BZ2_bzCompressInit.Outcome} (ha : Allocated E m a.level o)
    (fits : ∀ u, Grown o.ftab.memory u → E.stackPlace u 256 + 256 < 2^64) :
    ∃ t u, Done E m a t u ∧ ∀ fuel,
      (Step.run (step E) (fuel + 3) (.bb a.dest a.len.ptr a.src a.n a.level a.v a.wf)).run m =
      (Step.run (step E) fuel (branch a.len.ptr (base m.size).ptr a.answer.status)).run u := by
  have op := (init_call h hs hi ha).2
  have ready := initial_ready h ha op fits
  have g := opened_shape m o a.v a.initial
  have made := ha.made.change g (fun _ _ => opened_other (by omega) (by omega) _ _ _)
  have pre := compressor_pre h made ready
  obtain ⟨r, rfl, u, call, post⟩ := hc.2 _ _ _ _ _ _ { live := 4 } _ ((made.setup a).room hs) pre
  have z : (setup (opened m o a.v a.initial) (base m.size) a).size = m.size + 5 := by
    simp only [setup, BZ2_bzCompressInit.size_write, g.1, ha.size]
  have fields : EndFields (a.layout m) u := by
    obtain ⟨present, state, back, arr1, arr2, ftab, free, ctx, clear⟩ := post.teardown
    exact ⟨present, state, back, arr1, arr2, ftab, free, ctx, clear⟩
  refine ⟨_, u, ⟨made.setup a, z, post.post.moved, post.post.grown, fields⟩, fun fuel => ?_⟩
  rw [init_run h hs hi ha (fuel + 1), run_step_succ]
  have b := call_block h made (ready_region ready) a.answer.status (u := u) call
  simp only [step, b]

theorem Done.len (d : Done E m a t u) (h : Api E m a) : Length u a.len a.cap := by
  obtain ⟨al, o, e, live, w, z, val⟩ := h.length
  have lt := h.len_lt
  have e0 := (d.made.old _ lt).trans e
  obtain ⟨bytes, e', sz⟩ := d.moved.shape _ _ e0
  refine ⟨al, _, e', live, w, by dsimp only; omega, ?_⟩
  rw [← val]
  refine bsW.readBytes_congr _ _ _ _ (by dsimp only; omega) z ?_
  intro i hi
  refine d.moved.other _ _ _ (a.not_own lt) e0 e' _ (fun g => Nat.ne_of_lt lt g.1) ?_
  rintro ⟨eq, lo, high⟩
  have le := d.moved.out_le
  have := h.len_out (by omega) eq
  omega

theorem Done.avail (d : Done E m a t u) :
    (gep (base m.size).ptr [32]).run u = .ok (.mem m.size 32, u) ∧
    (load 32 (.mem m.size 32) 8).run u =
      .ok (BitVec.ofNat 32 (a.cap - a.answer.produced.size), u) := by
  obtain ⟨x, hx, slot, _⟩ := d.fields.clear
  change u[m.size]? = some x at hx
  have sz : 48 + 8 ≤ x.bytes.size := slot.fits
  have e := Array.getElem?_eq_getElem (show m.size < t.size by rw [d.size]; omega)
  have value : readBytes x.bytes 32 4 = _ := (d.moved.fields _ x e hx).2.1
  constructor
  · change (gep (.mem m.size 0) [32]).run u = _
    rw [run_gep hx slot.live (by simp [inbounds]; omega)]
    rfl
  · apply run_load hx slot.live (by decide) (by omega) (by decide)
    change decode 32 (readBytes x.bytes 32 4) = _
    rw [value, bsW.decode_encode32]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

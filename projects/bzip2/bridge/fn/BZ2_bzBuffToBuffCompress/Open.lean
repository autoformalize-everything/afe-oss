import fn.BZ2_bzBuffToBuffCompress.Api
import Bzip2.Proofs.Huffman.Loops

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzCompressInit
open BZ2_bzBuffToBuffDecompress (nullCallbacks stream cleared stack_stream_region stack_stream_pre)
open BZ2_bzDecompressInit (Address Region write run_gep_field run_store_ptr_field)
open BZ2_compressBlock (Grown)

variable {E : Env} {m : Mem} {a : Args} {o : Outcome}

theorem normalized (a : Args) :
    firstState a.level (chosen a.wf) = a.initial := by
  by_cases eq : a.wf = 0
  · unfold Args.initial
    rw [eq]
    rfl
  · simp only [chosen, beq_iff_eq, eq, ↓reduceIte]
    rfl

theorem Api.normal (h : Api E m a) : badParams a.level (chosen a.wf) = false := by
  by_cases eq : a.wf = 0
  · have p := h.params
    rw [eq] at p
    rw [eq]
    exact p
  · simp only [chosen, beq_iff_eq, eq, ↓reduceIte]
    exact h.params

theorem init_call (h : Api E m a) (hs : StackRoom E m 5408)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (ha : Allocated E m a.level o) :
    (E.call "BZ2_bzCompressInit" (callArgs (base m.size).ptr a.level a.v (chosen a.wf))).run
        (before E m) = .ok (.int 32 0, opened m o a.v a.initial) ∧
    Opened E.glob (a.layout m) a.initial (opened m o a.v a.initial) ⟨[], none⟩
      (o.ledger ⟨[], none⟩) := by
  have room : StackRoom E (before E m) 0 := by
    have := (made_before E m).room hs
    unfold StackRoom at *
    omega
  have full : o.complete = true := by
    simp [Outcome.complete, ha.one.target, ha.two.target, ha.tab.target]
  have c := hi.2 _ _ _ a.v _ _ _ _ room h.normal (stack_stream_pre E m) ha.calls
    (fun _ _ e => absurd e (by simp [full]))
  rw [answer_ok ⟨by simp [ha.state.target], full⟩, normalized] at c
  obtain ⟨ret, _, op, _⟩ := c
  obtain ⟨d, p, q, r, ed, ep, eq, er, op⟩ := op a.initial rfl
  obtain rfl := Option.some.inj (ed.symm.trans ha.state.target)
  obtain rfl := Option.some.inj (ep.symm.trans ha.one.target)
  obtain rfl := Option.some.inj (eq.symm.trans ha.two.target)
  obtain rfl := Option.some.inj (er.symm.trans ha.tab.target)
  obtain ⟨ot, ht⟩ := h.crc
  have lt := bsW.lt_size_of_get? ht.obj
  have ap : BZ2_compressBlock.Apart (a.layout m) := by
    constructor
    · change m.size + 3 ≠ m.size + 1
      omega
    · intro i mem
      simp only [Args.layout, layout, owner, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
    · simp only [Args.layout, layout, owner, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_or, and_true, not_false_eq_true]
      omega
  have ready := op a.crc ap ⟨ot, table_same ht ((ha.made.old _ lt).trans ht.obj)⟩
  rw [mem_some ha.state.target] at ret ready
  exact ⟨ret, ready⟩

theorem init_run (h : Api E m a) (hs : StackRoom E m 5408)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (ha : Allocated E m a.level o) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb a.dest a.len.ptr a.src a.n a.level a.v a.wf)).run m =
      (Step.run (step E) fuel (.bb36 a.dest a.len.ptr a.src a.n (base m.size).ptr)).run
        (opened m o a.v a.initial) := by
  obtain ⟨_, _, e, l, _⟩ := h.length
  rw [check E m a.dest a.len.ptr a.src a.n a.level a.v a.wf hs h.dest (usable_mem e l) h.src
      (fuel + 1),
    h.valid, ite_eq_right (by decide), run_step_succ]
  let s := base m.size
  simp only [step]
  have ptr : Ptr.mem m.size 0 = s.ptr := rfl
  rw [ptr]
  have hr : Region (m.push (stream E m)) s 80 := stack_stream_region E m
  have h1 := hr.after_write s 56 (encodePtr .null)
  have h2 := h1.after_write s 64 (encodePtr .null)
  have call := (init_call h hs hi ha).1
  unfold callArgs chosen before cleared at call
  simp only [bb26, run_bind, bits_simp, Bits.run_select,
    run_gep_field hr (i := 56) (by decide),
    run_store_ptr_field hr (i := 56) (by decide) (by decide),
    run_gep_field h1 (i := 64) (by decide),
    run_store_ptr_field h1 (i := 64) (by decide) (by decide),
    run_gep_field h2 (i := 72) (by decide),
    run_store_ptr_field h2 (i := 72) (by decide) (by decide),
    Int.reduceToNat, call, Val.run_asInt, s]
  rfl

theorem initial_ready (h : Api E m a) (ha : Allocated E m a.level o)
    (op : Opened E.glob (a.layout m) a.initial (opened m o a.v a.initial) ⟨[], none⟩
      (o.ledger ⟨[], none⟩))
    (fits : ∀ u, Grown o.ftab.memory u → E.stackPlace u 256 + 256 < 2^64) :
    BZ2_bzCompress.Ready E (a.layout m) a.initial (opened m o a.v a.initial) := by
  refine ⟨op.rep, op.inv, fun _ => ?_, rfl, rfl, rfl, rfl, h.quiet, ?_, ?_,
    fun u g => fits u ((opened_shape ..).grown.trans g)⟩
  · change 0 < 100000 * a.level.toNat - 19
    have := h.level
    omega
  · intro x hx i
    change (opened m o a.v a.initial)[(tabAt m).block]? = some x at hx
    obtain ⟨addr, e⟩ := ha.tab.obj
    rw [opened_other (by dsimp only; omega) (by dsimp only; omega), e] at hx
    cases hx
    simp only [heapObj, Bzip2.Proofs.Huffman.Loops.getElem!_replicate]
    split <;> exact fun h => by cases h
  · obtain ⟨b, x, g, e, l, z, data⟩ := h.incs
    have lt := bsW.lt_size_of_get? e
    refine ⟨b, x, g, ?_, l, z, data, a.not_own lt, Nat.ne_of_gt lt⟩
    rw [opened_other (by omega) (by omega), ha.made.old _ lt, e]

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

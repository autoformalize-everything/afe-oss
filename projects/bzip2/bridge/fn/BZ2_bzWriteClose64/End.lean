import fn.BZ2_bzWriteClose64.Blocks
import fn.default_bzfree.Spec

/-! # Teardown (bzlib.c:1084-1085)

The stream is embedded in the fifth block to be freed. Its callback fields are
available through the four releases inside BZ2_bzCompressEnd (bzlib.c:476-481).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Handle Writer)
open BZ2_compressBlock (Layout)
open BZ2_bzCompressEnd (Address Allocator AllocatorState ReadsPtr FreeSpec ClosePre TeardownSpec)
open BZ2_bzWriteOpen (WriteRep HeapBlock blocks objects kill_eq gep_handle)
open BZ2_bzCompressInit (kill kill_ne)

/-- The free clause of the heap contract. -/
def Free (E : Env) : Prop :=
  ∀ (m : Mem) (b : Nat) (o : Obj), m[b]? = some o → o.kind = .heap → o.live = true →
    (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { o with live := false })

/-- The blocks still owned, and the allocator callback installed on the stream. -/
structure Held (E : Env) (s : Address) (st : AllocatorState) : Prop where
  base : ∀ p ∈ st.owned, p.offset = 0
  live : ∀ p ∈ st.owned, HeapBlock st.memory p.block
  nodup : st.owned.Nodup
  apart : ∀ p ∈ st.owned, p.block ≠ s.block
  room : StackRoom E st.memory 0
  free : st.owned ≠ [] → ReadsPtr st.memory s 64 (.fn "default_bzfree")
  context : st.owned ≠ [] → ReadsPtr st.memory s 72 .null

def allocator (E : Env) (s : Address) : Allocator := ⟨kill, Held E s⟩

variable {E : Env} {s p : Address} {st : AllocatorState} {m : Mem} {L : Layout}

theorem Held.release (h : Held E s st) (hp : p ∈ st.owned) :
    Held E s ((allocator E s).release st (some p)) := by
  have sub : ∀ q ∈ st.owned.erase p, q ∈ st.owned ∧ p.block ≠ q.block := by
    intro q hq
    have ⟨ne, mem⟩ := h.nodup.mem_erase_iff.mp hq
    refine ⟨mem, fun e => ne ?_⟩
    have o1 := h.base q mem
    have o2 := h.base p hp
    cases p; cases q
    simp_all
  have keep := kill_ne (m := st.memory) (p := p) (h.apart p hp)
  have hn : st.owned ≠ [] := by intro e; rw [e] at hp; cases hp
  obtain ⟨x, hx, fx⟩ := h.free hn
  obtain ⟨y, hy, fy⟩ := h.context hn
  refine ⟨fun q hq => h.base q (sub q hq).1, ?_, h.nodup.erase p,
    fun q hq => h.apart q (sub q hq).1, ?_, fun _ => ⟨x, keep.trans hx, fx⟩,
    fun _ => ⟨y, keep.trans hy, fy⟩⟩
  · intro q hq
    change HeapBlock (kill p st.memory) q.block
    unfold HeapBlock
    rw [kill_ne (sub q hq).2]
    exact h.live q (sub q hq).1
  · exact BZ2_bzCompressInit.room_kill (p := ⟨p.block, p.offset⟩) h.room
      ⟨h.base p hp, h.live p hp⟩

theorem Held.callback (hf : Free E) (df : default_bzfree.Spec E (E.call "default_bzfree"))
    {d : BZ2_bzCompressEnd.Layout} (hp : p ∈ st.owned) :
    FreeSpec E d (allocator E d.stream) st p := by
  refine ⟨hp, fun h => Held.release h hp, fun h => ?_⟩
  change Held E d.stream st at h
  have hn : st.owned ≠ [] := by intro e; rw [e] at hp; cases hp
  refine ⟨"default_bzfree", .null, Or.inl rfl, h.free hn, h.context hn, ?_⟩
  obtain ⟨o, ho, hk, hl⟩ := h.live p hp
  have e : p.ptr = .mem p.block 0 := by unfold Address.ptr; rw [h.base p hp]; rfl
  have us : Usable st.memory p.ptr := usable_mem ho hl
  rw [run_callExt]
  · refine df.2 .null _ _ _ h.room (by rw [e]; simp) us ?_
    unfold default_bzfree.Free
    rw [e, hf _ _ _ ho hk hl, ← kill_eq ho]
    rfl
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact usable_null st.memory
    · exact us

theorem Held.clear {d : BZ2_bzCompressEnd.Layout} (h : Held E d.stream st)
    (empty : st.owned = []) :
    Held E d.stream { st with memory := d.clearState st.memory } := by
  refine ⟨by simp [empty], by simp [empty], by simp [empty], by simp [empty], ?_,
    fun ne => absurd empty ne, fun ne => absurd empty ne⟩
  exact h.room.of_same (BZ2_bzWrite.write_same st.memory
    ⟨d.stream.block, d.stream.offset⟩ 48 (encodePtr .null))

def owned (L : Layout) (m : Mem) : AllocatorState :=
  ⟨m, [L.arr1, L.arr2, L.ftab, L.state], none⟩

def freed (L : Layout) (m : Mem) : Mem :=
  kill L.state (kill L.ftab (kill L.arr2 (kill L.arr1 m)))

def closed (L : Layout) (m : Mem) : Mem :=
  kill ⟨L.stream.block, 0⟩ (L.teardown.clearState (freed L m))

variable {Lb : Lib} {f : Ptr} {h : Handle} {w : Writer}

theorem teardown (r : WriteRep E Lb L f h w m) (room : StackRoom E m 0) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree")) :
    TeardownSpec E L.teardown (allocator E L.stream) (owned L m) := by
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  have held : Held E L.stream (owned L m) := by
    refine ⟨?_, ?_, ?_, ?_, room, ?_, ?_⟩
    · intro p hp
      exact r.bases p (by simp [owned] at hp; simp; tauto)
    · intro p hp
      apply r.heap
      simp only [owned, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [blocks]
    · simp only [owned, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      have ne {a b : Address} (h : a.block ≠ b.block) : a ≠ b :=
        fun e => h (congrArg Address.block e)
      repeat' first | apply And.intro | apply ne
      all_goals tauto
    · intro p hp
      simp only [owned, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact Ne.symm (by tauto)
    · intro _; rw [← r.free]; exact r.endFields.free
    · intro _; rw [← r.opaquePtr]; exact r.endFields.context
  refine ⟨held, held.nodup, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain rfl : L.arr1 = p := Option.some.inj hp
    exact Held.callback hf df (by simp [owned])
  · intro p hp
    obtain rfl : L.arr2 = p := Option.some.inj hp
    apply Held.callback hf df
    simp [BZ2_bzCompressEnd.Layout.afterArr1, Layout.teardown, Allocator.release, owned]
  · intro p hp
    obtain rfl : L.ftab = p := Option.some.inj hp
    apply Held.callback hf df
    simp [BZ2_bzCompressEnd.Layout.afterArr2, BZ2_bzCompressEnd.Layout.afterArr1,
      Layout.teardown, Allocator.release, owned]
  · apply Held.callback hf df
    simp [BZ2_bzCompressEnd.Layout.afterFtab, BZ2_bzCompressEnd.Layout.afterArr2,
      BZ2_bzCompressEnd.Layout.afterArr1, Layout.teardown, Allocator.release, owned]
  · intro last
    apply Held.clear (d := L.teardown) last
    simp [BZ2_bzCompressEnd.Layout.afterFrees, BZ2_bzCompressEnd.Layout.afterFtab,
      BZ2_bzCompressEnd.Layout.afterArr2, BZ2_bzCompressEnd.Layout.afterArr1, Layout.teardown,
      Allocator.release, owned]

theorem close_pre (r : WriteRep E Lb L f h w m) :
    ClosePre L.teardown (allocator E L.stream) (owned L m) := by
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  obtain ⟨-, state, back, arr1, arr2, ftab, -, -, clear⟩ := r.endFields
  refine ⟨state, back, arr1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨o, ho, slot⟩ := arr2
    exact ⟨o, (kill_ne (p := L.arr1) (Ne.symm hd.2.2.1.1)).trans ho, slot⟩
  · obtain ⟨o, ho, slot⟩ := ftab
    refine ⟨o, ?_, slot⟩
    change (kill L.arr2 (kill L.arr1 m))[L.state.block]? = _
    rw [kill_ne (Ne.symm hd.2.2.1.2.1), kill_ne (Ne.symm hd.2.2.1.1)]
    exact ho
  · obtain ⟨o, ho, slot⟩ := state
    refine ⟨o, ?_, slot⟩
    change (kill L.ftab (kill L.arr2 (kill L.arr1 m)))[L.stream.block]? = _
    rw [kill_ne (Ne.symm hd.2.1.2.2.2), kill_ne (Ne.symm hd.2.1.2.2.1),
      kill_ne (Ne.symm hd.2.1.2.1)]
    exact ho
  · obtain ⟨o, ho, slot⟩ := clear
    refine ⟨o, ?_, slot⟩
    change (freed L m)[L.stream.block]? = _
    rw [freed, kill_ne (Ne.symm hd.2.1.1), kill_ne (Ne.symm hd.2.1.2.2.2),
      kill_ne (Ne.symm hd.2.1.2.2.1), kill_ne (Ne.symm hd.2.1.2.1), ho]

theorem end_block {b : Nat} {u v : Mem} (r : BZ2_bzDecompressInit.Region m ⟨b, 0⟩ 5104)
    (call : (E.call "BZ2_bzCompressEnd" [.ptr (.mem b 5016)]).run m = .ok (.int 32 0, u))
    (fr : (callExt E "free" [.ptr (.mem b 0)]).run u = .ok (.void, v)) :
    Goes E 1 (.bb174 (.mem b 0)) m .bb178 v := by
  refine Goes.one ?_
  simp only [step, bb174]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, run_bind, call]
  simp only [run_bind, Val.run_asInt, fr, run_pure]

theorem closed_memory (E : Env) (L : Layout) (m : Mem) :
    (L.teardown.closedState (allocator E L.stream) (owned L m)).memory =
      L.teardown.clearState (freed L m) := by
  simp [BZ2_bzCompressEnd.Layout.closedState, BZ2_bzCompressEnd.Layout.afterFrees,
    BZ2_bzCompressEnd.Layout.afterFtab, BZ2_bzCompressEnd.Layout.afterArr2,
    BZ2_bzCompressEnd.Layout.afterArr1, Layout.teardown, Allocator.release, owned, allocator, freed]

/-- The four frees and the null store in the stream, then the final free of the
handle. No callee body is unfolded. -/
theorem release (r : WriteRep E Lb L f h w m) (room : StackRoom E m 0) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd")) :
    Goes E 1 (.bb174 (.mem L.stream.block 0)) m .bb178 (closed L m) := by
  have call := (he.2 _ _ _ (show StackRoom E (owned L m).memory 0 from room)
    (close_pre r) (teardown r room hf df)).1
  have ptr : L.teardown.arg = .mem L.stream.block 5016 := by
    change Ptr.mem L.stream.block L.stream.offset = _
    rw [r.offset]; rfl
  rw [ptr, closed_memory] at call
  have hd := r.distinct
  simp only [objects, blocks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hd
  obtain ⟨o, ho, hk, hl⟩ := r.heap _ (BZ2_bzWrite.stream_mem L)
  let u := L.teardown.clearState (freed L m)
  change (E.call "BZ2_bzCompressEnd" [.ptr (.mem L.stream.block 5016)]).run m =
    .ok (.int 32 0, u) at call
  have hu : HeapBlock u L.stream.block := by
    unfold HeapBlock u BZ2_bzCompressEnd.Layout.clearState
    simp only [Layout.teardown, Array.getElem?_modify, ↓reduceIte, freed,
      kill_ne (Ne.symm hd.2.1.1), kill_ne (Ne.symm hd.2.1.2.2.2),
      kill_ne (Ne.symm hd.2.1.2.2.1), kill_ne (Ne.symm hd.2.1.2.1), ho, Option.map_some]
    exact ⟨_, rfl, hk, hl⟩
  obtain ⟨o', ho', hk', hl'⟩ := hu
  have fr : (callExt E "free" [.ptr (.mem L.stream.block 0)]).run u =
      .ok (.void, closed L m) := by
    rw [run_callExt, hf _ _ _ ho' hk' hl', ← kill_eq ho']
    · rfl
    · intro v hv
      rw [List.mem_singleton.mp hv]
      exact usable_mem (o := 0) ho' hl'
  exact end_block r.fields.region call fr

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

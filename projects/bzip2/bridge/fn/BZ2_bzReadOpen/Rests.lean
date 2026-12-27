import fn.BZ2_bzReadOpen.Init

/-!
# A new read handle rests on its own two objects

`Built.congr`: what `BZ2_bzReadOpen` has built (`Built`, `Wrote`) holds in every memory with the
same `bzFile` and `DState`, whatever became of the other objects. `ReadAt.frame` says so for
changes that keep every object alive; a caller whose own stack objects end (`bzopen_or_bzdopen`)
needs it without that.

The new decompressor state is `handle_initialized`'s in any memory that already holds the
initializer's stores, since storing the same bytes again changes nothing (`putList_same`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg putList AllocatorFields)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address initialState)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (HeapObject)

theorem at_congr {m m' : Mem} {b o : Nat} {bs : List Byte} (h : At m b o bs)
    (e : m'[b]? = m[b]?) : At m' b o bs := by
  obtain ⟨x, hx, r⟩ := h
  exact ⟨x, e.trans hx, r⟩

/-- Storing the bytes that are there changes nothing. -/
theorem putBytes_same {m : Mem} {b o : Nat} {bs : List Byte} (h : At m b o bs) :
    putBytes m b o bs = m := by
  obtain ⟨x, hx, hs, he⟩ := h
  have hb : writeBytes x.bytes o bs = x.bytes := by
    refine Array.ext_getElem? fun i => ?_
    rw [Stdio.getElem?_writeBytes _ _ _ _ hs]
    by_cases c : o ≤ i ∧ i < o + bs.length
    · rw [ite_pos c, ← he (i - o) (by omega), show o + (i - o) = i by omega]
    · rw [ite_neg c]
  refine Array.ext_getElem? fun i => ?_
  unfold putBytes
  rw [Array.getElem?_mapIdx]
  by_cases c : i = b
  · subst c
    simp only [hx, Option.map_some, ↓reduceIte, hb]
  · simp only [c, ↓reduceIte, Option.map_id']

theorem putList_same (l : List (Nat × Nat × List Byte)) {m : Mem}
    (h : ∀ p ∈ l, At m p.1 p.2.1 p.2.2) : putList l m = m := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show putList l (putBytes m p.1 p.2.1 p.2.2) = m
    rw [putBytes_same (h p (List.mem_cons_self ..))]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **A new handle is there wherever its `bzFile` and its `DState` are.** -/
theorem Built.congr {hb db n : Nat} {f : Ptr} {v : BitVec 32} {small : Bool} {u : ByteArray}
    {m m' : Mem} (h : Built hb db f v small n u m) (w : Wrote hb db v small m) (ne : db ≠ hb)
    (eh : m'[hb]? = m[hb]?) (ed : m'[db]? = m[db]?) : Built hb db f v small n u m' := by
  obtain ⟨o, ho, r⟩ := h.object
  obtain ⟨z, od, hd, dl, dw, dk, ds⟩ := h.state
  have rs : BZ2_bzDecompressInit.Region m' (strm hb) 80 := by
    obtain ⟨hl, hw, _, hs⟩ := r
    exact ⟨show 5016 % 8 = 0 by decide, o, eh.trans ho, hl, hw, by
      rw [hs]; exact Nat.le_of_ble_eq_true rfl⟩
  have rd : BZ2_bzDecompressInit.Region m' ⟨db, 0⟩ 64144 :=
    ⟨rfl, od, ed.trans hd, dl, dw, by rw [Nat.zero_add]; exact ds⟩
  have stores : ∀ p ∈ BZ2_decompress.initWrites (strm hb) ⟨db, 0⟩ v small,
      At m' p.1 p.2.1 p.2.2 := by
    intro p hp
    refine at_congr (w.2 p hp) ?_
    have : p.1 = hb ∨ p.1 = db := by
      simp only [BZ2_decompress.initWrites, List.mem_cons, List.not_mem_nil, or_false, strm] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp
    rcases this with e | e <;> rw [e] <;> assumption
  have fields : AllocatorFields (layout hb db) m' := by
    have e1 : (layout hb db).s + 56 = 5072 := rfl
    have e2 : (layout hb db).s + 72 = 5088 := rfl
    exact ⟨by rw [e1]; exact at_congr w.1 eh, by rw [e2]; exact at_congr h.opaque_ eh,
      usable_null _⟩
  have stream := BZ2_bzDecompress.handle_initialized m' (strm hb) ⟨db, 0⟩ v small rs rd
    (Or.inl (Ne.symm ne)) (layout hb db) rfl rfl rfl rfl rfl fields (fun _ => False.elim)
    (fun _ => False.elim)
  rw [BZ2_decompress.initialized_eq, putList_same _ stores] at stream
  exact
    { object := ⟨o, eh.trans ho, r⟩
      handle := at_congr h.handle eh
      bufN := at_congr h.bufN eh
      writing := at_congr h.writing eh
      nextIn := at_congr h.nextIn eh
      availIn := at_congr h.availIn eh
      bzfree := at_congr h.bzfree eh
      opaque_ := at_congr h.opaque_ eh
      lastErr := at_congr h.lastErr eh
      initialised := at_congr h.initialised eh
      bytes := fun j hj => at_congr (h.bytes j hj) eh
      state := ⟨z, od, ed.trans hd, dl, dw, dk, ds⟩
      stream := stream }

end Bzip2.Bridge.Fn.BZ2_bzReadOpen

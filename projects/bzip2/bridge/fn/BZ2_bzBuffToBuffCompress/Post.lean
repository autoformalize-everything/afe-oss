import fn.BZ2_bzBuffToBuffCompress.Suffix

/-! Observable effects of the wrapper on the caller and on newly allocated objects. -/
namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzBuffToBuffDecompress (freed freed_get freed_other same_write stream)
open BZ2_bzCompressInit (get?_write_ne get?_write_same)
open BZ2_bzCompressEnd (Layout)

abbrev Report := Bzip2.Oracle.Stream.Step

def Output (a : Args) (out : ByteArray) (b i : Nat) : Prop :=
  b = a.buf.out.block ∧ a.buf.out.offset ≤ i ∧ i < a.buf.out.offset + out.size

def LenWrite (a : Args) (r : Report) (b i : Nat) : Prop :=
  r.status = .streamEnd ∧ b = a.len.block ∧ a.len.offset ≤ i ∧ i < a.len.offset + 4

structure Post (m : Mem) (a : Args) (r : Report) (v : Mem) : Prop where
  fits : r.produced.size ≤ a.cap
  bytes : ∀ i < r.produced.size, ∃ x, v[a.buf.out.block]? = some x ∧
    x.bytes[a.buf.out.offset + i]? = some (.val r.produced.data.toList[i]!.toBitVec)
  length : Length v a.len (if r.status = .streamEnd then r.produced.size else a.cap)
  frame : ∀ b x, m[b]? = some x → ∃ bs, v[b]? = some { x with bytes := bs } ∧
    bs.size = x.bytes.size ∧ ∀ i < bs.size, ¬Output a r.produced b i →
      ¬LenWrite a r b i → bs[i]! = x.bytes[i]!
  stack : Mem.Same m v
  freed : ∀ b, m.size < b → b < m.size + 5 → ∃ x, v[b]? = some x ∧
    x.kind = .heap ∧ x.live = false
  clean : ∀ b x, m.size ≤ b → v[b]? = some x → x.live = false

variable {E : Env} {m t u : Mem} {a : Args}

theorem after_old {b : Nat} (hb : b < m.size) (a : Args) (u : Mem) :
    (after m a u)[b]? = (finalLen a u)[b]? := by
  unfold after killStack closed Layout.clearState
  have ne : (ending m).stream.block ≠ b := Nat.ne_of_gt hb
  rw [Array.getElem?_mapIdx, Array.getElem?_modify, ite_eq_right ne]
  unfold released
  rw [freed_other (by omega), freed_other (by omega), freed_other (by omega),
    freed_other (by omega)]
  simp [Nat.not_le.mpr hb]

theorem Done.caller (d : Done E m a t u) {b : Nat} {x : Obj} (e : m[b]? = some x) :
    ∃ bs : Array Byte, u[b]? = some { x with bytes := bs } ∧ bs.size = x.bytes.size ∧
      ∀ i, ¬ Output a a.answer.produced b i → bs[i]! = x.bytes[i]! := by
  have lt := bsW.lt_size_of_get? e
  have e0 := (d.made.old _ lt).trans e
  obtain ⟨bs, eq, sz⟩ := d.moved.shape _ _ e0
  exact ⟨bs, eq, sz, fun i => d.moved.other _ _ _ (a.not_own lt) e0 eq i
    (fun g => Nat.ne_of_lt lt g.1)⟩

theorem finalLen_effect {b : Nat} {x : Obj} (e : u[b]? = some x) (a : Args) :
    ∃ bs : Array Byte, (finalLen a u)[b]? = some { x with bytes := bs } ∧
      bs.size = x.bytes.size ∧ ∀ i < bs.size, ¬LenWrite a a.answer b i → bs[i]! = x.bytes[i]! := by
  unfold finalLen
  split
  · rename_i ok
    by_cases eq : b = a.len.block
    · subst b
      refine ⟨_, get?_write_same e _ _, bsW.writeBytes_size .., ?_⟩
      intro i hi ne
      rw [bsW.writeBytes_size] at hi
      rw [bsW.writeBytes_get! _ _ _ _ hi, bsW.encode32_length, Nat.add_zero,
        ite_eq_right (fun g => ne ⟨ok, rfl, g⟩)]
    · exact ⟨_, (get?_write_ne (Ne.symm eq) _ _).trans e, rfl, fun _ _ _ => rfl⟩
  · exact ⟨_, e, rfl, fun _ _ _ => rfl⟩

theorem Done.length (d : Done E m a t u) (h : Api E m a) :
    Length (after m a u) a.len (if a.answer.status = .streamEnd then a.answer.produced.size
      else a.cap) := by
  apply Length.keep _ (after_old h.len_lt a u)
  unfold finalLen
  by_cases ok : a.answer.status = .streamEnd
  · rw [ite_eq_left ok, ite_eq_left ok]
    obtain ⟨al, x, e, l, w, sz, _⟩ := d.len h
    refine ⟨al, _, get?_write_same e _ _, l, w,
      by dsimp only; rw [bsW.writeBytes_size]; exact sz, ?_⟩
    dsimp only
    rw [(bsW.readBytes_four_eq _ _ _ (by rw [bsW.writeBytes_size]; exact sz))]
    intro i hi
    rw [bsW.writeBytes_get! _ _ _ _ (by omega), bsW.encode32_length, ite_eq_left (by omega),
      Nat.add_zero, Nat.add_sub_cancel_left, bsW.encode32_get! _ _ hi]
  · rw [ite_eq_right ok, ite_eq_right ok]
    exact d.len h

theorem after_new (h : Api E m a) (u : Mem) {b : Nat} (hb : m.size < b) :
    (after m a u)[b]? = (u[b]?).map fun x =>
      if b < m.size + 5 ∨ x.kind = .stack then { x with live := false } else x := by
  have ne : (ending m).stream.block ≠ b := Nat.ne_of_lt hb
  unfold after killStack closed Layout.clearState
  rw [Array.getElem?_mapIdx, Array.getElem?_modify, ite_eq_right ne]
  unfold released
  by_cases lt : b < m.size + 5
  · have cases : b = m.size + 1 ∨ b = m.size + 2 ∨ b = m.size + 3 ∨ b = m.size + 4 := by omega
    simp only [lt, true_or, ↓reduceIte, freed_get, finalLen_kept h u _ hb.le]
    cases u[b]? <;> rcases cases with rfl | rfl | rfl | rfl <;>
      simp
  · rw [freed_other (by omega), freed_other (by omega), freed_other (by omega),
      freed_other (by omega), finalLen_kept h u _ hb.le]
    simp only [hb.le, true_and, lt, false_or]

theorem after_stream (d : Done E m a t u) (h : Api E m a) {x : Obj}
    (e : (after m a u)[m.size]? = some x) : x.live = false := by
  have st := d.moved.same.2 m.size
  rw [d.made.same.2, Mem.stackSize_push, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩] at st
  have sz : Mem.stackSize (closed m (finalLen a u)) m.size = some (stream E m).bytes.size := by
    unfold closed Layout.clearState
    rw [(same_write ..).2]
    unfold Mem.stackSize released
    rw [freed_other (by omega), freed_other (by omega), freed_other (by omega),
      freed_other (by omega), finalLen_kept h u _ le_rfl]
    exact st
  unfold Mem.stackSize at sz
  unfold after killStack at e
  rw [Array.getElem?_mapIdx] at e
  cases ho : (closed m (finalLen a u))[m.size]? with
  | none => simp [ho] at e
  | some y =>
    simp only [ho] at sz
    split at sz
    · rename_i hy
      simp [ho, hy.2] at e
      subst x
      rfl
    · cases sz

theorem Done.post (d : Done E m a t u) (h : Api E m a) : Post m a a.answer (after m a u) := by
  have frame : ∀ b x, m[b]? = some x → ∃ bs, (after m a u)[b]? = some { x with bytes := bs } ∧
      bs.size = x.bytes.size ∧ ∀ i < bs.size, ¬Output a a.answer.produced b i →
        ¬LenWrite a a.answer b i → bs[i]! = x.bytes[i]! := by
    intro b x e
    obtain ⟨bs, e', z, same⟩ := d.caller e
    obtain ⟨bs', e'', z', same'⟩ := finalLen_effect e' a
    rw [after_old (bsW.lt_size_of_get? e)]
    exact ⟨bs', e'', z'.trans z, fun i hi no nl => (same' i hi nl).trans (same i no)⟩
  have le := d.moved.out_le
  refine ⟨le, ?_, d.length h, frame, ?_, ?_, ?_⟩
  · intro i hi
    have nz : 0 < a.cap := by omega
    obtain ⟨_, x, e, _, _, room⟩ := h.out nz
    obtain ⟨bs, e', z, _⟩ := d.caller e
    obtain ⟨bs', e'', z', same⟩ := finalLen_effect e' a
    have fit : a.buf.out.offset + i < bs'.size := by dsimp only at z'; omega
    refine ⟨_, (after_old (h.out_lt_size nz) a u).trans e'', ?_⟩
    have val := d.moved.written _ e' i hi
    have ne : ¬ LenWrite a a.answer a.buf.out.block (a.buf.out.offset + i) := by
      rintro ⟨_, eq, lo, hi'⟩
      have := h.len_out nz eq.symm
      omega
    change bs'[a.buf.out.offset + i]? = _
    rw [Array.getElem?_eq_getElem fit, ← getElem!_pos bs' _ fit, same _ fit ne, val]
  · apply BZ2_compressBlock.same_of_bytes
    · have := d.size
      have := d.moved.same.1
      unfold after closed BZ2_bzCompressEnd.Layout.clearState released finalLen
      split <;> simp only [killStack, Array.size_mapIdx, freed, Array.size_modify,
        BZ2_bzDecompressInit.write] <;> omega
    · intro b x e
      obtain ⟨bs, eq, z, _⟩ := frame b x e
      exact ⟨bs, eq, z⟩
    · intro b hb
      rw [after, Mem.stackSize_killStack, ite_eq_right (by omega)]
  · intro b lo hi
    obtain ⟨x, e, k, _⟩ := d.made.heap b lo (by rw [d.size]; exact hi)
    obtain ⟨_, e', _⟩ := d.grown.old _ _ e
    rw [after_new h u lo, e', Option.map_some, ite_eq_left (Or.inl hi)]
    exact ⟨_, rfl, k, rfl⟩
  · intro b x lo e
    rcases lo.eq_or_lt with rfl | lt
    · exact after_stream d h e
    rw [after_new h u lt] at e
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.mp e
    split
    · rfl
    · exact d.grown.new _ _ (by rw [d.size]; omega) ey

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

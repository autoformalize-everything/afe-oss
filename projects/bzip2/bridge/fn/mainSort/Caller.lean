import fn.mainSort.Spec
import fn.fallbackSort.Proof

/-!
# `mainSort`: what `BZ2_blockSort` does with a spent budget

When `mainSort` leaves `*budget < 0`, `BZ2_blockSort` runs `fallbackSort (s->arr1, s->arr2, ftab,
nblock, verb)` (`blocksort.c:1075-1080`). `arr1` is `ptr` (`bzlib.c:201`) and `arr2` is `block`
(`bzlib.c:198`). `Returned.fallback` proves that what `mainSort` leaves meets the preconditions of
`fallbackSort` about its arrays (`fallbackSort.Args` and `fallbackSort.Input`), so `Spec` is enough
for that caller. It is not part of the results record: it is about no run of the function.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge

section

variable {E : Env} {m m' : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}
  {r : Option (Array Nat)}

/-- The bytes of an array of words are integers. -/
theorem words32_byte {B : Array Byte} {a : Array Nat} (h : Words 32 B 0 a) {x : Nat}
    (hx : x < 4 * a.size) : ∃ b, B[x]! = .val b := by
  have hc := h.2 (x / 4) (by omega)
  have hr := readBytes_getElem? B (0 + 32 / 8 * (x / 4)) (32 / 8) (x % 4)
  unfold Cell at hc
  rw [hc, ite_eq_left (by omega), show 0 + 32 / 8 * (x / 4) + x % 4 = x by omega] at hr
  obtain ⟨b, hb⟩ : ∃ b, (encode 32 (BitVec.ofNat 32 a[x / 4]!))[x % 4]? = some (.val b) := by
    have h4 : x % 4 < 4 := Nat.mod_lt _ (by omega)
    generalize x % 4 = k at h4
    interval_cases k <;> exact ⟨_, rfl⟩
  exact ⟨b, by rw [getElem!_def, ← hr, hb]⟩

/-- The bytes of an array of 8-bit cells that holds the block `w`. -/
theorem words8_byte {B : Array Byte}
    (h : Words 8 B 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat)) :
    ∀ k < w.size, B[k]! = .val (w.get! k).toBitVec := by
  intro k hk
  have c := h.2 k (by simpa using hk)
  rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn] at c
  have hr := readBytes_getElem? B (0 + 8 / 8 * k) (8 / 8) 0
  unfold Cell at c
  rw [c] at hr
  have hr' : some (Byte.val (w.get! k).toBitVec) = B[k]? := by
    simpa [encode] using hr
  rw [getElem!_def, ← hr']

/-- **The arrays are ready for `fallbackSort`** (`blocksort.c:1079`), and the block in them is the
one that was given. `fallbackSort` uses `arr2` as `nblock` words: it has `nblockMAX + 34` or more
(`bzlib.c:178`). -/
theorem Returned.fallback (h : Call E.glob m A O w wf) (hsize : 4 * w.size ≤ O.block.bytes.size)
    (hr : Returned E m A O w wf r m') :
    ∃ of oe oh : Obj, fallbackSort.Args m' A.pb A.bb A.fb of oe oh w.size ∧
      fallbackSort.Input oe oh w.size ∧
      ∀ k < w.size, oe.bytes[k]! = .val (w.get! k).toBitVec := by
  obtain ⟨P, p, p1, p2, -⟩ := hr.ptr
  obtain ⟨K, k1, k2, k3, -⟩ := hr.block
  obtain ⟨F, t, f1, f2, f3, f4⟩ := hr.ftab
  have hn := h.n_le
  have hq := h.quad_size
  have hqa := h.quad_after
  have hF := h.ftab_size
  have hbytes : ∀ k < w.size, K[k]! = .val (w.get! k).toBitVec := fun k hk => by
    rw [k3 k hk]; exact words8_byte h.block_bytes k hk
  refine ⟨_, _, _,
    { f_obj := p1
      f_live := h.ptr_live
      f_writable := h.ptr_writable
      f_size := by show 4 * w.size ≤ P.size; rw [p2.1]; exact h.ptr_size
      e_obj := k1
      e_live := h.block_live
      e_writable := h.block_writable
      e_size := by show 4 * w.size ≤ K.size; rw [k2]; exact hsize
      h_obj := f1
      h_live := h.ftab_live
      h_writable := h.ftab_writable
      h_size := by show _ ≤ F.size; rw [f2.1]; omega
      ne_ef := h.pb_ne_bb.symm
      ne_hf := h.pb_ne_fb.symm
      ne_he := h.bb_ne_fb.symm
      N_lt := by omega },
    ⟨fun j hj => ⟨(w.get! j).toBitVec, ?_⟩, fun x _ hx => ?_⟩, hbytes⟩
  · show readBytes K j 1 = [.val (w.get! j).toBitVec]
    have hj' : j < K.size := by omega
    rw [← hbytes j hj]
    apply List.ext_getElem?
    intro k
    rw [readBytes_getElem?]
    rcases k with _ | k
    · rw [ite_eq_left (by omega), Nat.add_zero, Array.getElem?_eq_getElem hj',
        getElem!_pos K j hj']
      rfl
    · rw [ite_eq_right (by omega)]
      rfl
  · show (F[x]!).bits ≠ none
    obtain ⟨b, hb⟩ := words32_byte f4 (x := x) (by omega)
    rw [hb]
    exact fun h => by cases h

end

end Bzip2.Bridge.Fn.mainSort

import fn.BZ2_bzWriteClose64.Lifted
import fn.BZ2_bzDecompressInit.Memory
import fn.unRLE_obuf_to_output_SMALL.Mem
import Bzip2.Oracle.Stdio

/-!
# Bounded paths and optional word stores

As in BZ2_bzWrite/Blocks.lean, compose paths by adding bounds on the number of
blocks. The four counters and the error pointer all use the same conditional store.
The memory operations here are definitionally the ones in BZ2_bzWriteOpen/Changes.lean.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region write run_store_field)
open unRLE_obuf_to_output_SMALL (decode_encode32)

/-- Within `n` blocks, from `l` in `m` to `l'` in `m'`. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

theorem refl : Goes E 0 l m l m := ⟨0, le_rfl, fun _ => rfl⟩

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, le_rfl, fun fuel => by rw [run_step_succ, h]⟩

/-- The block that returns ends the run. -/
theorem ret (h : Goes E n l m .bb178 m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok ((), m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb178, run_pure]

end Goes

variable {E : Env} {err : Option Address} {n : Nat} {m m' : Mem} {f : Ptr}

/-! ## Accesses to the `bzFile` -/

def field (m : Mem) (a : Address) (i len : Nat) : Option (List Byte) :=
  m[a.block]?.map fun o => readBytes o.bytes (a.offset + i) len

def errPtr (err : Option Address) : Ptr := err.elim .null Address.ptr

def setErr (err : Option Address) (v : BitVec 32) (m : Mem) : Mem :=
  err.elim m fun a => write m a 0 (encode 32 v)

def IntAt (m : Mem) (a : Address) : Prop :=
  a.offset % 4 = 0 ∧ ∃ x, m[a.block]? = some x ∧ x.live = true ∧ x.writable = true ∧
    a.offset + 4 ≤ x.bytes.size

def setBoth (err : Option Address) (hb : Nat) (v : BitVec 32) (m : Mem) : Mem :=
  write (setErr err v m) ⟨hb, 0⟩ 5096 (encode 32 v)

theorem errPtr_usable (h : ∀ a, err = some a → IntAt m a) : Usable m (errPtr err) := by
  cases err with
  | none => exact usable_null m
  | some a =>
    obtain ⟨-, x, hx, hl, -⟩ := h a rfl
    exact usable_mem hx hl

/-- The store to `*bzerror`. -/
theorem run_store_err {a : Address} (h : IntAt m a) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (errPtr (some a)) 4).run m = .ok ((), setErr (some a) v m) := by
  obtain ⟨h4, x, hx, hl, hw, hs⟩ := h
  -- `a` as a field of the 8-aligned region it lies in
  have hr : Region m ⟨a.block, a.offset - a.offset % 8⟩ (a.offset % 8 + 4) :=
    ⟨by simp only; omega, x, hx, hl, hw, by simp only; omega⟩
  have e := run_store_field hr (i := a.offset % 8) (align := 4) (bytes := encode 32 v)
    (by simp [encode]) (by simp only; omega)
  have e1 : ((a.offset - a.offset % 8 : Nat) : Int) + ((a.offset % 8 : Nat) : Int) = a.offset := by
    omega
  have e2 : a.offset - a.offset % 8 + a.offset % 8 = a.offset + 0 := by omega
  simp only [e1, write, e2] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e


theorem gep_handle (h : Region m ⟨n, 0⟩ 5104) {o i : Int} (h0 : 0 ≤ o) (hi : 0 ≤ i)
    (hs : o + i ≤ 5104) : (gep (.mem n o) [i]).run m = .ok (.mem n (o + i), m) := by
  obtain ⟨-, x, hx, hl, -, hz⟩ := h
  simp only at hz
  have := run_gep (o := o) (ds := [i]) hx hl (by simp [inbounds]; omega)
  simpa using this

theorem gep_handle_nil (h : Region m ⟨n, 0⟩ 5104) :
    (gep (.mem n 0) []).run m = .ok (.mem n 0, m) := by
  obtain ⟨-, x, hx, hl, -, hz⟩ := h
  simpa using run_gep (o := 0) (ds := []) hx hl (by simp [inbounds])

theorem store_handle {w : Nat} (h : Region m ⟨n, 0⟩ 5104) {o : Int} {align : Nat} (c : BitVec w)
    (h0 : 0 ≤ o) (hs : o.toNat + w / 8 ≤ 5104) (ha : o.toNat % align = 0) :
    (store (Bits.ofBitVec c) (.mem n o) align).run m =
      .ok ((), write m ⟨n, 0⟩ o.toNat (encode w c)) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at hs ha ⊢
  unfold store
  rw [bytes_ofBitVec]
  simpa using run_store_field h (i := j) (align := align) (bytes := encode w c)
    (by simpa [encode] using hs) (by simpa using ha)

theorem storePtr_handle (h : Region m ⟨n, 0⟩ 5104) {o : Int} (p : Ptr)
    (h0 : 0 ≤ o) (hs : o.toNat + 8 ≤ 5104) (ha : o.toNat % 8 = 0) :
    (storePtr p (.mem n o) 8).run m = .ok ((), write m ⟨n, 0⟩ o.toNat (encodePtr p)) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at hs ha ⊢
  unfold storePtr
  simpa using run_store_field h (i := j) (align := 8) (bytes := encodePtr p)
    (by simpa [encodePtr] using hs) (by simpa using ha)

theorem handle_ne (n : Nat) (o : Int) : (Ptr.mem n o != Ptr.null) = true := rfl

theorem decode_encode8 (v : BitVec 8) : decode 8 (encode 8 v) = some v := by
  simp [encode, decode, decodeNat, List.range_succ]

theorem usable_handle (r : Region m ⟨n, 0⟩ 5104) : Usable m (.mem n 0) := r.usable

/-- A 32-bit field, loaded. -/
theorem load_field {i w : Nat} (hw : w / 8 = i) (r : Region m ⟨n, 0⟩ 5104) {o : Nat} {align : Nat}
    {v : BitVec w} (hf : field m ⟨n, 0⟩ o i = some (encode w v))
    (hd : decode w (encode w v) = some v) (h8 : w % 8 = 0) (hs : o + i ≤ 5104)
    (ha : o % align = 0) :
    (load w (.mem n (o : Int)) align).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨-, x, hx, hl, -, hz⟩ := r
  simp only at hz
  subst hw
  refine run_load hx hl (by omega) (by omega) (by exact_mod_cast ha) ?_ h8
  simp only [field, hx, Option.map_some, Option.some.injEq, Nat.zero_add] at hf
  rw [Int.toNat_natCast, hf, hd]

/-- A pointer field, loaded. -/
theorem loadPtr_field (r : Region m ⟨n, 0⟩ 5104) {o : Nat} {p : Ptr}
    (hf : field m ⟨n, 0⟩ o 8 = some (encodePtr p)) (hs : o + 8 ≤ 5104) (ha : o % 8 = 0) :
    (loadPtr (.mem n (o : Int)) 8).run m = .ok (p, m) := by
  obtain ⟨-, x, hx, hl, -, hz⟩ := r
  simp only at hz
  apply run_loadPtr hx hl (by omega) (by omega) (by omega)
  simp only [field, hx, Option.map_some, Option.some.injEq, Nat.zero_add] at hf
  rw [Int.toNat_natCast, hf, unRLE_obuf_to_output_SMALL.decodePtr_encodePtr]

/-! ## `BZ_SETERR` -/

/-- `if (bzerror != NULL) *bzerror = v`: a test and a store. -/
theorem goes_err (h : ∀ e, err = some e → IntAt m e) (v : BitVec 32) {l t l' : Label}
    (s1 : step E l = (do
      let i ← ptrNe E (errPtr err) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l')))
    (s2 : step E t = (do
      store (Bits.ofBitVec v) (errPtr err) 4
      pure (.jump l'))) :
    Goes E 2 l m l' (setErr err v m) := by
  have hc := run_ptrNe (E := E) (errPtr_usable h) (usable_null m)
  cases err with
  | none =>
    have hb : (errPtr none != Ptr.null) = false := rfl
    refine (Goes.one ?_).mono (by omega)
    rw [s1]
    simp only [run_bind, hc, Bits.run_branch, hb, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | some e =>
    have hb : (errPtr (some e) != Ptr.null) = true := rfl
    refine Goes.trans (n := 1) (n' := 1) (m' := m) (l' := t) (Goes.one ?_) (Goes.one ?_)
    · rw [s1]
      simp only [run_bind, hc, Bits.run_branch, hb, ↓reduceIte, run_pure]
    · rw [s2]
      simp only [run_bind, run_store_err (h e rfl), run_pure]

theorem region_err (r : Region m ⟨n, 0⟩ 5104) (v : BitVec 32) :
    Region (setErr err v m) ⟨n, 0⟩ 5104 := by
  cases err with
  | none => exact r
  | some e => exact r.after_write _ _ _

theorem region_both (r : Region m ⟨n, 0⟩ 5104) (v : BitVec 32) :
    Region (setBoth err n v m) ⟨n, 0⟩ 5104 := (region_err r v).after_write _ _ _

theorem store_lastErr (r : Region m ⟨n, 0⟩ 5104) (v : BitVec 32) :
    (do let i ← gep (.mem n 0) [5096]; store (Bits.ofBitVec v) i 8 : M Unit).run m =
      .ok ((), write m ⟨n, 0⟩ 5096 (encode 32 v)) := by
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, store_handle r _ (by decide) (by decide) (by decide)]
  rfl

/-- **`BZ_SETERR` with a handle**: two tests and two stores. -/
theorem goes_exit (h : ∀ e, err = some e → IntAt m e) (r : Region m ⟨n, 0⟩ 5104) (v : BitVec 32)
    {l t l1 t1 l2 : Label}
    (s1 : step E l = (do
      let i ← ptrNe E (errPtr err) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l1)))
    (s2 : step E t = (do
      store (Bits.ofBitVec v) (errPtr err) 4
      pure (.jump l1)))
    (s3 : step E l1 = (do
      let i ← ptrNe E (.mem n 0) Ptr.null
      if (← i.branch) then pure (.jump t1) else pure (.jump l2)))
    (s4 : step E t1 = (do
      let i ← gep (.mem n 0) [5096]
      store (Bits.ofBitVec v) i 8
      pure (.jump l2))) :
    Goes E 4 l m l2 (setBoth err n v m) := by
  have r' := region_err (err := err) r v
  refine (goes_err h v s1 s2).trans (n' := 2) (Goes.trans (n := 1) (n' := 1)
    (m' := setErr err v m) (l' := t1) (Goes.one ?_) (Goes.one ?_))
  · rw [s3]
    simp only [run_bind, run_ptrNe (usable_handle r') (usable_null _), handle_ne,
      Bits.run_branch, ↓reduceIte, run_pure]
  · rw [s4]
    have e := store_lastErr r' v
    rw [run_bind] at e ⊢
    rw [gep_handle r' (by decide) (by decide) (by decide)] at e ⊢
    dsimp only at e ⊢
    rw [run_bind, e]
    rfl

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

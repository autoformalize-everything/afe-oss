import fn.BZ2_bzWrite.Lifted
import fn.BZ2_bzWrite.Handle
import fn.unRLE_obuf_to_output_SMALL.Mem

/-!
# `BZ2_bzWrite`: its blocks

`Goes E n l m l' m'`: from the block `l` in the memory `m` the function comes to the block `l'` in
`m'` within `n` blocks. One lemma for each piece of `bzlib.c:973-1004`, about the bytes of memory
only; what they mean for the handle is in `Handle.lean` and `Loop.lean`.

* `goes_exit`: `BZ_SETERR` (`bzlib.c:886-890`), of which the compiler makes a copy for each return.
* `goes_enter`, `goes_null`, `goes_param`, `goes_writing`, `goes_ferror`, `goes_empty`,
  `goes_loaded`: up to the loop (`bzlib.c:973-985`).
* `goes_compress`, `goes_full`, `goes_fwrite`, `goes_ferror'`, `goes_avail`: a pass
  (`bzlib.c:987-1003`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open unRLE_obuf_to_output_SMALL (decode_encode32)

open Bzip2.Bridge
open BZ2_bzCompressInit (field)
open BZ2_bzDecompressInit (Address Region write)
open BZ2_bzWriteOpen (IntAt errPtr setErr errPtr_usable run_store_err gep_handle gep_handle_nil
  store_handle storePtr_handle handle_ne or_ofBool)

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
theorem ret (h : Goes E n l m .bb128 m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok ((), m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb128, run_pure]

end Goes

variable {E : Env} {err : Option Address} {n : Nat} {m m' : Mem} {f : Ptr}

/-! ## Accesses to the `bzFile` -/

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
  have := BZ2_bzDecompressInit.run_load_field r (i := (o : Int)) ⟨by omega, by simpa using hs⟩
    (by simpa using ha) (BZ2_bzCompressInit.readPtr_field.mpr (by simpa using hf))
  simpa using this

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

/-! ## Up to the loop -/

/-- `*bzerror = BZ_OK` (`bzlib.c:973`). -/
theorem goes_enter (h : ∀ e, err = some e → IntAt m e) (p buf : Ptr) (len : Bits 32) :
    Goes E 3 (.bb (errPtr err) p buf len) m (.bb6 (errPtr err) buf len p) (setErr err 0 m) :=
  (goes_err (t := .bb5 (errPtr err) buf len p) h 0 rfl rfl).mono (by omega)

/-- **A null handle** (`bzlib.c:974-975`). -/
theorem goes_null (h : ∀ e, err = some e → IntAt m e) (buf : Ptr) (len : Bits 32) :
    Goes E 4 (.bb6 (errPtr err) buf len .null) m .bb128 (setErr err (BitVec.ofInt 32 (-2)) m) := by
  refine Goes.trans (n := 1) (n' := 3) (m' := m) (l' := .bb16 (errPtr err) .null) (Goes.one ?_) ?_
  · have pi : (ptrtoint E 64 .null).run m = .ok (⟨0, BitVec.allOnes 64, .nullAddr⟩, m) := by
      simp [ptrtoint, run_usable (usable_null m)]
    have heq : Bits.eq (⟨0, BitVec.allOnes 64, .nullAddr⟩ : Bits 64)
        (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool true := by decide
    simp only [step, bb6, run_bind, pi, Bits.run_branch, heq, run_pure, ↓reduceIte]
  refine (goes_err (t := .bb18 (errPtr err) .null) (l' := .bb19 .null) h _ rfl rfl).trans (n' := 1)
    (Goes.one ?_)
  simp only [step, bb19, run_bind, run_ptrNe (usable_null _) (usable_null _), Bits.run_branch,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- Is the call refused with `BZ_PARAM_ERROR` (`bzlib.c:974`), if the handle is not null? -/
def refused (buf : Ptr) (len : BitVec 32) : Bool := buf == .null || len.slt 0

theorem usable_write {p : Ptr} (h : Usable m p) (a : Address) (i : Nat) (bs : List Byte) :
    Usable (write m a i bs) p := BZ2_bzDecompressInit.usable_write h a i bs

theorem usable_err {p : Ptr} (h : Usable m p) (v : BitVec 32) : Usable (setErr err v m) p := by
  cases err with
  | none => exact h
  | some e => exact usable_write h _ _ _

/-- With a handle: `lastErr = BZ_OK`, and the parameter check (`bzlib.c:973-974`). -/
theorem goes_param (r : Region m ⟨n, 0⟩ 5104) (pl : Placed n m) (arg buf : Ptr) (len : BitVec 32)
    (ub : Usable m buf) :
    Goes E 2 (.bb6 arg buf len (.mem n 0)) m
      (if refused buf len then .bb16 arg (.mem n 0) else .bb24 arg buf len (.mem n 0))
      (write m ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))) := by
  refine Goes.trans (n := 1) (n' := 1) (m' := m) (l' := .bb8 arg buf len (.mem n 0))
    (Goes.one ?_) (Goes.one ?_)
  · have us := usable_handle r
    obtain ⟨x, ad, hx, ha, pos, fits⟩ := pl
    have ea : E.addr m n = ad := by simp [Env.addr, Mem.addrOf, hx, ha]
    rw [← ea] at pos fits
    have ex : m[n]! = x := by simp [getElem!_def, hx]
    have pi := run_ptrtoint E 64 us le_rfl (by omega) (by rw [ex]; exact fits)
    have ne : Bits.eq (⟨BitVec.ofNat 64 (E.addr m n + (0 : Int).toNat), BitVec.allOnes 64,
        .addr n⟩ : Bits 64) (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool false := by
      unfold Bits.eq Bits.icmp
      rw [ite_eq_left ⟨rfl, rfl⟩]
      congr 1
      rw [beq_eq_false_iff_ne]
      intro c
      have := congrArg BitVec.toNat c
      simp only [Int.toNat_zero, Nat.add_zero, BitVec.toNat_ofNat, Bits.ofBitVec_val,
        BitVec.ofNat_eq_ofNat, Nat.zero_mod] at this
      omega
    simp only [step, bb6, run_bind, pi, ne, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · have r' := r.after_write ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))
    have ub' := usable_write ub ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))
    simp only [step, bb8]
    rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
    dsimp only
    rw [Int.zero_add, run_bind, store_handle r _ (by decide) (by decide) (by decide)]
    dsimp only [Int.toNat]
    have hz : (Ptr.mem n 0 == Ptr.null) = false := rfl
    simp only [run_bind, run_ptrEq (usable_handle r') (usable_null _),
      run_ptrEq ub' (usable_null _), hz, or_ofBool, bits_simp, Bits.run_branch, Bool.false_or]
    unfold refused
    split <;> rfl

/-- **A handle opened for writing** or not (`bzlib.c:976`). -/
theorem goes_writing (r : Region m ⟨n, 0⟩ 5104) {v : BitVec 8}
    (hv : field m ⟨n, 0⟩ 5012 1 = some (encode 8 v)) (arg buf : Ptr) (len : Bits 32) :
    Goes E 1 (.bb24 arg buf len (.mem n 0)) m
      (if v = 0 then .bb28 arg (.mem n 0) else .bb36 arg buf len (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb24]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, show (5012 : Int) = ((5012 : Nat) : Int) from rfl,
    load_field (by decide) r hv (decode_encode8 v) (by decide) (by decide) (by decide)]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : v = 0
  · subst h0; rfl
  · have : (v != 0) = true := bne_iff_ne.mpr h0
    simp only [this, h0, ↓reduceIte, run_pure]

/-- `if (ferror(bzf->handle))` (`bzlib.c:978`). -/
theorem goes_ferror (r : Region m ⟨n, 0⟩ 5104) (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f))
    {v : BitVec 32} (h : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec v), m'))
    (arg buf : Ptr) (len : Bits 32) :
    Goes E 1 (.bb36 arg buf len (.mem n 0)) m
      (if v = 0 then .bb49 arg buf len (.mem n 0) else .bb41 arg (.mem n 0)) m' := by
  refine Goes.one ?_
  simp only [step, bb36]
  rw [run_bind, gep_handle_nil r]
  dsimp only
  rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    loadPtr_field r hf (by decide) (by decide)]
  dsimp only
  rw [run_bind, run_bind, h]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : v = 0
  · subst h0; rfl
  · have : (v != 0) = true := bne_iff_ne.mpr h0
    simp only [this, h0, ↓reduceIte, run_pure]

/-- `if (len == 0)` (`bzlib.c:981`). -/
theorem goes_empty (arg buf : Ptr) (len : BitVec 32) :
    Goes E 1 (.bb49 arg buf len (.mem n 0)) m
      (if len = 0 then .bb51 arg (.mem n 0) else .bb59 arg buf len (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb49, bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : len = 0
  · subst h0; rfl
  · have : (len == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [this, h0, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `avail_in = len; next_in = buf` (`bzlib.c:984-985`). -/
theorem goes_loaded (r : Region m ⟨n, 0⟩ 5104) (arg buf : Ptr) (len : BitVec 32) :
    Goes E 1 (.bb59 arg buf len (.mem n 0)) m (.bb64 arg (.mem n 0))
      (write (write m ⟨n, 0⟩ 5024 (encode 32 len)) ⟨n, 0⟩ 5016 (encodePtr buf)) := by
  refine Goes.one ?_
  have r1 := r.after_write ⟨n, 0⟩ 5024 (encode 32 len)
  simp only [step, bb59]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 8 = 5024 from rfl, run_bind,
    store_handle r _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m ⟨n, 0⟩ 5024 (encode 32 len) = m1 at r1 ⊢
  rw [run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind]
  have g : (gep (.mem n 5016) []).run m1 = .ok (.mem n 5016, m1) := by
    obtain ⟨-, x, hx, hl, -, hz⟩ := r1
    simp only at hz
    simpa using run_gep (o := 5016) (ds := []) hx hl (by simp [inbounds]; omega)
  rw [g]
  dsimp only
  rw [run_bind, storePtr_handle r1 _ (by decide) (by decide) (by decide)]
  rfl

/-! ## A pass -/

/-- `avail_out`, `next_out` and the call of `BZ2_bzCompress` (`bzlib.c:988-991`). -/
theorem goes_compress (r : Region m ⟨n, 0⟩ 5104) (arg : Ptr) {v : BitVec 32}
    (h : (E.call "BZ2_bzCompress" [.ptr (.mem n 5016), .int 32 (0 : BitVec 32)]).run (armed n m) =
      .ok (.int 32 (Bits.ofBitVec v), m')) :
    Goes E 1 (.bb64 arg (.mem n 0)) m
      (if v = 1 then .bb82 arg (.mem n 0) else .bb74 arg (.mem n 0) (Bits.ofBitVec v)) m' := by
  refine Goes.one ?_
  have r1 := r.after_write ⟨n, 0⟩ 5048 (encode 32 (5000 : BitVec 32))
  unfold armed at h
  simp only [step, bb64]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 32 = 5048 from rfl, run_bind,
    store_handle r _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m ⟨n, 0⟩ 5048 (encode 32 (5000 : BitVec 32)) = m1 at r1 h ⊢
  have r2 := r1.after_write ⟨n, 0⟩ 5040 (encodePtr (.mem n 8))
  rw [run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind]
  have g : (gep (.mem n 8) []).run m1 = .ok (.mem n 8, m1) := by
    obtain ⟨-, x, hx, hl, -, hz⟩ := r1
    simp only at hz
    simpa using run_gep (o := 8) (ds := []) hx hl (by simp [inbounds]; omega)
  rw [g]
  dsimp only
  rw [run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 24 = 5040 from rfl, run_bind,
    storePtr_handle r1 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m1 ⟨n, 0⟩ 5040 (encodePtr (.mem n 8)) = m2 at r2 h ⊢
  rw [run_bind, gep_handle r2 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, run_bind, h]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h1 : v = 1
  · subst h1; rfl
  · have : (v != 1) = true := bne_iff_ne.mpr h1
    simp only [this, h1, ↓reduceIte, run_pure]

/-- `if (avail_out < BZ_MAX_UNUSED)` (`bzlib.c:994`). -/
theorem goes_full (r : Region m ⟨n, 0⟩ 5104) (arg : Ptr) {k : Nat} (hk : k ≤ 5000)
    (h : field m ⟨n, 0⟩ 5048 4 = some (encode 32 (BitVec.ofNat 32 (5000 - k)))) :
    Goes E 1 (.bb82 arg (.mem n 0)) m
      (if k = 0 then .bb114 arg (.mem n 0) else .bb87 arg (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb82]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, show (5016 : Int) + 32 = ((5048 : Nat) : Int) from rfl,
    load_field (by decide) r h (decode_encode32 _) (by decide) (by decide) (by decide)]
  have e : (BitVec.ofNat 32 (5000 - k)).ult (5000 : BitVec 32) = decide (k ≠ 0) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, decide_eq_decide]
    omega
  simp only [bits_simp, run_bind, Bits.run_branch, e]
  by_cases h0 : k = 0 <;> simp [h0] <;> rfl

/-- `fwrite` of the `k` bytes in `buf` (`bzlib.c:995-998`). -/
theorem goes_fwrite (r : Region m ⟨n, 0⟩ 5104) (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f))
    (arg : Ptr) {k k' : Nat} (hk : k ≤ 5000) (hk' : k' ≤ 5000)
    (h : field m ⟨n, 0⟩ 5048 4 = some (encode 32 (BitVec.ofNat 32 (5000 - k))))
    (hw : (callExt E "fwrite" [.ptr (.mem n 8), .int 64 (1 : BitVec 64),
      .int 64 (BitVec.ofNat 64 k), .ptr f]).run m = .ok (.int 64 (BitVec.ofNat 64 k'), m')) :
    Goes E 1 (.bb87 arg (.mem n 0)) m
      (if k' = k then .bb100 arg (.mem n 0) else .bb105 arg (.mem n 0)) m' := by
  refine Goes.one ?_
  have e1 : (5000 : BitVec 32) - BitVec.ofNat 32 (5000 - k) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  have e2 : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false
      (by
        rw [BitVec.msb_eq_decide]
        simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [step, bb87]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, show (5016 : Int) + 32 = ((5048 : Nat) : Int) from rfl,
    load_field (by decide) r h (decode_encode32 _) (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, run_sub (by simp) (by simp)]
  dsimp only
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind]
  have g : (gep (.mem n 8) []).run m = .ok (.mem n 8, m) := by
    obtain ⟨-, x, hx, hl, -, hz⟩ := r
    simp only at hz
    simpa using run_gep (o := 8) (ds := []) hx hl (by simp [inbounds]; omega)
  rw [g]
  dsimp only
  rw [run_bind, gep_handle_nil r]
  dsimp only
  rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    loadPtr_field r hf (by decide) (by decide)]
  dsimp only
  rw [e1]
  simp only [bits_simp, e2]
  rw [run_bind, run_bind, hw]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  have e3 : (BitVec.ofNat 32 k != (BitVec.ofNat 64 k').setWidth 32) = decide (k' ≠ k) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, not_iff_not,
      ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [e3]
  by_cases h0 : k' = k <;> simp [h0] <;> rfl

/-- `ferror` after it (`bzlib.c:998`). -/
theorem goes_ferror' (r : Region m ⟨n, 0⟩ 5104) (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f))
    {v : BitVec 32} (h : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec v), m'))
    (arg : Ptr) :
    Goes E 1 (.bb100 arg (.mem n 0)) m
      (if v = 0 then .bb114 arg (.mem n 0) else .bb105 arg (.mem n 0)) m' := by
  refine Goes.one ?_
  simp only [step, bb100]
  rw [run_bind, gep_handle_nil r]
  dsimp only
  rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    loadPtr_field r hf (by decide) (by decide)]
  dsimp only
  rw [run_bind, run_bind, h]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : v = 0
  · subst h0; rfl
  · have : (v != 0) = true := bne_iff_ne.mpr h0
    simp only [this, h0, ↓reduceIte, run_pure]

/-- `if (avail_in == 0)` (`bzlib.c:1002`). -/
theorem goes_avail (r : Region m ⟨n, 0⟩ 5104) (arg : Ptr) {u : Nat} (hu : u < 2 ^ 32)
    (h : field m ⟨n, 0⟩ 5024 4 = some (encode 32 (BitVec.ofNat 32 u))) :
    Goes E 1 (.bb114 arg (.mem n 0)) m
      (if u = 0 then .bb119 arg (.mem n 0) else .bb64 arg (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb114]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, show (5016 : Int) + 8 = ((5024 : Nat) : Int) from rfl,
    load_field (by decide) r h (decode_encode32 _) (by decide) (by decide) (by decide)]
  have e : (BitVec.ofNat 32 u == (0 : BitVec 32)) = decide (u = 0) := by
    rw [beq_eq_decide, decide_eq_decide, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  simp only [bits_simp, run_bind, Bits.run_branch, e]
  by_cases h0 : u = 0 <;> simp [h0] <;> rfl

end Bzip2.Bridge.Fn.BZ2_bzWrite

import fn.BZ2_bzReadClose.Lifted
import fn.BZ2_bzReadClose.Closing
import fn.BZ2_bzRead.Blocks

/-!
# `BZ2_bzReadClose`: its blocks

`Goes E n l m l' m'`: from the block `l` in the memory `m` the function comes to the block `l'` in
`m'` within `n` blocks. One lemma for each piece of `bzlib.c:1150-1159`.

* `goes_enter`: the first `BZ_SETERR`'s store to `*bzerror` (`bzlib.c:1150`).
* `goes_null`: the return for a null handle (`bzlib.c:1151-1152`).
* `goes_handle`, `goes_writing`: the address test, the store to `lastErr`, and `bzf->writing`
  (`bzlib.c:1150-1154`).
* `goes_refuse`: `BZ_SEQUENCE_ERROR` (`bzlib.c:1155`).
* `goes_end`, `goes_free`: the two calls (`bzlib.c:1157-1159`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg frame_put run_store32)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (freed set!_freed)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr setErr ErrOk setErr_frame run_setErr run_field
  run_ne_null null_ne mem_ne)
open Bzip2.Bridge.Fn.BZ2_bzRead (Placed setBoth usable_reg)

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

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, Nat.le_refl _, fun fuel => by rw [run_step_succ, h]⟩

/-- The block that returns ends the run. -/
theorem ret (h : Goes E n l m .bb39 m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok ((), m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb39, run_pure]

end Goes

section
variable {E : Env} {e : Option (Nat × Nat)} {n hb : Nat} {m : Mem}

/-- `BZ_SETERR` for `bzerror`: a block that tests it (`bzlib.c:888`), and one that stores. -/
theorem goes_setErr (h : ErrOk e n m) (v : BitVec 32) {l t l' : Label}
    (test : step E l = (do
      let i ← ptrNe E (errPtr e) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l')))
    (save : step E t = (do
      store (Bits.ofBitVec v) (errPtr e) 4
      pure (.jump l'))) :
    Goes E 2 l m l' (setErr m e v) := by
  rcases e with _ | ⟨b, o⟩
  · refine (Goes.one ?_).mono (by omega)
    rw [test]
    simp only [run_bind, errPtr, run_ne_null E (usable_null m), null_ne, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
  · refine Goes.trans (n := 1) (n' := 1) (Goes.one (m' := m) (l' := t) ?_) (Goes.one ?_)
    · rw [test]
      have ne : (errPtr (some (b, o)) != Ptr.null) = true := mem_ne b o
      simp only [run_bind, run_ne_null E h.usable, ne, Bits.run_branch, ↓reduceIte, run_pure]
    · rw [save]
      simp only [run_bind, run_setErr h v, run_pure]

/-- The first `BZ_SETERR`'s store to `*bzerror` (`bzlib.c:1150`). -/
theorem goes_enter (h : ErrOk e n m) (p : Ptr) :
    Goes E 2 (.bb (errPtr e) p) m (.bb4 (errPtr e) p) (setErr m e 0) :=
  goes_setErr (t := .bb3 (errPtr e) p) h 0 rfl rfl

/-- **A null handle** (`bzlib.c:1151-1152`). -/
theorem goes_null (h : ErrOk e n m) :
    Goes E 4 (.bb4 (errPtr e) .null) m .bb39 (setErr m e 0) := by
  refine Goes.trans (n := 1) (n' := 3) (m' := m) (l' := .bb10 (errPtr e) .null) (Goes.one ?_)
    (Goes.trans (n := 2) (n' := 1) (l' := .bb13 .null)
      (goes_setErr (t := .bb12 (errPtr e) .null) h 0 rfl rfl) (Goes.one ?_))
  · have pi : (ptrtoint E 64 .null).run m = .ok (⟨0, BitVec.allOnes 64, .nullAddr⟩, m) := by
      simp [ptrtoint, run_usable (usable_null m)]
    have heq : Bits.eq (⟨0, BitVec.allOnes 64, .nullAddr⟩ : Bits 64)
        (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool true := by decide
    simp only [step, bb4, run_bind, pi, Bits.run_branch, heq, run_pure, ↓reduceIte]
  · simp only [step, bb13, run_bind, run_ne_null E (usable_null _), null_ne, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]

/-- A handle that `malloc` gave is not null (`bzlib.c:1151`). -/
theorem goes_handle (r : Reg m hb 0 5104) (pl : Placed hb m) (arg : Ptr) :
    Goes E 1 (.bb4 arg (.mem hb 0)) m (.bb6 arg (.mem hb 0)) m := by
  refine Goes.one ?_
  have us := usable_reg r
  obtain ⟨x, ad, hx, ha, pos, fits⟩ := pl
  have ea : E.addr m hb = ad := by simp [Env.addr, Mem.addrOf, hx, ha]
  rw [← ea] at pos fits
  have ex : m[hb]! = x := by simp [getElem!_def, hx]
  have pi := run_ptrtoint E 64 us (le_refl _) (by omega) (by rw [ex]; exact fits)
  have ne : Bits.eq (⟨BitVec.ofNat 64 (E.addr m hb + (0 : Int).toNat), BitVec.allOnes 64,
      .addr hb⟩ : Bits 64) (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool false := by
    unfold Bits.eq Bits.icmp
    rw [ite_eq_left ⟨rfl, rfl⟩]
    congr 1
    rw [beq_eq_false_iff_ne]
    intro c
    have := congrArg BitVec.toNat c
    simp only [Int.toNat_zero, Nat.add_zero, BitVec.toNat_ofNat, Bits.ofBitVec_val,
      BitVec.ofNat_eq_ofNat, Nat.zero_mod] at this
    omega
  simp only [step, bb4, run_bind, pi, ne, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
    run_pure]

/-- A flag of the `bzFile`. -/
theorem run_flag (r : Reg m hb 0 5104) {k : Nat} (hk : k % 4 = 0) {w : BitVec 8}
    (hw : At m hb k [.val w]) :
    (load 8 (.mem hb (k : Int)) 4).run m = .ok (Bits.ofBitVec w, m) := by
  obtain ⟨x, hb, hl, _, _⟩ := id r
  obtain ⟨x', hb', hs, hr⟩ := hw.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb'
  simp only [List.length_singleton] at hs hr
  refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]
  exact Fn.BZ2_hbCreateDecodeTables.decode8_val w

/-- **`BZ_SETERR`'s store to `lastErr`, and `bzf->writing`** (`bzlib.c:1150`, `bzlib.c:1154`). -/
theorem goes_writing (r : Reg m hb 0 5104) (w : BitVec 8) (hw : At m hb 5012 [.val w]) (arg : Ptr) :
    Goes E 1 (.bb6 arg (.mem hb 0)) m
      (if w != 0 then .bb22 arg (.mem hb 0) else .bb30 (.mem hb 0))
      (putBytes m hb 5096 (encode 32 (0 : BitVec 32))) := by
  refine Goes.one ?_
  have g := run_field r 5096 (by omega)
  have s := run_store32 (a := 8) r (v := 0) (k := 5096) rfl (by omega) (by omega) (by omega)
  have r' := (frame_put m hb 5096 (encode 32 (0 : BitVec 32))).reg r
  have g' := run_field r' 5012 (by omega)
  have ld := run_flag r' (k := 5012) (by omega) (hw.put (b' := hb) (o' := 5096)
    (bs' := encode 32 (0 : BitVec 32)) (Or.inr (Or.inl (by simp))))
  simp only [Nat.cast_ofNat] at g s g' ld
  simp only [step, bb6, run_bind, g, s, g', ld, bits_simp, Bits.run_branch]
  split <;> rfl

/-- **A handle opened for writing** (`bzlib.c:1155`). -/
theorem goes_refuse (h : ErrOk e n m) (r : Reg m hb 0 5104) :
    Goes E 4 (.bb22 (errPtr e) (.mem hb 0)) m .bb39 (setBoth m e hb (BitVec.ofInt 32 (-1))) := by
  have r' := (setErr_frame m e (BitVec.ofInt 32 (-1))).reg r
  refine Goes.trans (n := 2) (n' := 2) (l' := .bb25 (.mem hb 0))
    (goes_setErr (t := .bb24 (errPtr e) (.mem hb 0)) h _ rfl rfl)
    (Goes.trans (n := 1) (n' := 1) (m' := setErr m e (BitVec.ofInt 32 (-1)))
      (l' := .bb27 (.mem hb 0)) (Goes.one ?_) (Goes.one ?_))
  · simp only [step, bb25, run_bind, run_ne_null E (usable_reg r'), mem_ne, Bits.run_branch,
      ↓reduceIte, run_pure]
  · have g := run_field r' 5096 (by omega)
    have s := run_store32 (a := 8) r' (v := BitVec.ofInt 32 (-1)) (k := 5096) rfl (by omega)
      (by omega) (by omega)
    simp only [Nat.cast_ofNat] at g s
    simp only [step, bb27, run_bind, g, s, run_pure, setBoth]

/-- **The call of `BZ2_bzDecompressEnd`** (`bzlib.c:1157-1158`), if `initialisedOk` is set. -/
theorem goes_end {m' : Mem} {v : BitVec 32} (r : Reg m hb 0 5104) (i : At m hb 5100 [.val 1])
    (call : (E.call "BZ2_bzDecompressEnd" [.ptr (.mem hb ((5016 : Nat) : Int))]).run m =
      .ok (.int 32 (Bits.ofBitVec v), m')) :
    Goes E 2 (.bb30 (.mem hb 0)) m (.bb37 (.mem hb 0)) m' := by
  refine Goes.trans (n := 1) (n' := 1) (m' := m) (l' := .bb34 (.mem hb 0)) (Goes.one ?_)
    (Goes.one ?_)
  · have g := run_field r 5100 (by omega)
    have ld := run_flag r (k := 5100) (by omega) i
    simp only [Nat.cast_ofNat] at g ld
    have one : ((1 : BitVec 8) != 0) = true := rfl
    simp only [step, bb30, run_bind, g, ld, bits_simp, one, Bits.run_branch, ↓reduceIte, run_pure]
  · have g := run_field r 5016 (by omega)
    simp only [Nat.cast_ofNat] at g call
    simp only [step, bb34, run_bind, g, call, Val.asInt, ↓reduceDIte, run_pure]

/-- **`free(bzf)`** (`bzlib.c:1159`). -/
theorem goes_free (free : Frees E) {x : Obj} (hx : m[hb]? = some x) (hk : x.kind = .heap)
    (hl : x.live = true) : Goes E 1 (.bb37 (.mem hb 0)) m .bb39 (freed hb m) := by
  refine Goes.one ?_
  have ok : ∀ a ∈ ([.ptr (.mem hb 0)] : List Val), ArgOk m a := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact (usable_mem hx hl : Usable m (.mem hb 0))
  simp only [step, bb37, run_bind, run_callExt ok, free m hb x hx hk hl, set!_freed hx, run_pure]

end

end Bzip2.Bridge.Fn.BZ2_bzReadClose

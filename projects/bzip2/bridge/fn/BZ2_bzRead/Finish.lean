import fn.BZ2_bzRead.After
import fn.BZ2_bzRead.Refill

/-!
# `BZ2_bzRead`: the returns from the loop

`finish`: whatever the code, once `BZ_SETERR` has stored it the memory is what `Post` says of the
Oracle's answer. It needs `Rest`, a handle that may be closed, and, if the decompressor has not
halted, one that is ready for the next call.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle.Stdio (File Code Reply Handle ReadState)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Frame GrowingFrame at_put enc32_length
  encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState bytesOf_length)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes setErr setErr_at setErr_frame codeBits ErrOk
  ReadIn CloseIn Mine)

/-- The Oracle's answer (`Stdio.read`) when its loop ends in `σ`. -/
def answer (h0 : Handle) (σ : ReadState) : Reply ByteArray :=
  Bzip2.Oracle.Stdio.setErr
    (some { h0 with file := σ.file, strm := .decompress σ.state, unused := σ.unused }) σ.code
    (if σ.code == .ok || σ.code == .streamEnd then σ.out else .empty) σ.alloc

theorem delivers (c : Code) :
    (c == .ok || c == .streamEnd) = true ↔ c = .ok ∨ c = .streamEnd := by
  cases c with
  | stream st => cases st <;> decide
  | ioError => decide
  | unexpectedEof => decide

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState}
  {σ : ReadState} {m : Mem}

/-- What a step does to the objects that there were. -/
theorem step_old {m' : Mem} (S : L.Step (a.changed m0) m0 m') : L.Step a.writes m0 m' :=
  { S with
    keeps := fun b i o hb ho =>
      let ⟨o', h', hs, he⟩ := S.keeps b i o hb ho
      ⟨o', h', hs, fun n => he fun c => c.elim n fun c => by
        have := Stdio.lt_size hb
        omega⟩ }

/-- `BZ_SETERR` is a step, and the streams hold what they held. -/
theorem setBoth_step (hc : Callees E L) (pre : Given E L m0 a) {W : Region} (S : L.Step W m0 m)
    (own : ∀ k, ¬ L.Own m a.hb k) (v : BitVec 32) :
    L.Step (fun b k => errBytes a.err b k ∨ Bytes a.hb 5096 4 b k) m (setBoth m a.err a.hb v) ∧
      ∀ d f F, L.Holds d f F m → L.Holds d f F (setBoth m a.err a.hb v) := by
  obtain ⟨S', -, h⟩ := step_of_growing hc S.ready (fun b k _ w => by
    rcases w with w | ⟨rfl, -⟩
    · obtain ⟨lt, o, -⟩ := err_apart pre w
      exact S.apart lt o
    · exact own k) (setBoth_frame m a.err a.hb v).growing
  exact ⟨S', h⟩

theorem setBoth_last (r : Reg m a.hb 0 5104) (v : BitVec 32) :
    At (setBoth m a.err a.hb v) a.hb 5096 (encode 32 v) :=
  at_put (((setErr_frame m a.err v).reg r).sub (o' := 5096) (n' := 4) (by omega) (by omega))
    (by rw [enc32_length])

/-- `*bzerror`. -/
theorem setBoth_code {n : Nat} (h : ErrOk a.err n m) (v : BitVec 32)
    (ne : ∀ k, ¬ errBytes a.err a.hb k) (b o : Nat) (e : a.err = some (b, o)) :
    At (setBoth m a.err a.hb v) b o (encode 32 v) := by
  refine (setErr_at h v b o e).put (Or.inl ?_)
  rintro rfl
  exact ne o (by rw [e]; exact ⟨rfl, Nat.le_refl _, by omega⟩)

/-- **A return from the loop**, with the code `c`. -/
theorem finish (F : Fixed E L m0 a h0 s0) (R : Rest L m0 a h0 s0 σ m)
    (C : CloseIn L a.hb a.f (a.mine' m0) (held h0 σ .ok) m)
    (Lv : (∀ status, σ.state.stage ≠ .halted status) →
      ReadIn L a.hb a.f a.verbosity (a.mine' m0) (held h0 σ .ok) m)
    (c : Code) (rv : Bits 32)
    (live : c = .ok ∨ c = .streamEnd → ∀ status, σ.state.stage ≠ .halted status)
    (value : rv = Bits.ofBitVec (BitVec.ofNat 32
      (if c == .ok || c == .streamEnd then σ.out else .empty).size)) :
    Post L m0 a (answer h0 { σ with code := c }) rv (setBoth m a.err a.hb (codeBits c)) := by
  obtain ⟨r0, hf0, own0⟩ := CloseIn.reg C
  have loop := F.pre.loop h0 s0 F.reads
  have errOk := err_step F.pre R.step
  have errHb : ∀ k, ¬ errBytes a.err a.hb k := fun k w =>
    (err_apart F.pre w).2.2 (F.mine_hb k)
  obtain ⟨S, holds⟩ := setBoth_step F.hc F.pre R.step own0 (codeBits c)
  have last := setBoth_last (a := a) r0 (codeBits c)
  have code := setBoth_code (a := a) errOk (codeBits c) errHb
  have G := setBoth_frame m a.err a.hb (codeBits c)
  generalize setBoth m a.err a.hb (codeBits c) = m' at *
  -- the bytes written are free
  have free : ∀ {Y s}, (∀ b k, Mine a.hb Y s b k → a.mine' m0 b k) → ∀ b k,
      (errBytes a.err b k ∨ Bytes a.hb 5096 4 b k) → Mine a.hb Y s b k → Free a.hb b k := by
    intro Y s i b k w mi
    rcases w with w | ⟨rfl, w1, w2⟩
    · obtain ⟨lt, -, n⟩ := err_apart F.pre w
      exact (i b k mi).elim (fun c => absurd c n) fun c => by omega
    · exact ⟨rfl, by omega⟩
  have close : CloseIn L a.hb a.f (a.mine' m0) (held h0 σ c) m' := by
    obtain ⟨Y, s, e, C, i⟩ := C
    exact ⟨Y, s, e, close_update C S (free i) (holds _ _ _ C.file) C.opened last, i⟩
  have ready : (∀ status, σ.state.stage ≠ .halted status) →
      ReadIn L a.hb a.f a.verbosity (a.mine' m0) (held h0 σ c) m' := fun lv => by
    obtain ⟨Y, g, s, r, i⟩ := Lv lv
    exact ⟨Y, g, s, read_update r S (free i) (holds _ _ _ r.close.file) r.close.opened last
      (unread_step r.unread S own0 fun k k1 k2 w => by
        rcases w with w | ⟨-, w1, w2⟩
        · exact errHb k w
        · omega) r.credit, i⟩
  have sz : (if c == .ok || c == .streamEnd then σ.out else .empty).size ≤ σ.out.size := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  exact
    { code := ⟨c, rfl, code⟩
      value := value
      value_le := Nat.le_trans sz R.outLe
      value_error := fun h1 h2 => by
        show (if c == .ok || c == .streamEnd then σ.out else .empty) = .empty
        rw [ite_eq_right]
        rw [delivers]
        rintro (e | e)
        · exact h1 (congrArg some e)
        · exact h2 (congrArg some e)
      bytes := fun pos => by
        have pos' : 0 < (if c == .ok || c == .streamEnd then σ.out else .empty).size := pos
        refine ⟨loop.buf.1, ?_⟩
        show At m' a.ob a.oo (BZ2_bzDecompress.bytesOf
          (if c == .ok || c == .streamEnd then σ.out else .empty))
        by_cases d : (c == .ok || c == .streamEnd) = true
        · rw [ite_eq_left d] at pos' ⊢
          refine G.at_ (R.bytes pos') fun k k1 k2 w => ?_
          rw [bytesOf_length] at k2
          have := R.outLe
          rcases w with w | ⟨e, -⟩
          · exact (F.out_apart k1 (by omega)).2.2 w
          · exact F.ob_ne e
        · rw [ite_eq_right d] at pos'
          exact absurd pos' (Nat.lt_irrefl _)
      ok := fun h e _ co => by
        obtain rfl := Option.some.inj e
        exact ready (live (co.imp Option.some.inj Option.some.inj))
      live := fun h s e hs lv => by
        obtain rfl := Option.some.inj e
        obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs
        exact ready lv
      close := fun h e _ => by
        obtain rfl := Option.some.inj e
        exact close
      write := fun h w e hs => by
        rw [F.reads.handle] at e
        obtain rfl := Option.some.inj e
        rw [F.reads.strm] at hs
        cases hs
      others := R.others.trans fun d g G _ h => holds d g G h
      frame := fun n => absurd F.reads (n h0 s0)
      quiet := fun n => absurd F.reads (n h0 s0)
      step := step_old (changed_trans R.step S fun b k w => by
        rcases w with w | ⟨rfl, -⟩
        · exact Or.inl (Or.inl w)
        · exact Or.inl (Or.inr (Or.inr (F.mine_hb k))))
      allocs := fun h s h' s' e hs e' hs' => by
        rw [F.reads.handle] at e
        obtain rfl := Option.some.inj e
        rw [F.reads.strm] at hs
        obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs
        obtain rfl := Option.some.inj e'
        obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs'
        exact R.allocs }

end

end Bzip2.Bridge.Fn.BZ2_bzRead

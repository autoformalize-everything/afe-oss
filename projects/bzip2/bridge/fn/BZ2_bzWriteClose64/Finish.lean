import fn.BZ2_bzWriteClose64.Contract

/-! # From the initial file check through the last store or free -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Handle Writer Code File writeClose64 finishLoop outputFuel)
open Bzip2.Oracle.Stream (Alloc)
open BZ2_bzDecompressInit (Address)
open BZ2_compressBlock (Layout)
open BZ2_bzWriteOpen (WriteRep blocks errPtr gep_handle)
open BZ2_bzWrite (load_field rep_ready step_call setBoth rep_call able_call)
open unRLE_obuf_to_output_SMALL (decode_encode32)

def fuelBound := 5 * outputFuel + 64

def Run (E : Env) (m : Mem) (e : Option Address) (p : Ptr) (a : BitVec 32) (d : Counters)
    (m' : Mem) : Prop :=
  ∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr e) p a (errPtr d.il) (errPtr d.ih)
    (errPtr d.ol) (errPtr d.oh)).run m = .ok ((), m')

def start (e : Option Address) (b : Nat) (d : Counters) :=
  Label.bb (errPtr e) (.mem b 0) (0 : BitVec 32) (errPtr d.il) (errPtr d.ih)
    (errPtr d.ol) (errPtr d.oh)

variable {E : Env} {Lb : Lib} {L : Layout} {f : Ptr} {h : Handle} {w : Writer}
  {m v u : Mem} {d : Counters} {e : Option Address} {a : Alloc} {i j : Nat}

theorem returned {b n : Nat} (g : Goes E n (start e b d) m .bb178 u) (hn : n + 1 ≤ fuelBound) :
    Run E m e (.mem b 0) 0 d u :=
  let ⟨k, hk, run⟩ := g.ret
  ⟨k, hk.trans hn, run⟩

/-- The suffix of writeClose64 on the normal path, factored at the join
between skipping and entering the loop. -/
def after (h : Handle) (a : Alloc) (R : Code × Writer × ByteArray × File) : Answer :=
  let kept := { h with file := R.2.2.2, strm := .compress R.2.1, unused := R.2.2.1 }
  if R.1 != .ok then Bzip2.Oracle.Stdio.setErr (some kept) R.1 (some {}) a
  else
    let file := if !R.2.2.2.ferror then R.2.2.2.fflush else R.2.2.2
    if file.ferror then
      Bzip2.Oracle.Stdio.setErr (some { kept with file }) .ioError (some {}) a
    else
      { code := some .ok, value := some R.2.1.counts, handle := none, file := some file,
        alloc := (Bzip2.Oracle.Stream.Compress.close R.2.1.state a).give }

theorem oracle_normal (hw : h.strm = .compress w) (ok : h.file.ferror = false) (a : Alloc) :
    writeClose64 (some h) false a = after h a
      (if h.lastErr = .ok then finishLoop outputFuel w h.unused h.file a
       else (.ok, w, h.unused, h.file)) := by
  have eq : (h.lastErr == .ok) = decide (h.lastErr = .ok) := by
    cases h.lastErr with
    | stream s => cases s <;> rfl
    | _ => rfl
  simp only [writeClose64, hw, ok, Bool.not_false, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte, eq, decide_eq_true_eq]
  generalize (if h.lastErr = Code.ok then _ else _) = R
  obtain ⟨c, w', rest, F⟩ := R
  simp only [after]

theorem finish_flush (hc : Callees E Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (first : Lb.Step .none m v) (st : Lb.Step (fun b _ => b ∈ blocks L) (d.put {} v) u)
    (others : Lb.Others f m u) (hs : StackRoom E u 5312) (s : Slots Lb L d e u)
    (r : WriteRep E Lb (L.moved i j) f h w u) (ok : h.file.ferror = false)
    (g : Goes E (5 * outputFuel + 22) (start e L.stream.block d) m
      (flushHead e L.stream.block d) u) (orig : Handle) (a : Alloc) :
    ∃ m', Run E m e (.mem L.stream.block 0) 0 d m' ∧
      WriterPost E Lb L f d e a m (after orig a (.ok, w, h.unused, h.file)) m' := by
  obtain ⟨u', st', oth', r', g'⟩ := flush hc r ok (s.ok e (by simp)) d
  have s' := s.step st'
  have path : Path Lb L f d m (some {}) u' :=
    ⟨⟨v, first, step_call st st'⟩, others.trans oth'⟩
  simp only [after, show (Code.ok != Code.ok) = false from rfl, ok, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases bad : h.file.fflush.ferror = true
  · rw [ite_eq_left bad, ite_eq_left bad] at g'
    rw [ite_eq_left bad]
    refine ⟨_, returned (g.trans g') (by unfold fuelBound; omega), ?_⟩
    refine kept hc.toFramed (c := .ioError) path r' s' (by decide) rfl rfl ?_ (.inr rfl) rfl
    simp only [Bzip2.Oracle.Stdio.setErr, Option.map_some, r.strm]
  · rw [ite_eq_right bad, ite_eq_right bad] at g'
    rw [ite_eq_right bad]
    have last := success hc.toFramed hf df he r' ⟨s'.ok, s'.apart⟩ (hs.of_same st'.stack)
    exact ⟨_, returned ((g.trans g').trans last) (by unfold fuelBound; omega),
      released hc.toFramed ⟨⟨v, first, step_call st st'⟩, others.trans oth'⟩ r' s'
        rfl rfl rfl rfl rfl⟩

theorem last_test (r : WriteRep E Lb L f h w m) (e : Option Address) (d : Counters) :
    Goes E 2 (.bb55 (errPtr e) (0 : BitVec 32) (errPtr d.il) (errPtr d.ih) (errPtr d.ol)
        (errPtr d.oh) (.mem L.stream.block 0)) m
      (if h.lastErr = .ok then loopHead e L.stream.block d
       else flushHead e L.stream.block d) m := by
  refine Goes.trans (n := 1) (n' := 1) (m' := m)
    (l' := .bb57 (errPtr e) (0 : BitVec 32) (errPtr d.il) (errPtr d.ih) (errPtr d.ol)
      (errPtr d.oh) (.mem L.stream.block 0)) (Goes.one ?_) (Goes.one ?_)
  · rfl
  simp only [step, bb57]
  rw [run_bind, gep_handle r.fields.region (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, show (5096 : Int) = ((5096 : Nat) : Int) from rfl,
    load_field (by decide) r.fields.region r.fields.lastErr (decode_encode32 _)
      (by decide) (by decide) (by decide)]
  have eq : (BitVec.ofInt 32 h.lastErr.value == 0) = decide (h.lastErr = .ok) := by
    cases h.lastErr with
    | stream s => cases s <;> rfl
    | _ => rfl
  simp only [bits_simp, run_bind, Bits.run_branch, eq, decide_eq_true_eq]
  split <;> rfl

theorem normal (hc : Callees E Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (hs : StackRoom E m 5312) (r : WriteRep E Lb L f h w m) (s : Slots Lb L d e m)
    (ok : h.file.ferror = false) (pre : h.lastErr = .ok → LoopPre E L d f a h w m) :
    ∃ m', Run E m e (.mem L.stream.block 0) 0 d m' ∧
      WriterPost E Lb L f d e a m (writeClose64 (some h) false a) m' := by
  obtain ⟨x, v, call, iff, file, st, others⟩ := hc.ferror .write f _ m r.file r.isOpen
  have eq : x = 0 := by by_contra ne; rw [iff.mp ne] at ok; contradiction
  subst x
  let p := errPtr d.il
  let q := errPtr d.ih
  let t := errPtr d.ol
  let y := errPtr d.oh
  let arg := errPtr e
  let bz := Ptr.mem L.stream.block 0
  let zero := (0 : BitVec 32)
  have g := (enter (E := E) r.fields.region arg zero p q t y).trans
    (goes_writing r.fields.region r.fields.writing arg zero p q t y)
  rw [ite_eq_right (by decide)] at g
  have test := abandon_test (E := E) (n := L.stream.block) (m := m) arg 0 p q t y
  rw [ite_eq_left rfl] at test
  have check := goes_ferror r.fields.region r.fields.handle call arg zero p q t y
  rw [ite_eq_left rfl] at check
  have r1 : WriteRep E Lb L f h w v := rep_call r st file r.isOpen
  have s1 := s.step st
  have z := put hc.toFramed r1 s1 {}
  have g' := ((((g.trans test).trans check).trans (Counters.zero s1.valid arg zero bz)).trans
    (last_test z.rep e d))
  have room := (hs.of_same st.stack).of_same z.same
  have oth : Lb.Others f m (d.put {} v) :=
    fun dir b F ne hold => z.holds _ _ _ (others dir b F ne hold)
  rw [oracle_normal r.strm ok]
  by_cases last : h.lastErr = .ok
  case neg =>
    rw [ite_eq_right last] at g' ⊢
    exact finish_flush hc hf df he st (unchanged (rep_ready hc.toFramed z.rep) _)
      oth room z.slots (i := 0) (j := 0) (h := h)
      (by rw [handle_compress.moved_zero]; exact z.rep) ok (g'.mono (by omega)) h a
  rw [ite_eq_left last] at g' ⊢
  have init := pre last
  have able := z.able (able_call hc.toCallees r init.able st) init.table
  have head : Head E Lb L f w h.file (d.put {} v) := by
    have eq : mid w h.file = h := by
      simp only [mid, ← r.strm, ← init.empty, ← last]
    exact ⟨by rw [eq]; exact z.rep, able⟩
  obtain ⟨u, done⟩ := loop hc.toCallees hz init.fits init.number e outputFuel L w h.file _
    rfl room (z.slots.ok e (by simp)) head ok (.first call) .first (enough able.runs)
  rw [init.empty]
  generalize finishLoop outputFuel w .empty h.file a = R at done ⊢
  obtain ⟨c, w', rest, F⟩ := R
  have empty : rest = .empty := done.empty
  subst rest
  obtain ⟨i, j, r'⟩ := done.rep
  have run := done.goes
  have s' := z.slots.step done.step
  have oth' := oth.trans done.others
  by_cases good : c = .ok
  · subst c
    rw [ite_eq_left rfl, ite_eq_left rfl] at run
    exact finish_flush hc hf df he st done.step oth' (room.of_same done.step.stack) s' r'
      (done.ok rfl) ((g'.trans run).mono (by omega)) h a
  · rw [ite_eq_right good, ite_eq_right good] at run
    have bad : (c != .ok) = true := by
      by_contra hn
      exact good (Bzip2.Proofs.Stdio.Write.eq_ok_of_not_bne c hn)
    simp only [after, bad, ↓reduceIte]
    exact ⟨_, returned (g'.trans run) (by unfold fuelBound; omega),
      kept hc.toFramed ⟨⟨v, st, done.step⟩, oth'⟩ r' s' good rfl rfl rfl (.inr rfl) rfl⟩

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

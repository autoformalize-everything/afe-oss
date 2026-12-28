import fn.BZ2_bzWriteClose64.Early
import fn.BZ2_bzWriteClose64.End
import fn.BZ2_bzWriteClose64.Counters
import fn.BZ2_bzWrite.Proof

/-! # The common success path and the abandoning close -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (Handle Writer Counts Code writeClose64)
open BZ2_bzWriteOpen (WriteRep Framed blocks objects errPtr setErr)
open BZ2_bzWrite (ErrOk Able setBoth both_rep both_step rep_ready rep_err err_step block_object
  stream_mem)
open BZ2_bzDecompressInit (Address)
open BZ2_compressBlock (Layout)

/-- The caller's optional words. They are outside the handle, its workspaces,
the CRC table and the stdio footprint. -/
structure Slots (Lb : Lib) (L : Layout) (d : Counters) (e : Option Address) (m : Mem) : Prop where
  ok : ∀ p ∈ e :: d.slots, ErrOk Lb p m
  apart : ∀ p ∈ e :: d.slots, ∀ x, p = some x → x.block ∉ objects L

variable {E : Env} {Lb : Lib} {L : Layout} {d : Counters} {e : Option Address}
  {f : Ptr} {h : Handle} {w : Writer} {m m' : Mem}

theorem Slots.valid (s : Slots Lb L d e m) : d.Valid m :=
  fun p hp => (s.ok p (List.mem_cons_of_mem e hp)).intAt

theorem Slots.sep (s : Slots Lb L d e m) : d.Apart L.stream.block := by
  intro p hp x hx eq
  apply s.apart p (List.mem_cons_of_mem e hp) x hx
  rw [eq]
  exact block_object (stream_mem L)

theorem Slots.step (s : Slots Lb L d e m) {W : Stdio.Region} (st : Lb.Step W m m') :
    Slots Lb L d e m' := ⟨fun p hp => (s.ok p hp).step st, s.apart⟩

/-- What changes when storing to the caller's counters. -/
structure Stored (E : Env) (Lb : Lib) (L : Layout) (d : Counters) (e : Option Address)
    (f : Ptr) (h : Handle) (w : Writer) (m m' : Mem) : Prop where
  rep : WriteRep E Lb L f h w m'
  slots : Slots Lb L d e m'
  same : Mem.Same m m'
  holds : ∀ dir g F, Lb.Holds dir g F m → Lb.Holds dir g F m'
  able : Able E L w m →
    (∀ p ∈ d.slots, ∀ x, p = some x → ∀ o, E.glob "blocksort.c:incs" ≠ .mem x.block o) →
    Able E L w m'

theorem Stored.store (hc : Framed Lb) (s : Stored E Lb L d e f h w m m')
    (p : Option Address) (hp : p ∈ d.slots) (v : BitVec 32) :
    Stored E Lb L d e f h w m (setErr p v m') := by
  have ok := s.slots.ok p (List.mem_cons_of_mem e hp)
  have apart := s.slots.apart p (List.mem_cons_of_mem e hp)
  obtain ⟨step, -, holds⟩ := err_step hc (rep_ready hc s.rep) ok v
  exact ⟨rep_err hc s.rep ok apart v, s.slots.step step, s.same.trans step.stack,
    fun dir g F a => holds dir g F (s.holds dir g F a),
    fun ab inc => (s.able ab inc).err apart (fun x o hx => inc p hp x hx o) v⟩

theorem put (hc : Framed Lb) (r : WriteRep E Lb L f h w m) (s : Slots Lb L d e m) (c : Counts) :
    Stored E Lb L d e f h w m (d.put c m) := by
  have init : Stored E Lb L d e f h w m m :=
    ⟨r, s, .refl m, fun _ _ _ a => a, fun a _ => a⟩
  have s1 := init.store hc d.il (by simp [Counters.slots]) c.inLo.toBitVec
  have s2 := s1.store hc d.ih (by simp [Counters.slots]) c.inHi.toBitVec
  have s3 := s2.store hc d.ol (by simp [Counters.slots]) c.outLo.toBitVec
  exact s3.store hc d.oh (by simp [Counters.slots]) c.outHi.toBitVec

theorem totals (r : WriteRep E Lb L f h w m) :
    Counters.Totals m L.stream.block w.counts := by
  obtain ⟨_, _, rep⟩ := r.rep
  obtain ⟨o, ho, slots⟩ := rep.others.stream
  have off : L.stream.offset = 5016 := r.offset
  have lo (n : Nat) : n.toUInt32.toBitVec = BitVec.ofNat 32 n := rfl
  have hi (n : Nat) : (n >>> 32).toUInt32.toBitVec = BitVec.ofNat 32 (n / 2 ^ 32) := by
    rw [Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨r.fields.region, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [BZ2_bzCompressInit.field, ho, Option.map_some, Option.some.injEq, Nat.zero_add,
      Writer.counts, hi, lo]
  · simpa only [off, r.inLo] using slots.inLo
  · simpa only [off, r.inHi] using slots.inHi
  · simpa only [off, r.outLo] using slots.outLo
  · simpa only [off, r.outHi] using slots.outHi

def successMem (L : Layout) (d : Counters) (e : Option Address) (w : Writer) (m : Mem) : Mem :=
  closed L (setBoth e L.stream.block 0 (d.put w.counts m))

/-- Copy the totals, set BZ_OK and release all five blocks (bzlib.c:1074-1085). -/
theorem success (hc : Framed Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (r : WriteRep E Lb L f h w m) (s : Slots Lb L d e m) (hs : StackRoom E m 5312) :
    Goes E 13 (.bb143 (errPtr e) (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh)
      (.mem L.stream.block 0)) m .bb178 (successMem L d e w m) := by
  have u := put hc r s w.counts
  have ok := u.slots.ok e (by simp)
  have r' := both_rep hc u.rep ok (s.apart e (by simp)) .ok
  have st := (both_step hc (rep_ready hc u.rep) ok u.rep.fields.region
    (u.rep.apart _ (block_object (stream_mem L))) 0).1
  have room : StackRoom E m 0 := by unfold StackRoom at *; omega
  have room' := (room.of_same u.same).of_same st.stack
  let b := Ptr.mem L.stream.block 0
  have g := Counters.report (E := E) s.valid s.sep (totals r) (errPtr e)
  have g' := goes_exit (E := E) ok.intAt u.rep.fields.region 0
    (l := .bb167 (errPtr e) b) (t := .bb169 (errPtr e) b)
    (l1 := .bb170 b) (t1 := .bb172 b) (l2 := .bb174 b) rfl rfl rfl rfl
  exact (g.trans g').trans (release r' room' hf df he)

/-- A nonzero abandon skips both the compressor loop and the flush (bzlib.c:1048-1072). -/
theorem skip (arg : Ptr) (a : BitVec 32) (ha : a ≠ 0) (p q s t b : Ptr) :
    Goes E 1 (.bb55 arg a p q s t b) m (.bb143 arg p q s t b) m := by
  refine Goes.one ?_
  simp only [step, bb55, bits_simp, run_bind, Bits.run_branch, beq_eq_false_iff_ne.mpr ha,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **Abandon**, including after an I/O error or failed finish. No assumption on
the file's error indicator, lastErr, input, verbosity or placement. -/
theorem abandon (E : Env) (Lb : Lib) (hc : Contract E Lb) (hf : Free E)
    (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (m : Mem) (hs : StackRoom E m 5312) (r : WriteRep E Lb L f h w m)
    (s : Slots Lb L d e m) (a : BitVec 32) (ha : a ≠ 0) (al : Bzip2.Oracle.Stream.Alloc) :
    let reply := writeClose64 (some h) (a != 0) al
    reply.code = some .ok ∧ reply.value = some w.counts ∧ reply.handle = none ∧
    reply.file = some h.file ∧ reply.alloc = (Bzip2.Oracle.Stream.Compress.close w.state al).give ∧
    ∃ k ≤ 26, ∀ fuel, (lifted E (fuel + k) (errPtr e) (.mem L.stream.block 0) a
        (errPtr d.il) (errPtr d.ih) (errPtr d.ol) (errPtr d.oh)).run m =
      .ok ((), successMem L d e w (d.put {} m)) := by
  let b := Ptr.mem L.stream.block 0
  let p := errPtr d.il
  let q := errPtr d.ih
  let u := errPtr d.ol
  let v := errPtr d.oh
  have g := (enter (E := E) r.fields.region (errPtr e) a p q u v).trans
    (goes_writing r.fields.region r.fields.writing (errPtr e) a p q u v)
  rw [ite_eq_right (by decide)] at g
  have test := abandon_test (E := E) (n := L.stream.block) (m := m) (errPtr e) a p q u v
  rw [ite_eq_right ha] at test
  have g' := (((g.trans test).trans (Counters.zero s.valid (errPtr e) a b)).trans
    (skip (errPtr e) a ha p q u v b))
  have z := put (.of_contract hc) r s {}
  have last := success (.of_contract hc) hf df he z.rep z.slots (hs.of_same z.same)
  simp only [writeClose64, r.strm, bne_iff_ne.mpr ha, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, (g'.trans last).ret⟩

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64

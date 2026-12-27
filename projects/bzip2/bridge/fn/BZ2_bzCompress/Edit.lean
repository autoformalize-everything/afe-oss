import fn.copy_input_until_stop.Layout
import fn.BZ2_compressBlock.After

/-! The two assignments before the jump back to the switch (bzlib.c:429-431,
bzlib.c:435-437) and the single assignment on completion (bzlib.c:449, bzlib.c:460).
The expected count need not even be initialized in running mode. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep modeCode)
open BZ2_compressBlock (Fixed Pending read_store read_apart get_apart)

def put (L : Layout) (a : Array Byte) (d n : Nat) :=
  writeBytes a (L.state.offset + d) (encode 32 (BitVec.ofNat 32 n))

def edit (L : Layout) (q : Mode) (n : Nat) (a : Array Byte) :=
  put L (if q = .flushing ∨ q = .finishing then put L a 16 n else a) 8 (modeCode q)

/-- Exact memory change, including the order of the stores. -/
def Change (L : Layout) (q : Mode) (n : Nat) (m m' : Mem) : Prop :=
  ∃ o : Obj, m[L.state.block]? = some o ∧
    m' = m.set! L.state.block { o with bytes := edit L q n o.bytes }

variable {E : Env} {L : Layout} {s : State}
  {m m' : Mem}
variable {q : Mode} {n : Nat}

theorem edit_size (L : Layout) (q : Mode) (n : Nat) (a : Array Byte) :
    (edit L q n a).size = a.size := by
  unfold edit
  split <;> simp only [put, bsW.writeBytes_size]

theorem Change.other (c : Change L q n m m') (b : Nat) (hb : b ≠ L.state.block) :
    m'[b]? = m[b]? := by
  obtain ⟨_, _, rfl⟩ := c
  exact copy_input_until_stop.get?_set!_ne hb

set_option maxHeartbeats 800000 in
theorem Change.rep (c : Change L q n m m') {os ob : Obj}
    (r : Rep E.glob L s m os ob) (hm : q ≠ .idle → s.mode ≠ .idle ∧ s.mode ≠ .finishing) :
    ∃ os', Rep E.glob L { s with mode := q, availInExpect := n } m' os' ob := by
  have hf := r.sroom.fits
  have f : Fixed L s os.bytes := r.fixed
  have other := c.other
  have hs : m'[L.state.block]? = some { os with bytes := edit L q n os.bytes } := by
    obtain ⟨o, e, rfl⟩ := c
    obtain rfl := Option.some.inj (r.state.symm.trans e)
    exact copy_input_until_stop.get?_set!_eq r.state
  have k (d a : Nat) (hd : d + a ≤ 668)
      (ha : d + a ≤ 8 ∨ (12 ≤ d ∧ d + a ≤ 16) ∨ 20 ≤ d) :
      readBytes (edit L q n os.bytes) (L.state.offset + d) a =
        readBytes os.bytes (L.state.offset + d) a := by
    unfold edit put
    split
    · rw [read_apart _ _ _ _ _ (by rw [bsW.writeBytes_size]; omega)
        (by rw [bsW.encode32_length]; omega)]
      exact read_apart _ _ _ _ _ (by omega) (by rw [bsW.encode32_length]; omega)
    · exact read_apart _ _ _ _ _ (by omega) (by rw [bsW.encode32_length]; omega)
  have md : readBytes (edit L q n os.bytes) (L.state.offset + 8) 4 =
      encode 32 (BitVec.ofNat 32 (modeCode q)) := by
    unfold edit put
    apply read_store
    split
    · rw [bsW.writeBytes_size]; omega
    · omega
  have ex (he : q = .flushing ∨ q = .finishing) :
      readBytes (edit L q n os.bytes) (L.state.offset + 16) 4 =
        encode 32 (BitVec.ofNat 32 n) := by
    unfold edit
    rw [ite_eq_left he]
    unfold put
    rw [read_apart _ _ _ _ _ (by rw [bsW.writeBytes_size]; omega)
      (by rw [bsW.encode32_length]; omega), read_store _ _ _ (by omega)]
  have fl (i : Nat) :
      (edit L q n os.bytes)[L.state.offset + 128 + i]! = os.bytes[L.state.offset + 128 + i]! := by
    unfold edit put
    rw [get_apart _ _ _ _ (by rw [bsW.encode32_length]; omega)]
    split
    · exact get_apart _ _ _ _ (by rw [bsW.encode32_length]; omega)
    · rfl
  have sz := edit_size L q n os.bytes
  generalize edit L q n os.bytes = a at hs k md ex fl sz
  have bits (p : Pending L os.bytes s.bits) : Pending L a s.bits := by
    obtain ⟨b, l, hp, e⟩ := p
    exact ⟨b, l, ⟨(k 640 4 (by decide) (by decide)).trans hp.buff_bytes,
      (k 644 4 (by decide) (by decide)).trans hp.live_bytes, hp.bound, hp.low⟩, e⟩
  let t := { s with mode := q, availInExpect := n }
  have fixed : Fixed L t a := by
    constructor <;> try simp (disch := decide) only [k]
    · exact f.back
    · exact md
    · exact f.state
    · exact ex
    · exact f.arr1
    · exact f.arr2
    · exact f.ftab
    · exact f.ptr
    · exact f.block
    · exact f.mtfv
    · exact f.factor
    · exact f.ch
    · exact f.len
    · exact f.limit
    · exact f.pos
    · exact f.combined
    · exact f.verbosity
    · exact f.number
    · exact f.level
  refine ⟨_, r.apart, r.others.frame r.apart (fun i hi _ => other i hi), hs,
    (other _ r.apart.arrays).trans r.block,
    ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by dsimp only; rw [sz]; exact hf⟩,
    r.broom, fixed, (k 108 4 (by decide) (by decide)).trans r.nblock, ?_⟩
  change BZ2_compressBlock.Contents L t a ob.bytes .between
  simp only [BZ2_compressBlock.Contents]
  split
  · rename_i ho
    have u := r.output ho
    exact ⟨(k 80 8 (by decide) (by decide)).trans u.ptr,
      (k 116 4 (by decide) (by decide)).trans u.numZ, u.fits, u.count, u.unread,
      fun hq _ => bits (u.bits (hm hq).1 fun e => (hm hq).2 e.1)⟩
  · rename_i hi
    have u := r.input (Bool.eq_false_iff.mpr hi)
    exact ⟨(k 116 4 (by decide) (by decide)).trans u.numZ,
      (k 648 4 (by decide) (by decide)).trans u.crc,
      fun i hi => (fl i).trans (u.flags i hi), u.data, fun he => bits (u.bits he)⟩

end Bzip2.Bridge.Fn.BZ2_bzCompress

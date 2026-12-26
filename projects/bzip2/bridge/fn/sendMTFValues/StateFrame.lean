import fn.sendMTFValues.State
import Bzip2.Bridge.Proofs.Stack

/-!
# `sendMTFValues`: what a section keeps

The facts of a cut (`AtCut`) read the objects of the call at a few places only. So a run that
changes other bytes keeps them (`AtCut.unchanged`), in particular the first two sections
(`AtCut.of_chooseWrites`, `AtCut.of_codeWrites`), and `Chosen` survives the second
(`Chosen.of_codeWrites`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- A run that leaves `Unchanged` memory leaves the same live stack objects. -/
theorem Unchanged.same {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') :
    Mem.Same m m' := by
  refine ⟨h.size_le, fun b => ?_⟩
  unfold Mem.stackSize
  rcases Nat.lt_or_ge b m.size with hb | hb
  · have hm : m[b]? = some m[b] := by simp [hb]
    obtain ⟨bs, h1, h2, -⟩ := h.old b _ hm
    rw [h1, hm]
    simp only [h2]
  · rw [Array.getElem?_eq_none hb]
    cases e : m'[b]? with
    | none => rfl
    | some o => simp [h.new b o hb e]

theorem Unchanged.stackRoom {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') {E : Env}
    {X : Nat} (hs : StackRoom E m X) : StackRoom E m' X :=
  hs.of_same h.same

theorem Unchanged.local {W : Nat → Nat → Prop} {m m' : Mem} (h : Unchanged W m m') {b n : Nat}
    (hl : Local m b n) : Local m' b n := by
  obtain ⟨o, ho, h1, h2, h3, h4⟩ := hl
  obtain ⟨bs, a1, a2, -⟩ := h.old b o ho
  exact ⟨_, a1, h1, h2, h3, by simpa [a2] using h4⟩

/-- The bytes of the struct that `Inputs` reads: the pointers `mtfv` and `zbits`, `nInUse` and
`inUse`, `verbosity`, `nMTF` and `mtfFreq`. None of the three sections writes them. -/
def ReadByte (c : Call) (i : Nat) : Prop :=
  (c.so + 72 ≤ i ∧ i < c.so + 88) ∨ (c.so + 124 ≤ i ∧ i < c.so + 384) ∨
    (c.so + 656 ≤ i ∧ i < c.so + 660) ∨ (c.so + 668 ≤ i ∧ i < c.so + 1704)

theorem Inputs.unchanged {W : Nat → Nat → Prop} {m m' : Mem} {c : Call} (h : Inputs m c)
    (u : Unchanged W m m') (hs : ∀ i, ReadByte c i → ¬ W c.sb i) (hv : ∀ i, ¬ W c.vb i) :
    Inputs m' c := by
  have sb := h.s_obj.lt
  have vb := h.v_obj.lt
  have rs : ∀ off n, (∀ i, off ≤ i → i < off + n → ReadByte c i) →
      readBytes (bytesOf m' c.sb) off n = readBytes (bytesOf m c.sb) off n :=
    fun off n hr => u.read sb fun i h1 h2 => hs i (hr i h1 h2)
  have := h.nInUse_le
  have ha : c.alpha ≤ 258 := by unfold Call.alpha; omega
  exact
    { h with
      s_obj := u.obj8 h.s_obj
      v_obj := u.obj8 h.v_obj
      z_obj := u.obj8 h.z_obj
      mtfv_ptr := by
        rw [rs _ _ fun i h1 h2 => by unfold ReadByte; omega]; exact h.mtfv_ptr
      zbits_ptr := by
        rw [rs _ _ fun i h1 h2 => by unfold ReadByte; omega]; exact h.zbits_ptr
      nMTF_word := by
        rw [rs _ _ fun i h1 h2 => by unfold ReadByte; omega]; exact h.nMTF_word
      nInUse_word := by
        rw [rs _ _ fun i h1 h2 => by unfold ReadByte; omega]; exact h.nInUse_word
      verbosity_word := by
        rw [rs _ _ fun i h1 h2 => by unfold ReadByte; omega]; exact h.verbosity_word
      mtfv_bytes := fun i hi => by
        rw [u.read vb fun j _ _ => hv j]; exact h.mtfv_bytes i hi
      inUse_bytes := fun i hi => by
        rw [u.byte sb (hs _ (by unfold ReadByte; omega))]; exact h.inUse_bytes i hi
      mtfFreq_words := fun v hv' => by
        rw [rs _ _ fun i h1 h2 => by unfold ReadByte; omega]; exact h.mtfFreq_words v hv' }

/-- The bit writer is kept by a run that writes neither its fields nor `zbits[0..numZ)`. -/
theorem holds_unchanged {W : Nat → Nat → Prop} {m m' : Mem} {sb so zb zo : Nat} {Z : List UInt8}
    {buff : BitVec 32} {live : Nat} (h : bsW.Holds m sb so zb zo Z buff live)
    (u : Unchanged W m m')
    (hs : ∀ i, (so + 80 ≤ i ∧ i < so + 88) ∨ (so + 116 ≤ i ∧ i < so + 120) ∨
      (so + 640 ≤ i ∧ i < so + 648) → ¬ W sb i)
    (hz : ∀ i, zo ≤ i → i < zo + Z.length → ¬ W zb i) :
    bsW.Holds m' sb so zb zo Z buff live := by
  obtain ⟨⟨os, ho, hsz, h1, h2, h3, h4⟩, ⟨oz, hz', hzs, hzb⟩⟩ := h
  obtain ⟨bs, a1, a2, a3⟩ := u.old sb os ho
  obtain ⟨bz, b1, b2, b3⟩ := u.old zb oz hz'
  have r : ∀ off n, (∀ i, off ≤ i → i < off + n → ¬ W sb i) →
      readBytes bs off n = readBytes os.bytes off n :=
    fun off n hr => readBytes_ext a2 fun i x y => a3 i (hr i x y)
  refine ⟨⟨_, a1, by simpa [a2] using hsz, ?_, ?_, ?_, ?_⟩, ⟨_, b1, by simpa [b2] using hzs, ?_⟩⟩
  · exact (r _ _ fun i x y => hs i (by omega)).trans h1
  · exact (r _ _ fun i x y => hs i (by omega)).trans h2
  · exact (r _ _ fun i x y => hs i (by omega)).trans h3
  · exact (r _ _ fun i x y => hs i (by omega)).trans h4
  · intro i hi
    exact (b3 _ (hz _ (by omega) (by omega))).trans (hzb i hi)

theorem Room.unchanged {W : Nat → Nat → Prop} {m m' : Mem} {c : Call} (h : Room m c)
    (u : Unchanged W m m') (hz : c.zb < m.size) : Room m' c :=
  ⟨by rw [u.size_bytesOf hz]; exact h.fits, h.lt⟩

/-- **The frame of a cut.** A run that writes no byte `Hyps` reads keeps every
fact of a cut. -/
theorem AtCut.unchanged {W : Nat → Nat → Prop} {E : Env} {c : Call} {st : Nat} {m m' : Mem}
    (h : AtCut E c st m) (u : Unchanged W m m')
    (hs : ∀ i, ReadByte c i ∨ (c.so + 116 ≤ i ∧ i < c.so + 120) ∨
      (c.so + 640 ≤ i ∧ i < c.so + 648) → ¬ W c.sb i)
    (hv : ∀ i, ¬ W c.vb i)
    (hz : ∀ i, c.zo ≤ i → i < c.zo + c.Z.length → ¬ W c.zb i) : AtCut E c st m' where
  hyps :=
    { h.hyps.toInputs.unchanged u (fun i hi => hs i (Or.inl hi)) hv with
      writer := holds_unchanged h.hyps.writer u
        (fun i hi => hs i (by unfold ReadByte; omega)) hz }
  room := h.room.unchanged u h.hyps.z_obj.lt
  locals :=
    { h.locals with
      cost := u.local h.locals.cost
      fave := u.local h.locals.fave
      pos := u.local h.locals.pos
      inUse16 := u.local h.locals.inUse16 }
  stack := u.stackRoom h.stack

theorem AtCut.of_chooseWrites {E : Env} {c : Call} {st : Nat} {m m' : Mem} (h : AtCut E c st m)
    (u : Unchanged (chooseWrites c st) m m') : AtCut E c st m' := by
  have h1 := h.locals.s_lt
  have h2 := h.locals.v_lt
  have h3 := h.locals.z_lt
  have h4 := h.hyps.v_ne
  have h5 := h.hyps.z_ne
  refine h.unchanged u ?_ ?_ ?_
  · intro i hi
    unfold ReadByte at hi
    unfold chooseWrites InField
    omega
  · intro i
    unfold chooseWrites InField
    omega
  · intro i _ _
    unfold chooseWrites InField
    omega

theorem AtCut.of_codeWrites {E : Env} {c : Call} {st : Nat} {m m' : Mem} (h : AtCut E c st m)
    (u : Unchanged (codeWrites c st) m m') : AtCut E c st m' := by
  have h1 := h.locals.s_lt
  have h2 := h.locals.v_lt
  have h3 := h.locals.z_lt
  have h4 := h.hyps.v_ne
  have h5 := h.hyps.z_ne
  refine h.unchanged u ?_ ?_ ?_
  · intro i hi
    unfold ReadByte at hi
    unfold codeWrites InField
    omega
  · intro i
    unfold codeWrites InField
    omega
  · intro i _ _
    unfold codeWrites InField
    omega

/-- The second section keeps `len` and `selector`. -/
theorem Chosen.of_codeWrites {E : Env} {c : Call} {st : Nat} {m m' : Mem} (hc : Chosen m c)
    (h : AtCut E c st m) (u : Unchanged (codeWrites c st) m m') : Chosen m' c := by
  have hsb := h.hyps.s_obj.lt
  have h1 := h.locals.s_lt
  have hg := nGroups_bounds c
  have ha : c.alpha ≤ 258 := by
    have := h.hyps.nInUse_le
    unfold Call.alpha
    omega
  have hn : c.nSelectors ≤ 18002 := by
    have := h.hyps.nMTF_le
    unfold Call.nSelectors
    omega
  refine { hc with len_bytes := ?_, selector_bytes := ?_ }
  · intro t ht v hv
    rw [u.byte hsb (by unfold codeWrites InField; omega)]
    exact hc.len_bytes t ht v hv
  · intro i hi
    rw [u.byte hsb (by unfold codeWrites InField; omega)]
    exact hc.selector_bytes i hi

end Bzip2.Bridge.Fn.sendMTFValues

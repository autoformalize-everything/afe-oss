import fn.handle_compress.State

/-!
# The call of `BZ2_compressBlock` (`bzlib.c:386-387`, `391-392`)

`close_hyps` is the callee's precondition, and `good_close` says that the memory it leaves, once
`s->state` is `BZ_S_OUTPUT`, is `Good` for the Oracle's `compressBlock`.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Leaves Frame Changed Reshaped withState
  outputting callArgs)

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat} {m0 m m' : Mem}
  {s : State} {used : Nat} {out : ByteArray} {os ob : Obj}

/-- `BZ2_compressBlock`'s precondition. -/
theorem close_hyps (g : Good E L B input A m0 s used out m) (hi : s.outputting = false) :
    BZ2_compressBlock.Hyps E (L.moved used out.size) s m :=
  ⟨g.rep, g.inv, hi, g.setting.caller _ _⟩

/-- Closing keeps every object of the caller, with its size, kind, flags and address. -/
theorem close_shape {n : Nat} (ap : BZ2_compressBlock.Apart L) (f : Frame L m m')
    (c : Changed L s n m m') (b : Nat) (o : Obj) (h : m[b]? = some o) :
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size := by
  have hb := bsW.lt_size_of_get? h
  have h1 := ap.other L.arr1.block (by simp)
  have h2 := ap.other L.ftab.block (by simp)
  by_cases hn : 0 < s.rl.block.size
  · have e := (c.full hn).edited
    by_cases b1 : b = L.state.block
    · subst b1
      obtain ⟨a, k1, k2, -⟩ := e.state o h
      exact ⟨a, k1, k2⟩
    by_cases b2 : b = L.arr1.block
    · subst b2
      exact e.arr1 o h
    by_cases b3 : b = L.arr2.block
    · subst b3
      obtain ⟨a, k1, k2, -⟩ := e.arr2 o h
      exact ⟨a, k1, k2⟩
    by_cases b4 : b = L.ftab.block
    · subst b4
      exact e.ftab o h
    · exact ⟨o.bytes, (f.other b hb b1 b2 b3 b4).trans h, rfl⟩
  · have e := c.empty (by omega)
    by_cases b1 : b = L.state.block
    · subst b1
      obtain ⟨a, k1, k2, -⟩ := e.state o h
      exact ⟨a, k1, k2⟩
    by_cases b3 : b = L.arr2.block
    · subst b3
      obtain ⟨a, k1, k2, -⟩ := e.arr2 o h
      exact ⟨a, k1, k2⟩
    · exact ⟨o.bytes, (e.other b b1 b3).trans h, rfl⟩

/-- **The memory `BZ2_compressBlock` and `s->state = BZ_S_OUTPUT` leave.** -/
theorem good_close (g : Good E L B input A m0 s used out m) (W : Windows E.glob L B input A m0)
    (hi : s.outputting = false) {v : BitVec 8}
    (hl : (v != 0) = true → s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true)
    (hrun : (E.call "BZ2_compressBlock" (callArgs L v)).run m = .ok (.void, m'))
    (hc : Leaves E.glob (L.moved used out.size) s (v != 0) (closeBlock s.level s.workFactor
      s.blockNo s.combinedCRC s.bits s.rl (v != 0)) m' os ob)
    (f : Frame L m m') {n : Nat} (c : Changed (L.moved used out.size) s n m m') :
    Good E L B input A m0 (s.compressBlock (v != 0)) used out
      (withState m' L os (outputting L os.bytes)) := by
  obtain ⟨p, q, r⟩ := g.rep
  have ap := apart_of r.apart
  have hs : m'[L.state.block]? = some os := hc.state
  have hzs : (outputting L os.bytes).size = os.bytes.size := bsW.writeBytes_size _ _ _
  have ne (b : Nat) (h : b ≠ L.state.block) :
      (withState m' L os (outputting L os.bytes))[b]? = m'[b]? :=
    copy_input_until_stop.get?_set!_ne h
  have eq : (withState m' L os (outputting L os.bytes))[L.state.block]? =
      some { os with bytes := outputting L os.bytes } :=
    copy_input_until_stop.get?_set!_eq hs
  have hsh := close_shape (L := L.moved used out.size) r.apart ⟨f.other, f.same, f.clean⟩ c
  have hR : Reshaped m' (withState m' L os (outputting L os.bytes)) := by
    refine ⟨by simp [withState], fun b o h => ?_⟩
    by_cases h1 : b = L.state.block
    · subst h1
      rw [hs] at h
      obtain rfl := Option.some.inj h
      exact ⟨_, eq, hzs⟩
    · exact ⟨o.bytes, (ne b h1).trans h, rfl⟩
  have hG : Grows E L m (withState m' L os (outputting L os.bytes)) :=
    (Grows.refl.close v hrun).bytes hR
  have a2 := ap.other L.ftab.block (by simp)
  exact {
    rep := ⟨_, _, hc.rep r.apart g.inv hl⟩
    inv := hc.inv g.inv (Inv.pos_zero g.inv hi)
    mode := g.mode
    moved := g.moved.own W (stream_not_own ap)
      (fun b o h => by
        obtain ⟨a, e, z⟩ := hsh b o h
        obtain ⟨a', e', z'⟩ := hR.2 b _ e
        exact ⟨a', e', z'.trans z⟩)
      (fun b hb nb => by
        simp only [Own, not_or] at nb
        exact (ne b nb.1).trans (f.other b hb nb.1 nb.2.1 nb.2.2.1 nb.2.2.2))
      (f.same.trans (Reshaped.same hR))
    grows := g.grows.trans hG
    setting := g.setting.later hG
      (fun o h => f.clean o ((ne _ a2.1).symm.trans h))
      (fun b _ _ nb _ hb => by
        simp only [Own, not_or] at nb
        exact (ne b nb.1).trans (f.other b hb nb.1 nb.2.1 nb.2.2.1 nb.2.2.2)) }

end

end Bzip2.Bridge.Fn.handle_compress

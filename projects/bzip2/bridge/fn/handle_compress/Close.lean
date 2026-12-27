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
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Leaves Frame Changed Reshaped Grown SortDead
  withState outputting)

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat}
  {s0 : State} {m0 m m' : Mem} {s : State} {used : Nat} {out : ByteArray} {os ob : Obj}

/-- `BZ2_compressBlock`'s precondition. -/
theorem close_hyps (g : Good E L B input A s0 m0 s used out m) (hi : s.outputting = false)
    (hd : SortDead E (E.call "BZ2_blockSort")) :
    BZ2_compressBlock.Hyps E (L.moved used out.size) s m :=
  ⟨g.rep, g.inv, hi, g.setting.caller hd _ _⟩

/-- **The memory `BZ2_compressBlock` and `s->state = BZ_S_OUTPUT` leave.** -/
theorem good_close (g : Good E L B input A s0 m0 s used out m) (W : Windows E.glob L B input A m0)
    (hi : s.outputting = false) {v : BitVec 8}
    (hl : (v != 0) = true → s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true)
    (why : nblockMax s.level ≤ s.rl.block.size ∨ (s.mode ≠ .running ∧ s.availInExpect = 0))
    (hc : Leaves E.glob (L.moved used out.size) s (v != 0) (closeBlock s.level s.workFactor
      s.blockNo s.combinedCRC s.bits s.rl (v != 0)) m' os ob)
    (f : Frame L m m') (c : Changed (L.moved used out.size) s (closeBlock s.level s.workFactor
      s.blockNo s.combinedCRC s.bits s.rl (v != 0)).zbits.size m m') (gr : Grown m m') :
    Good E L B input A s0 m0 (s.compressBlock (v != 0)) used out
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
  have hR : Reshaped m' (withState m' L os (outputting L os.bytes)) := by
    refine ⟨by simp [withState], fun b o h => ?_⟩
    by_cases h1 : b = L.state.block
    · subst h1
      rw [hs] at h
      obtain rfl := Option.some.inj h
      exact ⟨_, eq, hzs⟩
    · exact ⟨o.bytes, (ne b h1).trans h, rfl⟩
  have hG : Grown m (withState m' L os (outputting L os.bytes)) := gr.trans hR.grown
  have hc1 : closings (s.compressBlock (v != 0)) = closings s + 1 := by
    simp [closings, State.compressBlock, hi]
  have a2 := ap.other L.ftab.block (by simp)
  exact {
    rep := ⟨_, _, hc.rep r.apart g.inv hl⟩
    inv := hc.inv g.inv (Inv.pos_zero g.inv hi)
    mode := g.mode
    moved := g.moved.own W (stream_not_own ap)
      hG.old
      (fun b hb nb => by
        simp only [Own, not_or] at nb
        exact (ne b nb.1).trans (f.other b hb nb.1 nb.2.1 nb.2.2.1 nb.2.2.2))
      (f.same.trans (Reshaped.same hR))
    grown := g.grown.trans hG
    trace := g.trace.tail (.close (v != 0) hi why hc f c)
    closed := by have := g.closed; omega
    kept := fun e => by have := g.closed; omega
    setting := g.setting.later hG
      (fun o h => f.clean o ((ne _ a2.1).symm.trans h))
      (fun b _ _ nb _ hb => by
        simp only [Own, not_or] at nb
        exact (ne b nb.1).trans (f.other b hb nb.1 nb.2.1 nb.2.2.1 nb.2.2.2)) }

end

end Bzip2.Bridge.Fn.handle_compress

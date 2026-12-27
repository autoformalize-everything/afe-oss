import fn.BZ2_bzCompress.Flow
import fn.handle_compress.EndToEnd

/-! One complete call of BZ2_bzCompress (bzlib.c:407-464).
The last theorem connects the bytes handed out by successive calls to
the format specification, via the Oracle's step_spec. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Action Status Alloc)
open Bzip2.Oracle.Stream.Compress (State Mode)
open BZ2_compressBlock (Layout Rep Inv Grown modeCode)
open handle_compress (Buffers Windows Setting Moved Own)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Step (callOf step_eq step_spec)
open handle_compress (Written valid_of_fin)

/-- A stream at a call boundary, with fresh windows. The block number
bound excludes signed overflow in the increment at bzlib.c:125. -/
structure Hyps (E : Env) (L : Layout) (B : Buffers) (s : State) (v : BitVec 32)
    (input : ByteArray) (A : Nat) (m : Mem) : Prop where
  ready : Ready E L s m
  windows : Windows E.glob L B input A m
  number : (callOf s (action v) input A).2.2.2.blockNo < 2 ^ 31

abbrev Answer := Bzip2.Oracle.Stream.Step × State × Alloc

/-- No allocation or free. In addition to preserving the caller's logical
allocation count and failure schedule, the set of live objects is identical. -/
def live (m : Mem) (b : Nat) := ∃ o : Obj, m[b]? = some o ∧ o.live = true

theorem same_live {m m' : Mem} (g : Grown m m') (b : Nat) : live m b ↔ live m' b := by
  constructor
  · rintro ⟨o, e, hl⟩
    obtain ⟨_, e', _⟩ := g.old b o e
    exact ⟨_, e', hl⟩
  · rintro ⟨o, e, hl⟩
    by_cases h : b < m.size
    · have hb := Array.getElem?_eq_getElem h
      obtain ⟨_, e', _⟩ := g.old b _ hb
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ⟨_, hb, hl⟩
    · rw [g.new _ _ (by omega) e] at hl
      contradiction

structure Leaves (E : Env) (L : Layout) (B : Buffers) (s : State) (v : BitVec 32)
    (input : ByteArray) (A : Nat) (alloc : Alloc) (m : Mem) (r : Answer) (m' : Mem) : Prop where
  post : Post E L B input A (action v) s m
    (r.1.status, r.1.consumed, r.1.produced, r.2.1) m'
  teardown : BZ2_compressBlock.EndFields (L.moved r.1.consumed r.1.produced.size) m'
  objects : ∀ b, live m b ↔ live m' b
  count : r.1.allocs = alloc.live
  allocator : r.2.2 = alloc

/-- The longest path has three pointer checks followed by at most twelve
blocks from preswitch through the return. Callee fuel belongs to E.call. -/
def fuelBound : Nat := 15

theorem BZ2_bzCompress_refines (E : Env)
    (hc : handle_compress.Spec E (E.call "handle_compress"))
    (he : isempty_RL.Spec E (E.call "isempty_RL"))
    (L : Layout) (B : Buffers) (s : State) (v : BitVec 32) (input : ByteArray) (A : Nat)
    (alloc : Alloc) (m : Mem) (hs : StackRoom E m 5312) (h : Hyps E L B s v input A m) :
    ∃ r, r = Bzip2.Oracle.Stream.Compress.step s (action v) input A alloc ∧
      ∃ m', Leaves E L B s v input A alloc m r m' ∧
        ∀ fuel, (lifted E (fuel + fuelBound) L.stream.ptr v).run m =
          .ok (code r.1.status, m') := by
  obtain ⟨m', post, run⟩ := switch_call ⟨hc, he⟩ h.ready h.windows hs v h.number
  obtain ⟨_, _, rep⟩ := h.ready.rep
  have front := checked E (z := L.stream) (s := L.state) rep.endFields.state rep.endFields.back v
  refine ⟨_, rfl, m', ⟨?_, ?_, same_live post.grown, rfl, rfl⟩, fun fuel => ?_⟩
  · rw [step_eq]
    exact post
  · exact post.endFields
  · exact (front (fuel + 12)).trans (run fuel)

theorem BZ2_bzCompress_safe (E : Env)
    (hc : handle_compress.Spec E (E.call "handle_compress"))
    (he : isempty_RL.Spec E (E.call "isempty_RL"))
    (L : Layout) (B : Buffers) (s : State) (v : BitVec 32) (input : ByteArray) (A : Nat)
    (m : Mem) (hs : StackRoom E m 5312) (h : Hyps E L B s v input A m) :
    ∀ fuel, ∃ v' m', (lifted E (fuel + fuelBound) L.stream.ptr v).run m = .ok (v', m') := by
  obtain ⟨_, _, _, _, run⟩ := BZ2_bzCompress_refines E hc he L B s v input A {} m hs h
  exact fun fuel => ⟨_, _, run fuel⟩

/-- P and O are the input consumed and output handed out before this call.
Every status preserves the streaming invariant. At stream end the actual
output accumulated across calls decodes to all the input consumed. -/
theorem BZ2_bzCompress_spec (E : Env)
    (hc : handle_compress.Spec E (E.call "handle_compress"))
    (he : isempty_RL.Spec E (E.call "isempty_RL"))
    (L : Layout) (B : Buffers) (s : State) (v : BitVec 32) (input : ByteArray) (A : Nat)
    (alloc : Alloc) (m : Mem) (hs : StackRoom E m 5312) (h : Hyps E L B s v input A m)
    (P O : List UInt8) (hw : Written s P O) :
    ∃ r, r = Bzip2.Oracle.Stream.Compress.step s (action v) input A alloc ∧
      ∃ m', Leaves E L B s v input A alloc m r m' ∧
        (∀ fuel, (lifted E (fuel + fuelBound) L.stream.ptr v).run m =
          .ok (code r.1.status, m')) ∧
        Written r.2.1 (P ++ input.data.toList.take r.1.consumed)
          (O ++ r.1.produced.data.toList) ∧
        (r.1.status = .streamEnd → Bzip2.Spec.Format.ValidCompression s.level
          (P ++ input.data.toList.take r.1.consumed) (O ++ r.1.produced.data.toList)) := by
  obtain ⟨r, e, m', post, run⟩ := BZ2_bzCompress_refines E hc he L B s v input A alloc m hs h
  obtain ⟨bs, fin, inv⟩ := hw
  have ok := step_spec inv h.ready.room (action v) input A alloc
  rw [← e] at ok
  obtain ⟨_, bs', fin', inv', _, endOf⟩ := ok
  dsimp only at inv' endOf
  refine ⟨r, e, m', post, run, ⟨bs', fin', ?_⟩, fun last => ?_⟩
  · rw [inv'.level, inv'.workFactor]
    exact inv'
  · obtain ⟨rfl, empty⟩ := endOf last
    exact valid_of_fin inv' empty

end Bzip2.Bridge.Fn.BZ2_bzCompress

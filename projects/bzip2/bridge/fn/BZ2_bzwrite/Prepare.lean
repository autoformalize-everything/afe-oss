import fn.BZ2_bzwrite.Spec

/-! # Meeting the callee's preconditions after allocating `bzerr` -/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib AgreeOn)
open BZ2_bzWrite (Able)
open BZ2_bzWriteOpen (WriteRep objects)
open BZ2_bzCompressInit (field)

variable {E : Env} {Lb : Lib} {m : Mem} {a : Args}
  {h : Oracle.Stdio.Handle} {w : Oracle.Stdio.Writer}

theorem fresh_apart (hc : Callees E Lb) (hr : Lb.Ready m) :
    ∀ i, ¬ Lb.Own (inside E m) m.size i := by
  obtain ⟨-, own, -⟩ := hc.frame hr (AgreeOn.push m (slot E m))
  intro i
  rw [inside, own]
  exact fun ho => (Nat.lt_irrefl _) (hc.own_lt hr ho)

theorem old_object (r : WriteRep E Lb a.L a.f h w m) {b : Nat}
    (hb : b ∈ objects a.L) : b < m.size := by
  obtain ⟨_, ho⟩ := r.present b hb
  exact Stdio.lt_size ho

/-- The workspace and the sort table are both older than the local integer. -/
theorem prepare_able (r : WriteRep E Lb a.L a.f h w m) (ab : Able E a.L w m) :
    Able E a.L w (inside E m) ∧
    ∀ e o, (a.inner m).err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o := by
  refine ⟨ab.keep (inside_old (old_object r (BZ2_bzWrite.block_object
    (BZ2_bzWrite.ftab_mem a.L)))) (fun _ _ _ hk => inside_old hk), ?_⟩
  obtain ⟨kg, ob, hg, ho, -⟩ := ab.incs
  intro e o he eq
  cases Option.some.inj he
  rw [hg] at eq
  exact (Stdio.lt_size ho).ne (Ptr.mem.inj eq).1

/-- All requirements on the caller's memory transfer to the call at bzlib.c:1499.
Freshness discharges the new separation obligations. -/
theorem prepare (hc : Callees E Lb) (p : Pre E Lb m a) :
    BZ2_bzWrite.Pre E Lb (inside E m) (a.inner m) := by
  obtain ⟨ready, own, -⟩ := hc.frame p.ready (AgreeOn.push m (slot E m))
  refine ⟨ready, ?_, inside_usable p.usable, p.null, ?_, ?_, ?_, ?_⟩
  · intro e he
    cases Option.some.inj he
    exact ⟨⟨rfl, slot E m, inside_slot, rfl, rfl, by simp [slot]⟩,
      fun i _ _ => fresh_apart hc p.ready i⟩
  · intro hn
    obtain ⟨x, ad, hx, had⟩ := p.placed hn
    have hb := Stdio.lt_size hx
    refine ⟨⟨x, ad, (inside_old hb).trans hx, had⟩, fun e he => ?_⟩
    cases Option.some.inj he
    exact hb.ne'
  · intro h w hh hw
    have r := p.write h w hh hw
    refine ⟨r.frame hc.toCallees.toFramed (AgreeOn.push _ _), fun e he hb => ?_⟩
    cases Option.some.inj he
    exact (Nat.lt_irrefl _) (old_object r hb)
  · intro h s hh hs
    have r := p.read h s hh hs
    obtain ⟨al, x, hx, rest⟩ := r.region
    have eq := inside_old (E := E) (Stdio.lt_size hx)
    refine ⟨⟨al, x, eq.trans hx, rest⟩, ?_, ?_⟩
    · change field (inside E m) ⟨a.L.stream.block, 0⟩ 5012 1 = _
      unfold field
      rw [eq]
      exact r.writing
    · rw [inside, own]
      exact r.apart
  · intro h w c hl
    have i := p.loop h w c hl
    obtain ⟨ab, he⟩ := prepare_able (p.write h w hl.handle hl.strm) i.able
    refine ⟨ab, i.ptr, i.size, ⟨?_, ?_⟩, i.apart, ?_, he, i.number, i.fits⟩
    · intro hpos
      obtain ⟨x, hx, rest⟩ := i.src.bytes hpos
      exact ⟨x, (inside_old (Stdio.lt_size hx)).trans hx, rest⟩
    · rw [inside, own]
      exact i.src.apart
    · intro e he eq
      have hu := p.usable
      rw [i.ptr] at hu
      obtain ⟨x, hx, -⟩ := hu
      cases Option.some.inj he
      exact absurd eq (Stdio.lt_size hx).ne'

end Bzip2.Bridge.Fn.BZ2_bzwrite

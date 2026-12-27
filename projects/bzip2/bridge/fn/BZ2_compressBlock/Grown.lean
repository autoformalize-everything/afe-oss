import fn.BZ2_compressBlock.Scratch

/-! # The objects a closing adds, and where the next stack object goes

`generateMTFValues` puts its array `yy` on the stack (`compress.c:122`) in the memory that
`BZ2_blockSort` leaves, and takes its address, so `yy` has to lie in the address space
(`generateMTFValues.Hyps.fits`). Where a placement puts `yy` depends on the live objects. This file
says what is known of them.

* `Grown`: every object of the caller is there, with its size, kind, flags and address, and the
  objects that were added are dead.
* `SortCall`: a call of `BZ2_blockSort` that its `Spec` speaks of, with what the `Spec` gives.
* `SortDead`: such a call adds only dead objects. **`BZ2_blockSort.Spec` does not say it**: its
  `Post` describes the caller's objects, and `Mem.Same` the live stack objects, so a live object
  of another kind may be new. `fallbackSort.Spec`, on which `BZ2_blockSort`'s proof rests, does not
  say it either. `mainSort.Spec` and `fallbackQSort3.Spec` do. The lifted sorts allocate nothing but
  their `alloca`s, and the only external function they call is `fprintf`, which needs a verbosity
  of 2 or more. It is not proved here. `Example.lean` checks it on runs.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge

/-- The objects of `m` are those of `m'`, with the same sizes, kinds, flags and addresses. -/
def Reshaped (m m' : Mem) : Prop :=
  m'.size = m.size ∧ ∀ (b : Nat) (o : Obj), m[b]? = some o →
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size

/-- `m'` has the objects of `m`, with the same sizes, kinds, flags and addresses. What else it has
is dead. -/
structure Grown (m m' : Mem) : Prop where
  old : ∀ (b : Nat) (o : Obj), m[b]? = some o →
    ∃ a : Array Byte, m'[b]? = some { o with bytes := a } ∧ a.size = o.bytes.size
  new : ∀ (b : Nat) (o : Obj), m.size ≤ b → m'[b]? = some o → o.live = false

theorem Reshaped.grown {m m' : Mem} (h : Reshaped m m') : Grown m m' where
  old := h.2
  new b o hb ho := by
    have := bsW.lt_size_of_get? ho
    rw [h.1] at this
    omega

theorem Grown.refl (m : Mem) : Grown m m := Reshaped.grown ⟨rfl, fun _ o h => ⟨o.bytes, h, rfl⟩⟩

theorem Grown.trans {m m1 m2 : Mem} (h : Grown m m1) (h' : Grown m1 m2) : Grown m m2 where
  old b o ho := by
    obtain ⟨a, e, z⟩ := h.old b o ho
    obtain ⟨a', e', z'⟩ := h'.old b _ e
    exact ⟨a', e', z'.trans z⟩
  new b o hb ho := by
    by_cases h1 : b < m1.size
    · obtain ⟨a, e, -⟩ := h'.old b _ (Array.getElem?_eq_getElem h1)
      rw [ho] at e
      cases e
      exact h.new b m1[b] hb (Array.getElem?_eq_getElem h1)
    · exact h'.new b o (by omega) ho

/-- `call` runs `BZ2_blockSort (s)` from `m1` to `m2`, `s` being object `sb`, where its `Spec`
speaks of the call: `m1` has room and meets `Pre`, and `m2` meets `Post`. -/
def SortCall (E : Env) (call : List Val → M Val) (sb : Nat) (m1 m2 : Mem) : Prop :=
  StackRoom E m1 4704 ∧
    (∃ (pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (wf : Nat) (verb : BitVec 32),
      BZ2_blockSort.Pre E.glob m1 sb pb bb fb s op ob oh w wf verb ∧
      BZ2_blockSort.Post m1 sb pb bb fb s op ob oh w wf m2) ∧
    (call [.ptr (.mem sb 0)]).run m1 = .ok (.void, m2)

/-- The objects that such a call adds are dead: its frame, and those of its callees. -/
def SortDead (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (sb : Nat) (m1 m2 : Mem), SortCall E call sb m1 m2 →
    ∀ (b : Nat) (o : Obj), m1.size ≤ b → m2[b]? = some o → o.live = false

/-- With `SortDead`, the sort leaves the caller's live objects and no other. -/
theorem SortCall.grown {E : Env} {call : List Val → M Val} {sb : Nat} {m1 m2 : Mem}
    (h : SortCall E call sb m1 m2) (d : SortDead E call) : Grown m1 m2 where
  new := d sb m1 m2 h
  old b o ho := by
    obtain ⟨-, ⟨pb, bb, fb, s, op, ob, oh, w, wf, verb, p, q⟩, -⟩ := h
    by_cases h1 : b = sb
    · subst h1
      obtain ⟨S, e, z, -⟩ := q.origPtr
      obtain rfl := Option.some.inj (p.s_obj.symm.trans ho)
      exact ⟨S, e, z.1⟩
    by_cases h2 : b = pb
    · subst h2
      obtain ⟨P, -, e, z, -⟩ := q.ptr
      obtain rfl := Option.some.inj (p.p_obj.symm.trans ho)
      exact ⟨P, e, z⟩
    by_cases h3 : b = bb
    · subst h3
      obtain ⟨K, e, z, -⟩ := q.block
      obtain rfl := Option.some.inj (p.b_obj.symm.trans ho)
      exact ⟨K, e, z⟩
    by_cases h4 : b = fb
    · subst h4
      obtain ⟨F, e, z, -⟩ := q.ftab
      obtain rfl := Option.some.inj (p.h_obj.symm.trans ho)
      exact ⟨F, e, z⟩
    · exact ⟨o.bytes, (q.other b (bsW.lt_size_of_get? ho) h1 h2 h3 h4).trans ho, rfl⟩

end Bzip2.Bridge.Fn.BZ2_compressBlock

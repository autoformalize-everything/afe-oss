import fn.bzopen_or_bzdopen.Proof

/-!
# What a caller may assume of `bzopen_or_bzdopen`

`bzopen_or_bzdopen (path, fd, mode, open_mode)` (`bzlib.c:1386-1454`) is the Oracle's
`Stdio.openMode`, for every mode string and both ways to open.

* `bzopen_or_bzdopen_refines` (L3): from `Pre`, in an environment that meets the contract of C's
  stdio and in which the two inner opens meet their own `Spec`s, the lifted function returns within
  `fuelBound` of its own blocks, with what `Post` says of the Oracle's answer.
* `bzopen_or_bzdopen_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`. A run with a given fuel ends only for mode strings up
  to some length, so `Spec` has a bound on it.
* `mode_string`: the string that `fopen` or `fdopen` gets is `"rb"` or `"wb"`, and `mode2` has room
  for it.
* `alloc_exists`: whatever `malloc` does, there is an Oracle allocator that `Pre` accepts.

`Pre` and `Post` are in `Contract.lean`.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (openMode)

/-- **`bzopen_or_bzdopen` refines the Oracle's `openMode`**, on every return. -/
theorem bzopen_or_bzdopen_refines (E : Env) (L : Lib) (hc : Contract E L)
    (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n))
    (readOpen : BZ2_bzReadOpen.Spec E (E.call "BZ2_bzReadOpen"))
    (writeOpen : BZ2_bzWriteOpen.Spec E (E.call "BZ2_bzWriteOpen")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5040) (pre : Pre E L ok place m a) :
    ∃ p m', (∃ k ≤ fuelBound a, ∀ fuel, (lifted E (fuel + k) a.pathPtr (Bits.ofBitVec a.fd)
        a.modePtr (Bits.ofBitVec a.openMode)).run m = .ok (p, m')) ∧
      Post E L m a (openMode a.host (a.path.map text) (a.mode.map text) (a.openMode != 0) a.alloc)
        p m' :=
  refines (.of_contract hc) heap readOpen writeOpen m a hs pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem bzopen_or_bzdopen_safe (E : Env) (L : Lib) (hc : Contract E L)
    (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (heap : BZ2_bzWriteOpen.Heap E ok fun m n => some (place m n))
    (readOpen : BZ2_bzReadOpen.Spec E (E.call "BZ2_bzReadOpen"))
    (writeOpen : BZ2_bzWriteOpen.Spec E (E.call "BZ2_bzWriteOpen")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5040) (pre : Pre E L ok place m a) :
    ∃ k, ∀ fuel, ∃ p m', (lifted E (fuel + k) a.pathPtr (Bits.ofBitVec a.fd) a.modePtr
      (Bits.ofBitVec a.openMode)).run m = .ok (p, m') :=
  let ⟨p, m', ⟨k, _, run⟩, _⟩ :=
    bzopen_or_bzdopen_refines E L hc ok place heap readOpen writeOpen m a hs pre
  ⟨k, fun fuel => ⟨p, m', run fuel⟩⟩

/-- What a caller may assume of `E.call "bzopen_or_bzdopen"` for mode strings of at most `n` bytes,
with a C library that meets the clauses the function uses and an allocator that meets `Heap`. -/
def Spec (n : Nat) (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (L : Lib) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat), Callees E L →
    BZ2_bzWriteOpen.Heap E ok (fun m n => some (place m n)) →
    ∀ (m : Mem) (a : Args), (a.mode.getD []).length ≤ n → StackRoom E m 5040 →
      Pre E L ok place m a →
      ∃ (p : Ptr) (m' : Mem), (call a.vals).run m = .ok (.ptr p, m') ∧
        Post E L m a
          (openMode a.host (a.path.map text) (a.mode.map text) (a.openMode != 0) a.alloc) p m'

/-- **`entry` meets `Spec n`** with `5 * n + 13` blocks of fuel or more, given the two inner
opens'. -/
theorem entry_spec (E : Env) (readOpen : BZ2_bzReadOpen.Spec E (E.call "BZ2_bzReadOpen"))
    (writeOpen : BZ2_bzWriteOpen.Spec E (E.call "BZ2_bzWriteOpen")) (n fuel : Nat)
    (hfuel : 5 * n + 13 ≤ fuel) : Spec n E (entry E fuel) := by
  intro L ok place hc heap m a hn hs pre
  obtain ⟨p, m', ⟨k, hk, run⟩, post⟩ := refines hc heap readOpen writeOpen m a hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (by unfold fuelBound at hk; omega)] at e
  refine ⟨p, m', ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

/-- **The mode string of the inner call** (`bzlib.c:1420-1421`): when `fopen` or `fdopen` is called
(`choosing`), the third stack object, of 10 bytes, holds the C string `"wb"` if the Oracle reads a
mode that writes and `"rb"` if not. -/
theorem mode_string {E : Env} {L : Lib} (hc : Callees E L) {ok : Mem → Nat → Bool}
    {place : Mem → Nat → Nat} {m : Mem} {a : Args} (hs : StackRoom E m 5040) (mn : a.mode ≠ none)
    (pre : Pre E L ok place m a) :
    ∃ m3 x, (building E a).run m = .ok (.mem (m.size + 2) 0, m3) ∧ x.bytes.size = 10 ∧
      L.CStr m3 (m.size + 2) 0 x (if a.parsed.writing then [119, 98] else [114, 98]) := by
  obtain ⟨m1, en, -, entry⟩ := run_entry E m hs
  obtain ⟨s, h⟩ := Option.ne_none_iff_exists'.mp mn
  obtain ⟨m3, -, run, ⟨⟨x, hx, -, size⟩, -⟩, -⟩ := goes_building hc h pre en
  refine ⟨m3, x, ?_, size, ?_⟩
  · unfold building
    rw [h]
    exact (entry fun _ _ mode2 => do
      scan E s
      let _ ← callExt E "strcat" [.ptr mode2, .ptr (letter E a.parsed.writing)]
      let _ ← callExt E "strcat" [.ptr mode2, .ptr (E.glob "bzlib.c:.str.8")]
      pure mode2).trans (run _)
  · have e : a.dir.mode = if a.parsed.writing then [119, 98] else [114, 98] := by
      unfold Args.dir
      cases a.parsed.writing <;> rfl
    rw [← e]
    exact hx

/-- Whatever `malloc` does, there is an allocator of the Oracle's, with any number of allocations
live, that has its failure where `Pre.alloc` wants it. -/
theorem alloc_exists (E : Env) (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat) (m : Mem)
    (a : Args) (live n : Nat) : ∃ al, al.live = live ∧
      Pending n al (mallocFailure E ok place { a with alloc := al } m) :=
  ⟨⟨live, mallocFailure E ok place a m⟩, rfl, .inl rfl⟩

end Bzip2.Bridge.Fn.bzopen_or_bzdopen

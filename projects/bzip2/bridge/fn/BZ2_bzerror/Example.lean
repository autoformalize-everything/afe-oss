import fn.BZ2_bzerror.Spec
import fn.BZ2_bzerror.Stack
import fn.BZ2_bzReadOpen.Example

/-!
# `BZ2_bzerror` on a handle that `BZ2_bzReadOpen` opened

The C library is the one of `Bzip2/Bridge/Stdio/Model.lean`, and the globals are where
`globalMem` puts them. The caller has one object, a static `int` for `errnum`.

* `after_open`: when `BZ2_bzReadOpen` has opened `stdin`, what `BZ2_bzerror_reading` and
  `BZ2_bzerror_refines` assume holds. `opens` says that it does open one.
* The `#guard` runs the lifted code on a handle that the lifted `BZ2_bzReadOpen` opened, with each
  of the library's codes in `lastErr`, and compares `*errnum` and the string with the Oracle's.

`BZ2_bzerror_stack` has the bound 0, the least a bound can be. The environment of the runs has no
stack at all, so they return with exactly that room.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzerror.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Host Code readOpen bzerror)
open Bzip2.Oracle.Stream (Status)
open Bzip2.Bridge.Fn.BZ2_decompress (At)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (ReadRep fuelBound)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example (ample ample_heap ample_callees eb start_size)

/-! ## The preconditions can be met -/

/-- `errnum`, not yet set: a variable with static storage. -/
def intObj : Obj := { bytes := Array.replicate 4 .undef, kind := .global }

/-- The C library's memory for the host `H`, then the `int`. -/
def mem (H : Host) : Mem := (Meets.start H).push intObj

/-- The address of the `int`. -/
def err : Address := ⟨eb, 0⟩

theorem get_int (H : Host) : (mem H)[eb]? = some intObj := by
  unfold mem
  rw [Array.getElem?_push, ite_eq_left (start_size H).symm]

theorem get_start {H : Host} {b : Nat} {x : Obj} (h : (Meets.start H)[b]? = some x) :
    (mem H)[b]? = some x := by
  have := lt_size h
  unfold mem
  rw [Array.getElem?_push, ite_eq_right (by omega), h]

theorem at_mem (H : Host) : Model.At (mem H) (Meets.hostState H) :=
  have h := Meets.at_start H
  ⟨get_start h.stdin, get_start h.stdout, get_start h.ctype, get_start h.table,
    get_start h.state, h.two⟩

/-- The call `BZ2_bzReadOpen(NULL, stdin, 0, 0, NULL, 0)`. -/
def openArgs (H : Host) : BZ2_bzReadOpen.Args where
  err := none
  file := Model.stream 0
  oracleFile := some { H.stdin with std := true }
  verbosity := 0
  small := 0
  unused := .null
  ub := 0
  uo := 0
  bytes := none
  nUnused := 0
  alloc := {}

theorem open_pre (H : Host) (ho : H.stdin.closed = false) :
    BZ2_bzReadOpen.Pre ample Model.lib (mem H) (openArgs H) where
  err := by rintro b o ⟨⟩
  ready := ⟨_, at_mem H⟩
  null_file := by rintro ⟨⟩
  file := by
    rintro F ⟨⟩
    exact ⟨⟨_, 0, at_mem H, rfl, rfl, fun _ => by simp⟩, ho⟩
  null_unused := fun _ => rfl
  unused := by rintro _ ⟨⟩
  copied := by rintro _ ⟨⟩
  heap := fun _ _ m1 _ => BZ2_bzReadOpen.Mallocs.of_heap (ample_heap m1) rfl

/-- The Oracle's answer to that call. -/
def answer (H : Host) := readOpen (some { H.stdin with std := true }) 0 0 none 0 {}

/-- It is a handle, if the error indicator of `stdin` is not set. -/
theorem opens (H : Host) (hf : H.stdin.error = false) : ∃ h, (answer H).handle = some h := by
  unfold answer readOpen
  simp only [File.ferror, hf]
  exact ⟨_, rfl⟩

/-- Each global is at the base of its own object. -/
theorem glob_at : ∀ i : Fin Globals.all.length,
    ample.glob (Globals.all[i]).name = .mem i.val 0 := by
  decide

/-- **After `BZ2_bzReadOpen` has opened `stdin`**, `BZ2_bzerror` may be called on the handle with
the address of the `int`: `Pre` holds, and what `BZ2_bzerror_reading` assumes. -/
theorem after_open (init : BZ2_bzDecompressInit.Spec ample (ample.call "BZ2_bzDecompressInit"))
    (H : Host) (ho : H.stdin.closed = false) (hs : StackRoom ample (mem H) 0) :
    ∃ p m', (BZ2_bzReadOpen.entry ample fuelBound (openArgs H).vals).run (mem H) =
        .ok (.ptr p, m') ∧
      ∀ h, (answer H).handle = some h →
        Pre ample Model.lib p err h m' ∧ Local ample Model.lib err m' ∧
          ∃ hb, p = .mem hb 0 ∧ ReadRep Model.lib hb (Model.stream 0) 0 h m' := by
  obtain ⟨p, m', run, post⟩ := BZ2_bzReadOpen.entry_spec ample init fuelBound (Nat.le_refl _)
    Model.lib ample_callees _ _ hs (open_pre H ho)
  refine ⟨p, m', run, fun h hh => ?_⟩
  -- Every object that is not the C library's is as it was.
  have keep {b : Nat} {x : Obj} (hx : (mem H)[b]? = some x)
      (own : ∀ i, ¬ Model.lib.Own (mem H) b i) : m'[b]? = some x := by
    obtain ⟨y, hy, sh, -⟩ := post.step.keeps b 0 x hx (own 0)
    rw [hy, sh.eq fun i => ?_]
    obtain ⟨z, hz, -, he⟩ := post.step.keeps b i x hx (own i)
    rw [hy] at hz
    cases hz
    exact he fun hw => hw.elim
  have int : m'[eb]? = some intObj := keep (get_int H) fun i hi => by
    have := hi.2
    unfold eb at this
    omega
  have names : NameTable ample.glob m' := by
    refine NameTable.of_globals fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    refine ⟨i, glob_at ⟨i, hi⟩, keep (get_start ?_) fun k hk => ?_⟩
    · unfold Meets.start
      rw [Array.getElem?_append_left (by simpa [globalMem] using hi)]
      simp only [globalMem, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some]
      rfl
    · have := hk.1
      unfold Model.base at this
      omega
  have apart (g : Global) (hg : g ∈ Globals.all) (tb : Nat) (tof : Int)
      (e : ample.glob g.name = .mem tb tof) : err.block ≠ tb := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    cases (glob_at ⟨i, hi⟩).symm.trans e
    show eb ≠ i
    unfold eb Model.base
    omega
  have at_ : BZ2_bzWriteOpen.IntAt m' err := ⟨rfl, _, int, rfl, rfl, by simp [err, intObj]⟩
  have table := apart Globals.bzlib_bzerrorstrings (by simp [Globals.all])
  obtain ⟨hb, -, -, hp, rep, -⟩ := post.handle h hh
  obtain ⟨Y, g, s, r⟩ := id rep
  refine ⟨⟨⟨.read hb _ _ Y g s, hp, r⟩, at_, names, table⟩, ?_, hb, hp, rep⟩
  exact
    { int := at_
      notHeap := fun x hx => by
        have hx : m'[eb]? = some x := hx
        rw [int] at hx
        cases hx
        nofun
      names := table
      crc := apart Globals.BZ2_crc32Table (by simp [Globals.all])
      own := fun k _ _ hk => by
        have := hk.2
        simp only [err, eb] at this
        omega }

/-! ## A run for each code -/

/-- The library's codes. -/
def codes : List Code :=
  [.ioError, .unexpectedEof] ++ ([.ok, .runOk, .flushOk, .finishOk, .streamEnd, .sequenceError,
    .paramError, .memError, .dataError, .dataErrorMagic] : List Status).map .stream

/-- The environment of the runs: it has no stack. -/
def env : Env := BZ2_bzReadOpen.Example.libc 0

theorem env_stack : env.stack = 0 := rfl

/-- The string at `p`, as the C library reads it. -/
def stringAt (m : Mem) : Ptr → Option String
  | .mem b o => some (text (Model.strAt m b o.toNat))
  | _ => none

/-- `BZ2_bzerror(b, errnum)` after `b = BZ2_bzReadOpen(errnum, stdin, 0, 0, unused, 0)`, with the
code `c` in `lastErr`: `*errnum` and the string returned. -/
def result (c : Code) : Option (BitVec 32 × String) := do
  let (left, m) ← BZ2_bzReadOpen.Example.run {} [] 0
  let .mem hb _ := left.ptr | none
  let m := BZ2_hbCreateDecodeTables.putBytes m hb 5096 (encode 32 (BitVec.ofInt 32 c.value))
  match (lifted env 1 left.ptr (.mem eb 0)).run m with
  | .ok (p, m') => some (← decode 32 (readBytes m'[eb]!.bytes 0 4), ← stringAt m' p)
  | .error _ => none

/-- The Oracle's `*errnum` and string. -/
def expected (c : Code) : Option (BitVec 32 × String) := do
  let h ← (answer {}).handle
  let r := bzerror { h with lastErr := c } {}
  pure (BitVec.ofInt 32 (← r.code).value, r.value)

#guard codes.all fun c => (result c).isSome && result c == expected c
#guard result .unexpectedEof == some (BitVec.ofInt 32 (-7), "UNEXPECTED_EOF")
#guard result .streamEnd == some (0, "OK")

end Bzip2.Bridge.Fn.BZ2_bzerror.Example

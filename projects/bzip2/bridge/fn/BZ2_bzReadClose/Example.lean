import fn.BZ2_bzReadClose.After
import fn.BZ2_bzReadClose.Stack
import fn.BZ2_bzRead.Example
import fn.BZ2_bzDecompressEnd.Lifted
import fn.BZ2_bzDecompressEnd.Proof
import fn.default_bzfree.Lifted
import Bzip2.Bridge.Stdio.Meets

/-!
# `BZ2_bzReadClose`: an environment that meets the assumptions, runs, and a tight stack bound

* `env`: the C library of `Bzip2/Bridge/Stdio/Model.lean`, with no stack, and the lifted code of
  `BZ2_bzDecompressEnd` and `default_bzfree`. `closes`: in it every assumption of `entry_spec` about
  the callees holds, so `Spec` does, and nothing is assumed.
* `pre_stdin`: `Pre` holds after `BZ2_bzReadOpen` of `stdin`, `bzerror` not null.
* The `#guard`s run the lifted code: `BZ2_bzReadOpen`, calls of `BZ2_bzRead`, failed ones included,
  and then the call, and compare it with the Oracle's `readOpen`, `read` and `readClose`.
* `BZ2_bzReadClose_stack` has the bound 0, and the runs have exactly that room (`roomFor`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Host Handle)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example (eb)
open Bzip2.Bridge.Fn.BZ2_bzRead.Example (opened calls hi empty badCrc)
open Bzip2.Bridge.Fn.BZ2_bzRead (Placed)

/-! ## The environment -/

/-- The model's C library, with no stack at all. -/
def libc : Env := { Model.env with stack := 0 }

/-- With `default_bzfree`. -/
def leaf : Env :=
  { libc with call := fun
      | "default_bzfree", args => Fn.default_bzfree.entry libc 3 args
      | f, args => libc.call f args }

/-- And with `BZ2_bzDecompressEnd`: the environment that the function runs in. -/
def env : Env :=
  { leaf with call := fun
      | "BZ2_bzDecompressEnd", args => Fn.BZ2_bzDecompressEnd.entry leaf 11 args
      | f, args => leaf.call f args }

theorem env_other {f : String} (h : f ≠ "BZ2_bzDecompressEnd") (args : List Val) :
    env.call f args = leaf.call f args := by
  simp only [env]

theorem frees : Frees env := fun m b obj hb hk hl =>
  default_bzfree.libc_free_live (fun f _ => ub s!"{f}: not in this C library") m b obj hb hk hl

theorem dfree : default_bzfree.Spec env (env.call "default_bzfree") :=
  default_bzfree.entry_spec libc 3 (Nat.le_refl _)

/-- The callback that `BZ2_bzDecompressEnd` calls is not `BZ2_bzDecompressEnd`, which takes one
argument. -/
theorem callback {name : String} {x y : Ptr} {m m' : Mem}
    (h : (callExt env name [.ptr x, .ptr y]).run m = .ok (.void, m')) :
    (callExt leaf name [.ptr x, .ptr y]).run m = .ok (.void, m') := by
  by_cases e : name = "BZ2_bzDecompressEnd"
  · subst e
    unfold callExt at h
    rw [run_bind] at h
    split at h
    · cases h
    · cases h
  · unfold callExt at h ⊢
    rwa [env_other e] at h

theorem freeSpec_leaf {d : BZ2_bzDecompressEnd.Layout} {al : BZ2_bzDecompressEnd.Allocator}
    {s : BZ2_bzDecompressEnd.AllocatorState} {t : BZ2_bzDecompressEnd.Address}
    (h : BZ2_bzDecompressEnd.FreeSpec env d al s t) :
    BZ2_bzDecompressEnd.FreeSpec leaf d al s t :=
  ⟨h.owned, h.preserves, fun r =>
    let ⟨n, c, name, h1, h2, h3⟩ := h.callback r
    ⟨n, c, name, h1, h2, callback h3⟩⟩

theorem dend : BZ2_bzDecompressEnd.Spec env (env.call "BZ2_bzDecompressEnd") :=
  have s := BZ2_bzDecompressEnd.entry_spec leaf 11 (Nat.le_refl _)
  ⟨s.1, fun d al st room pre t => s.2 d al st room pre
    { initial := t.initial, distinct := t.distinct
      tt := fun p e => freeSpec_leaf (t.tt p e)
      ll16 := fun p e => freeSpec_leaf (t.ll16 p e)
      ll4 := fun p e => freeSpec_leaf (t.ll4 p e)
      state := freeSpec_leaf t.state
      clear := t.clear }⟩

/-- **Every assumption about the callees can be met at once**: here `Spec` holds outright. -/
theorem closes : Spec env (entry env fuelBound) :=
  entry_spec env dend dfree frees fuelBound (Nat.le_refl _)

theorem callees : Callees Model.lib := .of_contract Meets.contract

/-! ## `Pre` can be met -/

/-- The model's C library owns whole objects already. -/
theorem whole_model : whole Model.lib = Model.lib := by
  have e : (fun (_ : Mem) (b _ : Nat) => ∃ _ : Nat, Model.base ≤ b ∧ b < Model.base + 5) =
      fun _ b _ => Model.base ≤ b ∧ b < Model.base + 5 := by
    funext _ b _
    exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  exact congrArg (fun O => { Model.lib with Own := O }) e

/-- **`Pre` holds after `BZ2_bzReadOpen(&bzerror, stdin, ..)`**, if it gave a handle and `malloc`
put it where C allows. -/
theorem pre_stdin (init : BZ2_bzDecompressInit.Spec BZ2_bzReadOpen.Example.ample
      (BZ2_bzReadOpen.Example.ample.call "BZ2_bzDecompressInit"))
    (H : Host) (ho : H.stdin.closed = false) (u : ByteArray) (verbosity small nUnused : BitVec 32)
    (hn : 0 < nUnused.toInt → nUnused.toNat ≤ u.size)
    (hs : StackRoom BZ2_bzReadOpen.Example.ample (BZ2_bzReadOpen.Example.mem H u) 0)
    {h : Handle} (e : (Bzip2.Oracle.Stdio.readOpen (some { H.stdin with std := true })
      verbosity.toInt small.toInt (some u) nUnused.toInt {}).handle = some h) :
    ∃ p m', (BZ2_bzReadOpen.entry BZ2_bzReadOpen.Example.ample BZ2_bzReadOpen.fuelBound
        (BZ2_bzReadOpen.Example.args H u verbosity small nUnused).vals).run
          (BZ2_bzReadOpen.Example.mem H u) = .ok (.ptr p, m') ∧
      ((∀ hb, p = .mem hb 0 → Placed hb m') → ∃ a : Args, a.handle = some h ∧ p = a.ptr ∧
        a.err = some (eb, 0) ∧ Pre Model.lib m' a) := by
  obtain ⟨p, m', run, post⟩ :=
    BZ2_bzReadOpen.Example.on_stdin init H ho u verbosity small nUnused hn hs
  refine ⟨p, m', run, fun placed => ?_⟩
  obtain ⟨hb, ep, pre⟩ := pre_after_open
    (L := Model.lib)
    (whole_model.symm ▸ BZ2_bzReadOpen.Example.pre_stdin H ho u verbosity small nUnused hn)
    (whole_model.symm ▸ post) e placed
  exact ⟨afterOpen _ _ h hb _, rfl, ep, rfl, pre⟩

/-! ## The runs -/

/-- What a call leaves: the integer at `bzerror`, the numbers of the live objects that are not the
C library's, and whether the C library's five objects are as they were. -/
structure Left where
  code : Option Int
  live : List Nat
  quiet : Bool
  deriving BEq

/-- `BZ2_bzReadClose(&bzerror, p)`, or with a null `bzerror`. -/
def close (p : Ptr) (m : Mem) (err : Ptr := .mem eb 0) : Except Stop Left := do
  let (_, m') ← (lifted env fuelBound err p).run m
  pure ⟨(decode 32 (readBytes m'[eb]!.bytes 0 4)).map BitVec.toInt,
    (List.range m'.size).filter fun b => eb ≤ b && m'[b]!.live,
    (List.range eb).all fun b => m[b]? == m'[b]?⟩

/-- `BZ2_bzReadOpen` of `stdin`, a call of `BZ2_bzRead` for each length of `lens`, and the call.
With `fail`, the `malloc` of a block array fails. The first component is the number of live objects
before the last call. -/
def run (F : File) (lens : List Int) (fail : Bool := false) : Option (Nat × Left) :=
  Except.toOption do
    let (p, m) ← opened F
    let (_, m) ← calls (BZ2_bzRead.Example.env 16 fail) p lens m
    let live := (List.range m.size).filter fun b => eb ≤ b && m[b]!.live
    pure (live.length, ← close p m)

/-- What the Oracle answers to the same calls: the live allocations before the last, its code, and
the live allocations after it. -/
def oracle (F : File) (lens : List Int) : Nat × Option Int × Nat :=
  let o := Bzip2.Oracle.Stdio.readOpen (some { F with std := true }) 0 0 none 0 {}
  let (h, al) := lens.foldl (fun (h, al) len =>
    let r := Bzip2.Oracle.Stdio.read h true len al
    (r.handle, r.alloc)) (o.handle, o.alloc)
  let r := Bzip2.Oracle.Stdio.readClose h al
  (al.live, r.code.map (·.value), r.alloc.live)

/-- **All is freed**: of the live objects only `bzerror` and the buffer of `BZ2_bzRead` are left,
the code is `BZ_OK`, and the C library's objects are untouched. The Oracle counts the same
allocations before the call, and none after it. -/
def frees_all (F : File) (lens : List Int) : Bool :=
  let (before, code, after) := oracle F lens
  run F lens == some (before + 2, ⟨code, [eb, eb + 1], true⟩) && code == some 0 && after == 0

-- No read at all: two blocks.
#guard frees_all hi [] && (run hi []).map (·.1) == some 4
-- After `BZ_STREAM_END`, `BZ_OK` with a full buffer, and `BZ_SEQUENCE_ERROR`: three blocks.
#guard frees_all hi [4] && frees_all hi [1] && frees_all hi [4, 4] && frees_all empty [4]
#guard (run hi [4]).map (·.1) == some 5
-- After `BZ_UNEXPECTED_EOF`, `BZ_DATA_ERROR_MAGIC`, `BZ_DATA_ERROR`, `BZ_IO_ERROR` and
-- `BZ_PARAM_ERROR`.
#guard frees_all { data := ⟨#[0x42, 0x5a]⟩ } [4] && frees_all { data := ⟨#[0x42, 0x42]⟩ } [4]
#guard frees_all badCrc [4] && frees_all hi [-1]
#guard frees_all { data := ⟨#[0x42, 0x5a]⟩, failAt := some 1 } [4, 4]
-- After `BZ_MEM_ERROR`: `tt` is null, and the other two blocks are freed.
#guard run empty [4] true == some (4, ⟨some 0, [eb, eb + 1], true⟩)

/-- A handle opened for writing, as far as the function reads it, after `bzerror` and a buffer. -/
def writer : Mem :=
  (BZ2_bzReadOpen.Example.mem {} .empty).push
    { bytes := (Array.replicate 5104 (.val 0)).set! 5012 (.val 1), kind := .heap
      addr := some 4096 }

-- `BZ_SEQUENCE_ERROR` (`bzlib.c:1154-1155`), and nothing is freed.
#guard (close (.mem (eb + 2) 0) writer).toOption ==
  some ⟨some (-1), [eb, eb + 1, eb + 2], true⟩
-- A null handle: `BZ_OK` (`bzlib.c:1151-1152`).
#guard (close .null writer).toOption == some ⟨some 0, [eb, eb + 1, eb + 2], true⟩
-- A null `bzerror`: with a read handle, all is freed, and the undefined `int` is not written.
#guard ((opened hi).bind fun (p, m) => close p (m.set! eb BZ2_bzReadOpen.Example.errObj) .null
  ).toOption == some ⟨none, [eb, eb + 1], true⟩
-- And with a null handle too: memory is not touched.
#guard ((lifted env fuelBound .null .null).run (#[] : Mem)).toOption.map (·.2) == some #[]

/-! ## The stack bound is tight -/

/-- `StackRoom` for the last call of a run, in the memory that `BZ2_bzReadOpen` leaves. -/
def roomFor (F : File) : Option Bool :=
  (opened F).toOption.map fun (_, m) => decide (StackRoom env m 0)

-- There is no room to spare: the environment's stack is 0 bytes, and none is in use. The runs above
-- return.
#guard env.stack == 0 && (opened hi).toOption.map (fun (_, m) => Mem.stackUse m) == some 0
#guard roomFor hi == some true

end Bzip2.Bridge.Fn.BZ2_bzReadClose.Example

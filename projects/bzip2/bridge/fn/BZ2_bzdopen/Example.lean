import fn.BZ2_bzdopen.Spec
import fn.BZ2_bzdopen.Stack
import fn.bzopen_or_bzdopen.Example

/-!
# `BZ2_bzdopen`: the precondition can be met, a run for each return, and the stack

The C library, the memory and the linked callees are those of `fn/bzopen_or_bzdopen/Example.lean`:
the model of stdio, with a `malloc` that fails for chosen sizes, and the lifted inner opens.

* `pre_model`: `Pre` holds there for every host whose files are not closed, every descriptor, every
  mode string or a null `mode`, and whichever sizes `malloc` fails for. So `on_model` assumes only
  the `Spec` of `bzopen_or_bzdopen`, and the room.
* The `#guard`s run the lifted code on the lifted `bzopen_or_bzdopen`, for each way it returns, and
  compare what is left with the Oracle's `bzdopen`.
* The stack is exactly 5040 bytes, the bound of `BZ2_bzdopen_stack`. With 16 bytes less, the least
  step of the layout, the same run stops with `Stop.stack`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzdopen.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (Host bzdopen)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.bzopen_or_bzdopen (text fuelBound)
open Bzip2.Bridge.Fn.bzopen_or_bzdopen.Example (libc contracts mem sb linked bytes reads writes host
  long)

/-- The arguments of a call in `mem H mode none`: its first new object is the mode string. -/
def args (H : Host) (mode : Option (List (BitVec 8))) (fd : BitVec 32) (alloc : Alloc) : Args where
  fd := fd
  modePtr := mode.elim .null fun _ => .mem sb 0
  mode := mode
  host := H
  alloc := alloc

/-! ## `Pre` can be met -/

/-- **`Pre` holds** for every host, descriptor and mode, and whichever allocation fails. -/
theorem pre_model (stack : Nat) (bad : List Nat) (H : Host) (hi : H.stdin.closed = false)
    (ho : H.stdout.closed = false) (hn : ∀ F, H.opened = some F → F.closed = false)
    (mode : Option (List (BitVec 8))) (hm : ∀ s, mode = some s → ∀ c ∈ s, c ≠ 0)
    (fd : BitVec 32) :
    ∃ al, al.live = 0 ∧ Pre (libc stack bad) Model.lib
      (fun m n => Placement.valid 4096 m n (BZ2_bzWriteOpen.Example.place bad m n))
      (BZ2_bzWriteOpen.Example.place bad) (mem H mode none) (args H mode fd al) := by
  obtain ⟨al, live, pre⟩ := bzopen_or_bzdopen.Example.pre_model stack bad H hi ho hn mode none hm
    (fun _ e => nomatch e) fd 1
  exact ⟨al, live, pre_iff.mpr pre⟩

/-- **`BZ2_bzdopen` on the model's C library**: only the `Spec` of `bzopen_or_bzdopen` is assumed,
and the room. -/
theorem on_model (stack : Nat) (bad : List Nat) (H : Host) (hi : H.stdin.closed = false)
    (ho : H.stdout.closed = false) (hn : ∀ F, H.opened = some F → F.closed = false)
    (mode : Option (List (BitVec 8))) (hm : ∀ s, mode = some s → ∀ c ∈ s, c ≠ 0)
    (callee : bzopen_or_bzdopen.Spec (mode.getD []).length (libc stack bad)
      ((libc stack bad).call "bzopen_or_bzdopen"))
    (fd : BitVec 32) (hs : StackRoom (libc stack bad) (mem H mode none) 5040) :
    ∃ al p m', al.live = 0 ∧
      (entry (libc stack bad) 1 (args H mode fd al).vals).run (mem H mode none) =
        .ok (.ptr p, m') ∧
      Post (libc stack bad) Model.lib (mem H mode none) (args H mode fd al)
        (bzdopen H (mode.map text) al) p m' := by
  obtain ⟨al, live, pre⟩ := pre_model stack bad H hi ho hn mode hm fd
  obtain ⟨c, h⟩ := contracts stack bad
  obtain ⟨p, m', run, post⟩ := entry_spec (libc stack bad) _ callee 1 (Nat.le_refl _)
    Model.lib _ _ (.of_contract c) h _ _ (Nat.le_refl _) hs pre
  exact ⟨al, p, m', live, run, post⟩

/-! ## A run for each return -/

/-- The environment the function runs in: `bzopen_or_bzdopen`, lifted, on its lifted callees. -/
def env (E : Env) (fuel : Nat) : Env :=
  { E with call := fun
      | "bzopen_or_bzdopen", args => Fn.bzopen_or_bzdopen.entry (linked E) fuel args
      | f, args => E.call f args }

/-- The run of `BZ2_bzdopen (fd, mode)`, with one block of fuel. -/
def exec (H : Host) (mode : Option (List (BitVec 8))) (fd : BitVec 32 := 3)
    (bad : List Nat := []) (stack : Nat := 5040) : Except Stop (Ptr × Mem) :=
  let a := args H mode fd {}
  (lifted (env (libc stack bad) (fuelBound a.inner)) 1 (Bits.ofBitVec a.fd) a.modePtr).run
    (mem H mode none)

/-- What it leaves: whether the pointer is null, the sizes of the live objects that are new, and
whether each stream is closed. -/
def run (H : Host) (mode : Option (List (BitVec 8))) (fd : BitVec 32 := 3)
    (bad : List Nat := []) : Option bzopen_or_bzdopen.Example.Left :=
  match exec H mode fd bad with
  | .ok (p, m) => some
    { null := p == .null
      live := ((m.toList.drop (sb + 2)).filter (·.live)).map (·.bytes.size)
      closed := (m[Model.base + 4]?.bind Model.readState).elim [] fun S =>
        S.streams.map (·.2.closed) }
  | .error _ => none

-- A null `mode` (`bzlib.c:1404`): null, and nothing is opened.
#guard run host none == some ⟨true, [], [false, false]⟩
-- `fdopen` (`bzlib.c:1434`) gives a third stream, for reading and for writing, whatever the
-- descriptor: also 0 and 1, which do not mean `stdin` and `stdout` here, and -1.
#guard [3, 0, 1, -1].all fun fd =>
  run host (some (bytes "r")) fd == some ⟨false, reads, [false, false, false]⟩ &&
  run host (some (bytes "w1")) fd == some ⟨false, writes 1, [false, false, false]⟩
-- An empty mode string reads.
#guard run host (some []) == some ⟨false, reads, [false, false, false]⟩
-- `fdopen` gives null (`bzlib.c:1437`).
#guard run {} (some (bytes "r")) == some ⟨true, [], [false, false]⟩
#guard run {} (some (bytes "w")) (-1) == some ⟨true, [], [false, false]⟩
-- The inner open fails, on a file in error or for want of memory: null, nothing new is live, and
-- the file is closed (`bzlib.c:1449-1451`).
#guard run { opened := some { error := true } } (some (bytes "r")) ==
  some ⟨true, [], [false, false, true]⟩
#guard run host (some (bytes "r")) (bad := [64144]) == some ⟨true, [], [false, false, true]⟩
#guard run host (some (bytes "w1")) (bad := [262148]) == some ⟨true, [], [false, false, true]⟩
-- A mode string of 601 bytes.
#guard run host (some long) == some ⟨false, writes 1, [false, false, false]⟩

/-- Whether a run leaves what the Oracle's `bzdopen` answers, for its allocator `al`: null or not,
as many new blocks live, and the file closed or not. -/
def agrees (H : Host) (mode : Option (List (BitVec 8))) (bad : List Nat := []) (al : Alloc := {}) :
    Bool :=
  let r := bzdopen H (mode.map text) al
  match run H mode 3 bad with
  | some l => l.null == r.handle.isNone && l.live.length == r.alloc.live &&
      l.closed == [false, false] ++ (r.file.map (·.closed)).toList
  | none => false

#guard [none, some "", some "r", some "w", some "r9w31", some "w0", some "w1r", some "s1x"].all
  fun mode => [host, {}, { opened := some { error := true } }].all fun H =>
    agrees H (mode.map bytes)
-- And with each allocation failing in turn.
#guard ([(5104, 0), (64144, 1)].all fun (n, k) =>
    agrees host (some (bytes "r")) (bad := [n]) (al := { failIn := some k })) &&
  [(5104, 0), (55768, 1), (400000, 2), (400136, 3), (262148, 4)].all fun (n, k) =>
    agrees host (some (bytes "w1")) (bad := [n]) (al := { failIn := some k })

/-! ## The stack -/

/-- Whether a run stops for want of stack. -/
def overflows (stack : Nat) (mode : Option (List (BitVec 8))) : Bool :=
  match exec host mode (stack := stack) with
  | .error .stack => true
  | _ => false

-- The caller's memory has no stack object, so `stack` is the room there is. 5040 bytes are enough
-- (the runs above have no more), and 16 fewer are not: `bzopen_or_bzdopen`'s `mode2` has no room.
#guard Mem.stackUse (mem host (some (bytes "r")) none) == 0
#guard !overflows 5040 (some (bytes "r")) && !overflows 5040 none
#guard overflows 5024 (some (bytes "r")) && overflows 5024 none

end Bzip2.Bridge.Fn.BZ2_bzdopen.Example

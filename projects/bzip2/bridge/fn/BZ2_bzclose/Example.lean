import fn.BZ2_bzclose.Stack
import Bzip2.Bridge.Lifted.Library
import fn.BZ2_bzWriteOpen.Example

/-!
# `BZ2_bzclose`, run on the linked library, and its stack bound is tight

The lifted library (`Library.link`) on the C library of `Stdio/Model.lean`, with `Libc`'s `malloc`
and `free`. A run opens a handle with `BZ2_bzopen`, calls `BZ2_bzread` or `BZ2_bzwrite` on it, and
closes it. `closes` compares the file that is left with that of the Oracle's `bzopen`, `bzread` or
`bzwrite`, and `bzclose`, and checks that of all the objects made on the way none is live.

`fclose` of a stream that is closed is undefined behaviour here, so a run that returns has closed
its file at most once.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Handle Host Reply bzopen bzread bzwrite bzclose)
open Bzip2.Oracle.Stream (Alloc)

/-- The C library, with `stack` bytes of stack. -/
def base (stack : Nat) : Env :=
  let E := BZ2_bzWriteOpen.Example.base []
  { E with
    stack := stack
    call := fun
      | "fclose", [.ptr p] => do
        match Model.find (← get) p with
        | some (_, _, _, F) => if F.closed then ub "closed twice" else E.call "fclose" [.ptr p]
        | none => ub "not a stream"
      | f, args => E.call f args }

/-- The lifted functions, tied to each other. -/
def env (stack : Nat) : Env := Library.link (base stack) (10 ^ 9)

def str (s : String) : Obj :=
  { bytes := (s.toUTF8.data.map fun b => .val b.toBitVec).push (.val 0), kind := .heap }

/-- The number of the caller's first object. -/
def first : Nat := Model.base + 5

/-- The path, the mode, the bytes to write, and room for four bytes that are read. -/
def mem (H : Host) (mode text : String) : Mem :=
  Meets.start H |>.push (str "f") |>.push (str mode) |>.push (str text)
    |>.push { bytes := Array.replicate 4 .undef, kind := .heap }

/-- Between two calls: the memory, `b`, the Oracle's handle and its allocator. -/
structure Now where
  m : Mem
  b : Ptr
  h : Option Handle
  al : Alloc

/-- `BZ2_bzopen("f", mode)`, or of a null path: `stdin` or `stdout`. -/
def opened (H : Host) (path : Bool) (mode text : String) : Option Now := do
  let r := bzopen H (if path then some "f" else none) (some mode) {}
  let .ok (.ptr b, m) := ((env 5328).call "BZ2_bzopen"
    [.ptr (if path then .mem first 0 else .null), .ptr (.mem (first + 1) 0)]).run
      (mem H mode text) | none
  if b == .null then none else pure ⟨m, b, r.handle, r.alloc⟩

/-- `BZ2_bzwrite(b, text, len)`, with the Oracle's return value. -/
def wrote (text : String) (len : Int) (n : Now) : Option Now := do
  let r := bzwrite n.h (some text.toUTF8) len n.al
  let .ok (.int 32 v, m) := ((env 5328).call "BZ2_bzwrite"
    [.ptr n.b, .ptr (.mem (first + 2) 0), .int 32 (BitVec.ofInt 32 len)]).run n.m | none
  if v.val.toInt == r.value then pure ⟨m, n.b, r.handle, r.alloc⟩ else none

/-- `BZ2_bzread(b, buf, 4)`, with the Oracle's return value. -/
def readFour (n : Now) : Option Now := do
  let r := bzread (← n.h) true 4 n.al
  let .ok (.int 32 v, m) := ((env 5328).call "BZ2_bzread"
    [.ptr n.b, .ptr (.mem (first + 3) 0), .int 32 (4 : BitVec 32)]).run n.m | none
  if v.val.toInt == r.value.1 then pure ⟨m, n.b, r.handle, r.alloc⟩ else none

/-- The call, with `stack` bytes free. -/
def close (stack : Nat) (n : Now) : Except Stop (Unit × Mem) :=
  (lifted (env stack) 7 n.b).run n.m

/-- The file of stream `k` in `m`. -/
def file (m : Mem) (k : Nat) : Option File := (Model.find m (Model.stream k)).map fun r => r.2.2.2

/-- **All is freed and the file is the Oracle's**, that of stream `k`: closed if and only if it is
not `stdin` or `stdout`. `retry` says whether the first close of a writer fails, by the Oracle. -/
def closes (k : Nat) (retry : Bool) (n : Now) : Bool :=
  let r := bzclose n.h n.al
  let again := match n.h with
    | some h => h.writing &&
        (Bzip2.Oracle.Stdio.writeClose (some h) false n.al).code != some .ok
    | none => false
  match close 5328 n with
  | .ok (_, m) =>
    Mem.stackUse n.m == 0 && 0 < n.al.live && again == retry &&
      file m k == r.file && (r.file.any fun F => F.closed == !F.std && F.std == decide (k < 2)) &&
      r.handle.isNone && r.alloc.live == 0 &&
      (List.range (m.size - (first + 4))).all (fun i => !m[first + 4 + i]!.live) &&
      (List.range 4).all fun i => m[first + i]!.live
  | .error _ => false

/-- A host whose `fopen` gives `F`. -/
def on (F : File) : Host := { opened := some F }

/-! ## Writing -/

-- A named file, closed: nothing written, and one byte.
#guard (opened (on {}) true "w1" "A").any (closes 2 false)
#guard ((opened (on {}) true "w1" "A").bind (wrote "A" 1)).any (closes 2 false)
-- `stdout`, which stays open.
#guard ((opened {} false "w1" "A").bind (wrote "A" 1)).any (closes 1 false)
-- The first close fails, by a short write and by a failed flush: the second frees the handle.
#guard ((opened (on { script := [.fail 3] }) true "w1" "A").bind (wrote "A" 1)).any (closes 2 true)
#guard ((opened (on { script := [.ok, .fail 0] }) true "w1" "A").bind (wrote "A" 1)).any
  (closes 2 true)
-- After a write that failed with `BZ_PARAM_ERROR`: the stream is not finished (`bzlib.c:1048`).
#guard ((opened (on {}) true "w1" "A").bind (wrote "A" (-1))).any (closes 2 false)

/-! ## Reading -/

/-- `hi` compressed: `fn/BZ2_bzRead/Example.lean` has these bytes too. -/
def hi : ByteArray := Bzip2.Oracle.Stdio.File.written <| ((do
  let h ← (Bzip2.Oracle.Stdio.writeOpen (some {}) 1 0 0 {}).handle
  let h ← (bzwrite (some h) (some "hi".toUTF8) 2 {}).handle
  (bzclose (some h) {}).file) : Option File).getD {}

-- A named file and `stdin`: no read, and one to the end.
#guard (opened (on { data := hi }) true "r" "").any (closes 2 false)
#guard ((opened (on { data := hi }) true "r" "").bind readFour).any (closes 2 false)
#guard ((opened { stdin := { data := hi } } false "r" "").bind readFour).any (closes 0 false)
-- After `BZ_DATA_ERROR_MAGIC`, `BZ_UNEXPECTED_EOF` and `BZ_IO_ERROR`.
#guard ((opened (on { data := "BB".toUTF8 }) true "r" "").bind readFour).any (closes 2 false)
#guard ((opened (on { data := "BZ".toUTF8 }) true "r" "").bind readFour).any (closes 2 false)
#guard ((opened (on { data := "BZ".toUTF8, failAt := some 1 }) true "r" "").bind readFour).any
  (closes 2 false)

/-! ## A null handle, and the stack -/

#guard match close 5328 ⟨mem {} "" "", .null, none, {}⟩ with
  | .ok (_, m) => m.size == first + 5 && !m[first + 4]!.live &&
      (List.range (first + 4)).all fun i => m[i]? == (mem {} "" "")[i]?
  | .error _ => false

-- The close that finishes a block takes all 5328 bytes: with 16 fewer it stops.
#guard ((opened (on {}) true "w1" "A").bind (wrote "A" 1)).any fun n =>
  Mem.stackUse n.m == 0 && (env 5312).stack == 5312 && match close 5312 n with
    | .error .stack => true
    | _ => false

end Bzip2.Bridge.Fn.BZ2_bzclose.Example

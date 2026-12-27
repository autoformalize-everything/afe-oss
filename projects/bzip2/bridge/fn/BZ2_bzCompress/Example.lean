import fn.BZ2_bzCompress.Spec
import fn.handle_compress.Example

/-! Run the lifted entry and callees on a stream across calls. The caller
changes just avail_in and avail_out, keeping both pointers where the last
call left them. Request tuples specify action, input size, output capacity
and expected status. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress.Example

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Status)
open BZ2_compressBlock.Example (word start)
open handle_compress.Example (Now num)

set_option maxRecDepth 100000

def env (stack : Nat) : Env :=
  let child := handle_compress.Example.env stack
  { child with
    glob := fun name =>
      if name = "BZ2_crc32Table" then .mem 5 0
      else if name = "blocksort.c:incs" then .mem 8 0 else .null
    call := fun name args =>
      if name = "handle_compress" then handle_compress.entry child handle_compress.fuelBound args
      else if name = "isempty_RL" then isempty_RL.entry child 4 args
      else ub "unexpected call" }

def initial (text : ByteArray) : Mem :=
  let m := handle_compress.Example.mem text 0 0
  let m := handle_compress.Example.set m 0 64 (encodePtr (.fn "free") ++ encodePtr .null)
  m.push (Globals.blocksort_incs.obj fun _ => .null)

abbrev Request := BitVec 32 × Nat × Nat × Status

def check (stack : Nat) (text : ByteArray) (n : Now) (req : Request) : Except Stop Now := do
  let (v, i, a, status) := req
  let m := handle_compress.Example.set n.m 0 8 (word i)
  let m := handle_compress.Example.set m 0 32 (word a)
  if n.taken + i > text.size || n.out.size + a > 400 then throw (.ub "bad example window")
  let (r, m) ← (entry (env stack) fuelBound (callArgs (.mem 0 0) v)).run m
  let (step, s, _) := Bzip2.Oracle.Stream.Compress.step n.s (action v)
    (text.extract n.taken (n.taken + i)) a { live := 4 }
  let out := n.out ++ step.produced
  let taken := n.taken + step.consumed
  let ok := match r with
    | .int w b => w == 32 && b.full && b.val.toInt == status.code
    | _ => false
  if ok && step.status == status && num m 1 8 == some (BZ2_compressBlock.modeCode s.mode) &&
      num m 0 8 == some (i - step.consumed) && num m 0 32 == some (a - step.produced.size) &&
      num m 0 12 == some taken && num m 0 36 == some out.size &&
      readBytes m[0]!.bytes 0 8 == encodePtr (.mem 6 taken) &&
      readBytes m[0]!.bytes 24 8 == encodePtr (.mem 7 out.size) &&
      (List.range out.size).all (fun j => m[7]!.bytes[j]! == .val (out.get! j).toBitVec) then
    return ⟨m, s, taken, out⟩
  else throw (.ub "example disagrees with Oracle or expected status")

def run (stack : Nat) (str : String) (requests : List Request) : Option Stop :=
  let text := str.toUTF8
  let m := initial text
  if Mem.stackUse m != 0 || (env stack).stack != stack then some (.ub "wrong stack room")
  else match requests.foldlM (check stack text) ⟨m, start, 0, .empty⟩ with
    | .error stop => some stop
    | .ok n =>
      if n.s.mode == .idle && n.taken == text.size &&
          decide (Bzip2.Spec.Format.Decodes n.out.data.toList text.data.toList) then none
      else some (.ub "unfinished or incorrect stream")

-- A single finish uses the full stack budget.
#guard run 5312 "A" [(2, 1, 400, .streamEnd)] == none
#guard run 5296 "A" [(2, 1, 400, .streamEnd)] == some .stack

-- Refuse an invalid action and a run without input. Interrupt a flush
-- with both kinds of sequence error, resume it, finish and call again.
#guard run 5312 "abc" [
  (99, 0, 0, .paramError), (0, 0, 0, .paramError), (0, 1, 0, .runOk),
  (1, 1, 1, .flushOk), (2, 0, 0, .sequenceError), (1, 1, 0, .sequenceError),
  (1, 0, 100, .runOk), (2, 1, 1, .finishOk), (2, 0, 0, .sequenceError),
  (2, 0, 100, .streamEnd), (0, 0, 0, .sequenceError)] == none

-- A finish can report a sequence error after changing the mode and closing the block.
#guard run 5312 "" [(2, 0, 0, .sequenceError), (2, 0, 400, .streamEnd)] == none

end Bzip2.Bridge.Fn.BZ2_bzCompress.Example

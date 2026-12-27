import fn.handle_compress.Spec
import fn.handle_compress.Stack
import fn.BZ2_compressBlock.Example
import fn.add_pair_to_block.CrcTable
import fn.flush_RL.Lifted
import fn.copy_output_until_stop.Lifted

/-!
# Streams compressed by calls of `handle_compress`, and the stack bound is tight

`mem` is the memory of a new stream of level 1: the objects of `fn/BZ2_compressBlock/Example.lean`,
`BZ2_crc32Table`, and an input and an output of the caller. The `Env` runs the lifted callees. A
`Request` is what `BZ2_bzCompress` (`bzlib.c:417-461`) and its caller set before a call: the mode,
more input, and room for output.

`trace` makes calls one after the other, in one memory, and compares each with the Oracle's
`State.handleCompress`: what it returns, the bytes it took and wrote, the windows and the totals it
leaves, the state's fields, and what it keeps of the rest (`keeps`). When the finish is done it
checks that the Spec decodes the output to the input.

* a finish with room for all the output, and with the output in pieces of 7 bytes;
* input in two calls, a flush, more input and a finish: two blocks, the first one not the last;
* a finish without any input, the empty stream;
* calls without progress: no input while running, and no room while copying out.

No run here fills a block: at level 1 it holds 99981 bytes. `handle_compress_refines` covers it.

`windows_new` proves the hypothesis `Windows` of the first call. With exactly 5312 bytes of stack
the runs return, and with one 16-byte step less they stop with `Stop.stack`.
-/

namespace Bzip2.Bridge.Fn.handle_compress.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.handle_compress
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout modeCode)
open Bzip2.Bridge.Fn.BZ2_compressBlock.Example (layout word heap start env0 fuel)

set_option maxRecDepth 100000

/-! ## The memory -/

/-- The `bz_stream`: `next_in`, `avail_in`, the totals, `next_out`, `avail_out` and `state`. -/
def stream (i a : Nat) : Obj where
  bytes :=
    let z : Array Byte := Array.replicate 80 .undef
    let z := writeBytes z 0 (encodePtr (.mem 6 0))
    let z := writeBytes z 8 (encode 32 (BitVec.ofNat 32 i))
    let z := writeBytes z 12 (encode 32 (0 : BitVec 32))
    let z := writeBytes z 16 (encode 32 (0 : BitVec 32))
    let z := writeBytes z 24 (encodePtr (.mem 7 0))
    let z := writeBytes z 32 (encode 32 (BitVec.ofNat 32 a))
    let z := writeBytes z 36 (encode 32 (0 : BitVec 32))
    let z := writeBytes z 40 (encode 32 (0 : BitVec 32))
    writeBytes z 48 (encodePtr (.mem 1 0))
  kind := .heap

/-- Bytes that a caller owns. -/
def bytes (a : List Byte) : Obj := { bytes := a.toArray, kind := .heap }

/-- The memory before a call with `i` bytes of the input `text` and room for `a` bytes of output.
Object 6 is the input and object 7 the output, 400 bytes. -/
def mem (text : ByteArray) (i a : Nat) : Mem :=
  let c := BZ2_compressBlock.Example.mem start
  #[stream i a, c[1]!, c[2]!, c[3]!, c[4]!, Globals.BZ2_crc32Table.obj fun _ => .null,
    bytes (text.data.toList.map fun b => .val b.toBitVec), bytes (List.replicate 400 .undef)]

/-! ## The callees -/

/-- The callees are the lifted functions, and so are theirs. -/
def env (stack : Nat) : Env :=
  let table (E : Env) : Env := { E with glob := fun _ => .mem 5 0 }
  let leaf := table (env0 stack fun _ _ => ub "no call")
  let runs := table (env0 stack fun f args =>
    if f = "add_pair_to_block" then add_pair_to_block.entry leaf fuel args
    else if f = "init_RL" then init_RL.entry leaf fuel args else ub "no such function")
  env0 stack fun f args =>
    if f = "copy_output_until_stop" then copy_output_until_stop.entry leaf fuel args
    else if f = "isempty_RL" then isempty_RL.entry leaf fuel args
    else if f = "prepare_new_block" then prepare_new_block.entry leaf fuel args
    else if f = "copy_input_until_stop" then copy_input_until_stop.entry runs fuel args
    else if f = "flush_RL" then flush_RL.entry runs fuel args
    else if f = "BZ2_compressBlock" then
      BZ2_compressBlock.entry (BZ2_compressBlock.Example.env stack) fuel args
    else ub "no such function"

/-! ## The runs against the Oracle -/

/-- A request: the mode, bytes of input given, and room for output. -/
abbrev Request := Mode × Nat × Nat

/-- Where the calls are: the memory, the Oracle's state, the bytes taken and the output. -/
structure Now where
  m : Mem
  s : State
  taken : Nat
  out : ByteArray

def set (m : Mem) (b o : Nat) (w : List Byte) : Mem :=
  m.modify b fun x => { x with bytes := writeBytes x.bytes o w }

/-- The unsigned value of the word at `o` of object `b`. -/
def num (m : Mem) (b o : Nat) : Option Nat := decodeNat (readBytes m[b]!.bytes o 4)

/-- The memory and the state at a call. `avail_in_expect` is set when the mode changes
(`bzlib.c:429` and `435`), and in the first of the calls only. -/
def request (n : Now) (r : Request) : Now :=
  let m := set (set n.m 0 8 (word r.2.1)) 0 32 (word r.2.2)
  let m := set m 1 8 (word (modeCode r.1))
  if r.1 == n.s.mode || r.1 == .running then { n with m := m, s := { n.s with mode := r.1 } }
  else
    { n with m := set m 1 16 (word r.2.1), s := { n.s with mode := r.1, availInExpect := r.2.1 } }

/-- The memory after a call is the Oracle's: `r` is its result, and `n` what was before it. -/
def agrees (n : Now) (i a : Nat) (r : Bool × Nat × ByteArray × State) (v : Val) (m : Mem) : Bool :=
  let s := r.2.2.2
  let out := n.out ++ r.2.2.1
  (match v with
    | .int w b => w == 8 && b.mask == BitVec.allOnes w && b.val.toNat == if r.1 then 1 else 0
    | _ => false) &&
    num m 0 8 == some (i - r.2.1) && num m 0 12 == some (n.taken + r.2.1) &&
    num m 0 16 == some 0 && num m 0 32 == some (a - r.2.2.1.size) &&
    num m 0 36 == some out.size && num m 0 40 == some 0 &&
    readBytes m[0]!.bytes 0 8 == encodePtr (.mem 6 ((n.taken + r.2.1 : Nat) : Int)) &&
    readBytes m[0]!.bytes 24 8 == encodePtr (.mem 7 ((out.size : Nat) : Int)) &&
    ((List.range out.size).all fun j => m[7]!.bytes[j]! == .val (out.get! j).toBitVec) &&
    ((List.range (400 - out.size)).all fun j => m[7]!.bytes[out.size + j]! == .undef) &&
    num m 1 12 == some (if s.outputting then 1 else 2) &&
    (s.mode == .running || num m 1 16 == some s.availInExpect) &&
    num m 1 92 == some (BZ2_compressBlock.charCode s.rl.ch) && num m 1 96 == some s.rl.len &&
    num m 1 108 == some s.rl.block.size && num m 1 120 == some s.stateOutPos &&
    num m 1 116 == some s.zbits.size && num m 1 652 == some s.combinedCRC.toNat &&
    num m 1 660 == some s.blockNo &&
    ((List.range (s.zbits.size - s.stateOutPos)).all fun j =>
      m[3]!.bytes[s.rl.block.size + s.stateOutPos + j]! ==
        .val (s.zbits.get! (s.stateOutPos + j)).toBitVec)

/-- What `Left` says of the rest of the memory: the objects the call added are dead, and if it
closed no block (`closings`), `arr1`, `ftab` and the bytes of the state that `fieldWrites` does not
name are as they were, and so are the bytes of `arr2` behind the block. -/
def keeps (n : Now) (r : Bool × Nat × ByteArray × State) (m : Mem) : Bool :=
  let same (b : Nat) (p : Nat → Bool) : Bool :=
    (List.range n.m[b]!.bytes.size).all fun i => p i || m[b]!.bytes[i]! == n.m[b]!.bytes[i]!
  let field (i : Nat) : Bool :=
    [(12, 8), (92, 8), (108, 4), (116, 8), (128, 256), (648, 4), (660, 4)].any fun (d, k) =>
      d ≤ i && i < d + k
  ((List.range (m.size - n.m.size)).all fun i => !m[n.m.size + i]!.live) &&
    (closings r.2.2.2 != closings n.s || same 2 (fun _ => false) && same 4 (fun _ => false) &&
      same 1 field && same 3 (· < r.2.2.2.rl.block.size))

/-- One call. `none` if the run stops or is not the Oracle's. -/
def callOnce (stack : Nat) (text : ByteArray) (n : Now) (q : Request) : Except Stop (Option Now) :=
  let n := request n q
  let r := n.s.handleCompress (text.extract n.taken (n.taken + q.2.1)) q.2.2
  match (entry (env stack) fuelBound (callArgs layout)).run n.m with
  | .error e => .error e
  | .ok (v, m) => .ok (if agrees n q.2.1 q.2.2 r v m && keeps n r m then
      some { m := m, s := r.2.2.2, taken := n.taken + r.2.1, out := n.out ++ r.2.2.1 } else none)

/-- The calls `qs`, one after the other. -/
def trace (stack : Nat) (text : ByteArray) : List Request → Now → Except Stop (Option Now)
  | [], n => .ok (some n)
  | q :: qs, n =>
    match callOnce stack text n q with
    | .ok (some n) => trace stack text qs n
    | r => r

def begin (text : ByteArray) : Now := ⟨mem text 0 0, start, 0, .empty⟩

/-- All calls are the Oracle's, and at the end `p` holds. -/
def good (text : String) (qs : List Request) (p : Now → Bool) : Bool :=
  match trace 5312 text.toUTF8 qs (begin text.toUTF8) with
  | .ok (some n) => p n
  | _ => false

/-- The finish is done (`bzlib.c:458-459`), and the Spec decodes the output to the text. -/
def finished (text : String) (n : Now) : Bool :=
  n.s.mode == .finishing && n.s.availInExpect == 0 && n.s.rlEmpty &&
    n.s.zbits.size ≤ n.s.stateOutPos &&
    decide (Bzip2.Spec.Format.Decodes n.out.data.toList text.toUTF8.data.toList)

-- One call takes the input, closes the block and copies it out.
#guard good "banana bandana" [(.finishing, 14, 400)] (finished "banana bandana")
-- The output in pieces. `avail_in` is 0 after the first call.
#guard good "banana bandana" ((.finishing, 14, 7) :: List.replicate 9 (.finishing, 0, 7))
  (finished "banana bandana")
-- Two calls take input, a flush closes the first block, and the finish closes the last one.
#guard good "aaaaaabbcabracadabra"
  [(.running, 3, 400), (.running, 6, 400), (.flushing, 0, 400), (.running, 5, 0),
    (.finishing, 6, 400)]
  fun n => n.s.blockNo == 2 && finished "aaaaaabbcabracadabra" n
-- After the flush the state takes input again, in a new block.
#guard good "abc" [(.flushing, 3, 400)]
  fun n => !n.s.outputting && n.s.blockNo == 2 && n.s.rlEmpty && 0 < n.out.size
-- No input at all.
#guard good "" [(.finishing, 0, 400)] fun n => n.out.size == 14 && finished "" n
-- No progress: `agrees` checks that the call returns 0.
#guard good "abc" [(.running, 0, 400)] fun n => n.taken == 0 && n.out.size == 0
#guard good "abc" [(.finishing, 3, 5), (.finishing, 0, 0)] fun n =>
  n.out.size == 5 && n.s.stateOutPos == 5
#guard (start.handleCompress .empty 400).1 == false

/-! ## The hypothesis on the windows holds -/

/-- Where the windows of the first call are. -/
def buffers : Buffers := ⟨⟨6, 0⟩, ⟨7, 0⟩⟩

/-- `CAT`. -/
def cat : ByteArray := ⟨#[67, 65, 84]⟩

/-- A new stream with three bytes of input and 400 bytes of room meets `Windows`. -/
theorem windows_new : Windows (env 5312).glob { layout with table := ⟨5, 0⟩ } buffers cat 400
    (mem cat 3 400) where
  in_lt := by decide
  out_lt := by decide
  fields := ⟨stream 3 400, rfl,
    (by decide : readBytes (stream 3 400).bytes 8 4 = encode 32 (BitVec.ofNat 32 3)),
    (by decide : readBytes (stream 3 400).bytes 32 4 = encode 32 (BitVec.ofNat 32 400)),
    fun _ => (by decide : readBytes (stream 3 400).bytes 0 8 = encodePtr (.mem 6 0)),
    fun _ => (by decide : readBytes (stream 3 400).bytes 24 8 = encodePtr (.mem 7 0))⟩
  inp := fun _ => ⟨_, rfl, rfl, by decide, by decide⟩
  in_own := fun _ => by simp [Own, layout, buffers]
  in_stream := fun _ h => absurd h (by decide)
  out := fun _ => ⟨_, rfl, rfl, rfl, by
    show 0 + 400 ≤ (List.replicate 400 Byte.undef).toArray.size
    simp⟩
  out_own := fun _ => by simp [Own, layout, buffers]
  out_stream := fun _ h => absurd h (by decide)
  out_table := fun _ => ⟨by decide, fun g d h => nomatch h⟩
  apart := fun _ _ h => absurd h (by decide)

/-! ## The placement has room -/

/-- The default placement has room for `yy` (`Setting.fits`) if the objects of the memory are
below `2 ^ 62`. -/
theorem fits_new (text : ByteArray) (i a : Nat)
    (room : ∀ (b : Nat) (o : Obj), (mem text i a)[b]? = some o → o.live = true →
      (env 5312).addr (mem text i a) b + o.bytes.size < 2 ^ 62) :
    ∀ m', BZ2_compressBlock.Grown (mem text i a) m' →
      (env 5312).stackPlace m' 256 + 256 < 2 ^ 64 := fits_reuse rfl (by decide) room

-- They are.
#guard (List.range 8).all fun b =>
  (env 5312).addr (mem cat 3 400) b + (mem cat 3 400)[b]!.bytes.size < 2 ^ 62

/-! ## The stack bound is tight -/

/-- The caller's memory has no stack object, so `env 5312` has exactly the room that
`handle_compress_stack` asks. -/
theorem room_exact (text : ByteArray) (i a : Nat) :
    StackRoom (env 5312) (mem text i a) 5312 ∧
      Mem.stackUse (mem text i a) + 5312 = (env 5312).stack := by
  have h : Mem.stackUse (mem text i a) = 0 := by
    simp [Mem.stackUse, Mem.stackSize, mem, stream, bytes, heap, BZ2_compressBlock.Example.mem,
      Global.obj, List.range_succ]
  constructor
  · unfold StackRoom
    rw [h]
    decide
  · rw [h]
    rfl

/-- How the first call stops, if it does. -/
def stop? (stack : Nat) : Option Stop :=
  match trace stack "A".toUTF8 [(.finishing, 1, 400)] (begin "A".toUTF8) with
  | .error e => some e
  | .ok _ => none

-- With 16 bytes less the run stops in `sendMTFValues`, below `BZ2_compressBlock`.
#guard stop? 5312 == none
#guard stop? 5296 == some .stack

end Bzip2.Bridge.Fn.handle_compress.Example

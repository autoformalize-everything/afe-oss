import fn.mainSort.Proof
import fn.mainSort.Stack
import fn.mainQSort3.Lifted
import fn.mainSimpleSort.Example
import fn.mmed3.Lifted

/-!
# Runs of `mainSort`, and the stack bound of 4688 bytes is tight

`mainSort (ptr, block, quadrant, ftab, 10000, 0, budget)`, with the memory laid out as
`BZ2_blockSort` passes it: `quadrant` follows the block and its 34 bytes of overshoot in the same
object (`blocksort.c:1052-1054`), and `*budget` is what `blocksort.c:1063-1066` computes. The callees
are the lifted `mainQSort3`, `mainSimpleSort`, `mainGtU` and `mmed3`. `pre` proves that this memory
meets the preconditions of the theorems, for every block of 10000 to 900000 bytes. The `#guard`s
check that the runs leave the Oracle's rotation map, or a negative budget where the Oracle gives up,
and the block as it was.

The last section is the stack. The four arrays take 3392 bytes and `mainQSort3` 1296: a run returns
with exactly 4688 bytes, and stops with `Stop.stack` with one 16-byte step less.
-/

namespace Bzip2.Bridge.Fn.mainSort.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.mainSort
open Bzip2.Oracle.Compress.MainSort (sort? budgetPerByte)

/-- The objects of `ptr`, `block` with `quadrant` after it, `ftab` and `budget`, for the block `bs`
and the work factor `wf`. What the function is to fill in is undefined. -/
def objs (bs : ByteArray) (wf : Nat) : Objs where
  ptr := { bytes := Array.replicate (4 * bs.size) .undef, kind := .heap }
  block := { bytes := (bs.data.map fun b => Byte.val b.toBitVec) ++
      Array.replicate (3 * bs.size + 136) .undef, kind := .heap }
  ftab := { bytes := Array.replicate (4 * 65537) .undef, kind := .heap }
  budget := { bytes := (encode 32 (BitVec.ofNat 32 (bs.size * budgetPerByte wf))).toArray
              kind := .heap }

/-- The memory: the four objects, then `incs`. -/
def mem (bs : ByteArray) (wf : Nat) : Mem :=
  #[(objs bs wf).ptr, (objs bs wf).block, (objs bs wf).ftab, (objs bs wf).budget,
    mainSimpleSort.Example.incs]

/-- Where the arguments point. -/
def args (bs : ByteArray) : Args :=
  { pb := 0, bb := 1, qo := bs.size + 34 + bs.size % 2, fb := 2, kb := 3 }

/-- The address of `incs`, object 4. -/
def glob (g : String) : Ptr := if g = "blocksort.c:incs" then .mem 4 0 else .null

/-- An `Env` with `incs` at `glob`, `stack` bytes of stack and the calls `call`. -/
def env0 (stack : Nat) (call : String → List Val → M Val) : Env :=
  { glob := glob, call := call, arb := fun _ => 0, stack := stack }

/-- Blocks for each call: more than any run here takes. -/
def fuel : Nat := 10 ^ 9

/-- The callees are the lifted functions, and the stack has `stack` bytes. -/
def env (stack : Nat) : Env :=
  let gtU := env0 stack fun _ _ => ub "no call"
  let simple := env0 stack fun f args =>
    if f = "mainGtU" then mainGtU.entry gtU fuel args else ub "no such function"
  let qsort := env0 stack fun f args =>
    if f = "mainSimpleSort" then mainSimpleSort.entry simple fuel args
    else if f = "mmed3" then mmed3.entry gtU fuel args
    else ub "no such function"
  env0 stack fun f args =>
    if f = "mainQSort3" then mainQSort3.entry qsort fuel args else ub "no such function"

/-- The memory after the call, or how it stops. -/
def run (stack : Nat) (bs : ByteArray) (wf : Nat) : Except Stop Mem :=
  match (entry (env stack) fuel (callArgs (args bs) bs 0)).run (mem bs wf) with
  | .ok (_, m') => .ok m'
  | .error e => .error e

/-- The run returns, leaves what the Oracle's `sort?` returns, and the block as it was. -/
def good (stack : Nat) (bs : ByteArray) (wf : Nat) : Bool :=
  match run stack bs wf with
  | .error _ => false
  | .ok m' =>
    ((List.range bs.size).all fun i => m'[1]!.bytes[i]! == Byte.val (bs.get! i).toBitVec) &&
    match sort? bs wf, decode 32 (readBytes m'[3]!.bytes 0 4) with
    | some p, some b => !b.msb && (List.range bs.size).all fun i =>
        decode 32 (readBytes m'[0]!.bytes (4 * i) 4) == some (BitVec.ofNat 32 p[i]!)
    | none, some b => b.msb
    | _, none => false

/-- A block of 10000 bytes with short repeats. -/
def mixed : ByteArray :=
  ⟨((List.range 10000).map fun i => UInt8.ofNat ((i * i + i / 7) % 251)).toArray⟩

/-- The same two bytes, 5000 times. -/
def periodic : ByteArray := ⟨((List.range 10000).map fun i => UInt8.ofNat (i % 2)).toArray⟩

/-! ## The preconditions can be met -/

/-- The first bytes of `block` are the block. -/
theorem block_words (bs : ByteArray) (wf : Nat) : Words 8 (objs bs wf).block.bytes 0
    (Array.ofFn (n := bs.size) fun i => (bs.get! i.1).toNat) := by
  have hb : bs.data.size = bs.size := rfl
  refine ⟨by simp [objs], fun j hj => ?_⟩
  have hj' : j < bs.size := by simpa using hj
  have e : (objs bs wf).block.bytes[j]? = some (.val (bs.get! j).toBitVec) := by
    show ((bs.data.map fun b => Byte.val b.toBitVec) ++
      Array.replicate (3 * bs.size + 136) .undef)[j]? = _
    rw [Array.getElem?_append_left (by simpa using hj'), Array.getElem?_map,
      Array.getElem?_eq_getElem (by omega)]
    show some (Byte.val bs.data[j].toBitVec) = some (.val (bs.data[j]!).toBitVec)
    rw [getElem!_pos bs.data j (by omega)]
  rw [getElem!_pos _ j hj, Array.getElem_ofFn]
  unfold Cell
  apply List.ext_getElem?
  intro k
  rw [readBytes_getElem?]
  rcases k with _ | k
  · rw [ite_eq_left (by omega), show 0 + 8 / 8 * j + 0 = j by omega, e]
    simp [encode]
  · rw [ite_eq_right (by omega)]
    simp [encode]

/-- The memory of the runs meets the preconditions, for every block of 10000 to 900000 bytes and
every work factor. -/
theorem pre (bs : ByteArray) (wf stack : Nat) (h1 : 10000 ≤ bs.size) (h2 : bs.size ≤ 900000) :
    Call (env stack).glob (mem bs wf) (args bs) (objs bs wf) bs wf := by
  obtain ⟨i1, i2, i3⟩ := mainSimpleSort.Example.incs_ok
  have hb : bs.data.size = bs.size := rfl
  exact
    { n_ge := h1
      n_le := h2
      ptr_obj := rfl
      ptr_live := rfl
      ptr_writable := rfl
      ptr_size := by simp [objs]
      block_obj := rfl
      block_live := rfl
      block_writable := rfl
      block_bytes := block_words bs wf
      quad_after := by show _ ≤ bs.size + 34 + bs.size % 2; omega
      quad_align := by show (bs.size + 34 + bs.size % 2) % 2 = 0; omega
      quad_size := by
        show bs.size + 34 + bs.size % 2 + _ ≤ _
        simp [objs]
        omega
      ftab_obj := rfl
      ftab_live := rfl
      ftab_writable := rfl
      ftab_size := by simp [objs]
      budget_obj := rfl
      budget_live := rfl
      budget_writable := rfl
      budget_size := by simp [objs, encode]
      budget_bytes := by
        show readBytes (encode 32 _).toArray 0 4 = _
        rfl
      pb_ne_bb := by show 0 ≠ 1; decide
      pb_ne_fb := by show 0 ≠ 2; decide
      pb_ne_kb := by show 0 ≠ 3; decide
      bb_ne_fb := by show 1 ≠ 2; decide
      bb_ne_kb := by show 1 ≠ 3; decide
      fb_ne_kb := by show 2 ≠ 3; decide
      incs := ⟨4, _, rfl, rfl, i1, i2, i3, by show 0 ≠ 4; decide, by show 1 ≠ 4; decide,
        by show 2 ≠ 4; decide, by show 3 ≠ 4; decide⟩ }

/-- Nothing of the caller's is on the stack, so the room is `stack` bytes. -/
theorem room (bs : ByteArray) (wf stack : Nat) :
    StackRoom (env stack) (mem bs wf) 4688 ↔ 4688 ≤ stack := by
  have : Mem.stackUse (mem bs wf) = 0 := rfl
  unfold StackRoom
  rw [this, Nat.zero_add]
  rfl

/-! ## Runs -/

-- The budget lasts: the run leaves the Oracle's rotation map. The stack has exactly 4688 bytes.
#guard (sort? mixed 30).isSome && good 4688 mixed 30
-- The budget runs out: the run leaves a negative one, and the block as it was.
#guard (sort? periodic 1).isNone && good 4688 periodic 1

/-! ## The stack bound is tight -/

/-- How the run stops, if it does. -/
def stop? (stack : Nat) (bs : ByteArray) (wf : Nat) : Option Stop :=
  match run stack bs wf with
  | .error e => some e
  | .ok _ => none

-- One 16-byte step less stops with `Stop.stack`, in the call of `mainQSort3`.
#guard stop? 4672 mixed 30 == some .stack

end Bzip2.Bridge.Fn.mainSort.Example

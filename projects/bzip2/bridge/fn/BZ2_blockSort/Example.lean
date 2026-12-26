import fn.BZ2_blockSort.Spec
import fn.BZ2_blockSort.Stack
import fn.fallbackSort.Example
import fn.mainSort.Example

/-!
# Runs of `BZ2_blockSort`, and the stack bound of 4704 bytes is tight

`BZ2_blockSort (s)` with an `EState` and the three arrays laid out as `BZ2_bzCompressInit` leaves
them (`bzlib.c:177-201`), and the lifted callees. `pre` proves that this memory meets the
preconditions of the theorems, for every block of 1 to 900000 bytes. The `#guard`s run the three
paths: a block below 10000 bytes, a main sort that finishes, and one that spends its budget. Each
checks `s->origPtr` and the last column against `ExactBwt.bwt`.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_blockSort
open Bzip2.Oracle.Compress
open mainSort.Example (mixed periodic)

/-- The fields of the `EState` that the function reads, by offset: `arr1`, `arr2`, `ftab`, `ptr`,
`block`, `workFactor`, `nblock` and `verbosity`. -/
def fields (n wf : Nat) : List (Nat × List Byte) :=
  [(24, encodePtr (.mem 0 0)), (32, encodePtr (.mem 1 0)), (40, encodePtr (.mem 2 0)),
    (56, encodePtr (.mem 0 0)), (64, encodePtr (.mem 1 0)), (88, encode 32 (BitVec.ofNat 32 wf)),
    (108, encode 32 (BitVec.ofNat 32 n)), (656, encode 32 (0 : BitVec 32))]

/-- The `EState`: undefined but for `fields`. -/
def state (n wf : Nat) : Obj where
  bytes := (fields n wf).foldl (fun b f => writeBytes b f.1 f.2) (Array.replicate 660 .undef)
  kind := .heap

/-- `arr1`, `arr2` with the block, `ftab`, `incs` and the `EState`. The arrays hold nothing else. -/
def mem (bs : ByteArray) (wf : Nat) : Mem :=
  #[(mainSort.Example.objs bs wf).ptr, (mainSort.Example.objs bs wf).block,
    (mainSort.Example.objs bs wf).ftab, state bs.size wf, mainSimpleSort.Example.incs]

/-- The callees are the lifted functions, and the stack has `stack` bytes. -/
def env (stack : Nat) : Env :=
  mainSort.Example.env0 stack fun f args =>
    if f = "mainSort" then
      mainSort.entry (mainSort.Example.env stack) mainSort.Example.fuel args
    else if f = "fallbackSort" then
      fallbackSort.entry (fallbackSort.Example.env stack) mainSort.Example.fuel args
    else if f = "BZ2_bz__AssertH__fail" then throw (.exit 3)
    else ub "no such function"

/-- The memory after the call, or how it stops. -/
def run (stack : Nat) (bs : ByteArray) (wf : Nat) : Except Stop Mem :=
  match (entry (env stack) mainSort.Example.fuel [.ptr (.mem 3 0)]).run (mem bs wf) with
  | .ok (_, m') => .ok m'
  | .error e => .error e

/-- The run returns, `s->origPtr` is the Oracle's pointer, the bytes before the rotations in `ptr`
are its last column, and the block is as it was. -/
def good (stack : Nat) (bs : ByteArray) (wf : Nat) : Bool :=
  match run stack bs wf with
  | .error _ => false
  | .ok m' =>
    let (last, orig) := ExactBwt.bwt bs wf
    decode 32 (readBytes m'[3]!.bytes 48 4) == some (BitVec.ofNat 32 orig) &&
    (List.range bs.size).all fun i =>
      m'[1]!.bytes[i]! == Byte.val (bs.get! i).toBitVec &&
      match decode 32 (readBytes m'[0]!.bytes (4 * i) 4) with
      | some v => bs.get! ((v.toNat + bs.size - 1) % bs.size) == last.get! i
      | none => false

/-- `banana`. -/
def banana : ByteArray := "banana".toUTF8

/-! ## The preconditions can be met -/

/-- The memory of the runs meets the preconditions, for every block of 1 to 900000 bytes. -/
theorem pre (bs : ByteArray) (wf stack : Nat) (h0 : 0 < bs.size) (h1 : bs.size ≤ 900000)
    (hw : wf < 2 ^ 31) :
    Pre (env stack).glob (mem bs wf) 3 0 1 2 (state bs.size wf) (mainSort.Example.objs bs wf).ptr
      (mainSort.Example.objs bs wf).block (mainSort.Example.objs bs wf).ftab bs wf 0 := by
  obtain ⟨i1, i2, i3⟩ := mainSimpleSort.Example.incs_ok
  have hsz : ∀ (B : Array Byte) (o : Nat) (l : List Byte), (writeBytes B o l).size = B.size :=
    mainSort.writeBytes_size
  -- a field read back: the writes after it do not touch it
  have rd : ∀ (B : Array Byte) (o : Nat) (l : List Byte) (n : Nat), l.length = n →
      o + n ≤ B.size → readBytes (writeBytes B o l) o n = l := by
    rintro B o l _ rfl h
    exact mainSort.readBytes_writeBytes_same B o l h
  have skip : ∀ (B : Array Byte) (o p n : Nat) (l : List Byte), p + n ≤ o ∨ o + l.length ≤ p →
      readBytes (writeBytes B o l) p n = readBytes B p n := fun B o p n l h =>
    mainSort.readBytes_writeBytes_disjoint B p n o l (by omega)
  have lp : ∀ p, (encodePtr p).length = 8 := fun p => by simp [encodePtr]
  have l4 : ∀ v : BitVec 32, (encode 32 v).length = 4 := fun v => by simp [encode]
  exact
    { s_obj := rfl
      s_live := rfl
      s_writable := rfl
      s_size := by simp [state, fields, hsz]
      f_arr1 := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [lp, l4]; omega)]
        exact rd _ _ _ _ (lp _) (by simp)
      f_arr2 := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [lp, l4]; omega)]
        exact rd _ _ _ _ (lp _) (by simp [hsz])
      f_ftab := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [lp, l4]; omega)]
        exact rd _ _ _ _ (lp _) (by simp [hsz])
      f_ptr := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [lp, l4]; omega)]
        exact rd _ _ _ _ (lp _) (by simp [hsz])
      f_block := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [lp, l4]; omega)]
        exact rd _ _ _ _ (lp _) (by simp [hsz])
      f_wf := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [l4]; omega)]
        rw [rd _ _ _ _ (l4 _) (by simp [hsz])]
        exact fallbackSimpleSort.decode_encode32 _
      f_nblock := by
        simp only [state, fields, List.foldl]
        repeat rw [skip _ _ _ _ _ (by simp only [l4]; omega)]
        rw [rd _ _ _ _ (l4 _) (by simp [hsz])]
        exact fallbackSimpleSort.decode_encode32 _
      f_verb := by
        simp only [state, fields, List.foldl]
        rw [rd _ _ _ _ (l4 _) (by simp [hsz])]
        exact fallbackSimpleSort.decode_encode32 _
      wf_lt := hw
      quiet := quiet_of_lt_two (by decide)
      n_pos := h0
      n_le := h1
      p_obj := rfl
      p_live := rfl
      p_writable := rfl
      p_size := by simp [mainSort.Example.objs]
      b_obj := rfl
      b_live := rfl
      b_writable := rfl
      b_size := by
        have hb : bs.data.size = bs.size := rfl
        simp [mainSort.Example.objs]; omega
      b_bytes := mainSort.Example.block_words bs wf
      h_obj := rfl
      h_live := rfl
      h_writable := rfl
      h_size := by simp [mainSort.Example.objs]
      h_clean := fun hn x _ hx => by
        have hx' : x < 4 * 65537 := by omega
        simp only [mainSort.Example.objs]
        rw [getElem!_pos _ x (by simpa using hx'), Array.getElem_replicate]
        exact fun h => by cases h
      sb_ne_pb := by decide
      sb_ne_bb := by decide
      sb_ne_fb := by decide
      pb_ne_bb := by decide
      pb_ne_fb := by decide
      bb_ne_fb := by decide
      incs := ⟨4, _, rfl, rfl, i1, i2, i3, by decide, by decide, by decide⟩ }

/-- Nothing of the caller's is on the stack, so the room is `stack` bytes. -/
theorem room (bs : ByteArray) (wf stack : Nat) :
    StackRoom (env stack) (mem bs wf) 4704 ↔ 4704 ≤ stack := by
  have : Mem.stackUse (mem bs wf) = 0 := rfl
  unfold StackRoom
  rw [this, Nat.zero_add]
  rfl

/-! ## Runs -/

-- Below 10000 bytes. `abab` repeats a shorter block, so the order of equal rotations counts.
#guard good 4704 banana 30 && good 4704 "abab".toUTF8 30 && good 4704 "a".toUTF8 30
-- The main sort finishes. The stack has exactly 4704 bytes.
#guard (MainSort.sort? mixed 30).isSome && good 4704 mixed 30
-- The main sort spends its budget, and the fallback sort runs. The block repeats two bytes.
#guard (MainSort.sort? periodic 1).isNone && good 4704 periodic 1

-- On an empty block the assertion fails (`blocksort.c:1088`): `Pre.n_pos` is needed.
#guard match run 4704 ByteArray.empty 30 with
  | .error e => e == .exit 3
  | .ok _ => false

/-! ## The stack bound is tight -/

/-- How the run stops, if it does. -/
def stop? (stack : Nat) (bs : ByteArray) (wf : Nat) : Option Stop :=
  match run stack bs wf with
  | .error e => some e
  | .ok _ => none

-- One 16-byte step less stops with `Stop.stack`, in the main sort.
#guard stop? 4688 mixed 30 == some .stack

end Bzip2.Bridge.Fn.BZ2_blockSort.Example

import Bzip2.Oracle.Decompress.Block
import Bzip2.Proofs.Rle.Runs

/-!
# RLE1 decoding: the oracle's `unRLE` is the specification's `decodeRle1`

`Bzip2.Oracle.Decompress.Block.unRLE` is the output loop of `unRLE_obuf_to_output_FAST`
(`bzlib.c:542-587`): it takes the block's bytes from the inverse-BWT walk one `Walk.next` step
at a time and writes each run when it has found its end. `unRLE_eq` proves that, whatever bytes
the walk yields, it writes the specification's `Rle1.decodeRle1` of the block's bytes and folds
them into the CRC, or fails exactly when the block ends right after four equal bytes (`cut`,
which is `Rle1.Truncated` by `cut_eq_true_iff`). `output_eq` says the same of a whole block
once `origPtr` and the byte counts have passed their checks (`decompress.c:497-522`): the block's
bytes are `walkFrom`, the first `nblock` bytes of the walk from `origPtr`, and the CRC of the
decoded bytes is then compared with the stored one (`bzlib.c:824-831`).

Choices. The walk is kept abstract: `walkBytes` lists the bytes it yields, so the statements hold
for any table, randomised or not; that the walk yields the inverse BWT belongs to the BWT
proofs. The block's bytes are those the C loop reads while `nblock_used ≤ nblock`; the byte it
reads after them, which tells it that the last run has ended, is not one of them (`blockFrom`).
The output is the `ByteArray` whose data is the output before the call followed by the decoded
bytes.

Edge cases, all decided by the loop's tests on `nblock_used` (`bzlib.c:557-561`): a run of 1
to 3 bytes may end the block; four equal bytes are followed by a count byte and one more byte
even past the end (`bzlib.c:582-586`), after which `nblock_used` is `nblock + 2` and the C
function returns `True`, which `BZ2_bzDecompress` turns into `BZ_DATA_ERROR` (`bzlib.c:823`).
Each pass of the loop reads at least one byte, so the fuel `nblock + 1` that `output` gives
never runs out.
-/

namespace Bzip2.Proofs.Rle.Output

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Spec.Rle1 Bzip2.Proofs.Rle.Runs

/-- The first `n` bytes that the walk `w` yields, one `Walk.next` step each. -/
def walkBytes (tt : Array UInt32) (randomised : Bool) (w : Walk) : Nat → List UInt8
  | 0 => []
  | n + 1 => (w.next tt randomised).1 :: walkBytes tt randomised (w.next tt randomised).2 n

theorem next_used (tt : Array UInt32) (randomised : Bool) (w : Walk) :
    (w.next tt randomised).2.used = w.used + 1 := by
  unfold Walk.next
  split <;> rfl

/-- Whether the decoder is left right after four equal bytes, with no count byte. -/
def cut (xs : List UInt8) : Bool :=
  match (decState xs).run with
  | some (_, 4) => true
  | _ => false

/-- What `unRLE` returns for the block bytes `xs`, from the output `out` and CRC state `crc`:
the spec's decoding of `xs` appended and folded into the CRC, or the error of a block that
ends right after four equal bytes. -/
def result (out : ByteArray) (crc : UInt32) (xs : List UInt8) :
    Except Error (ByteArray × UInt32) :=
  if cut xs then .error (.data "Block: run cut off by the block end")
  else .ok (⟨out.data ++ (decodeRle1 xs).toArray⟩, (decodeRle1 xs).foldl Crc.updateByte crc)

theorem emit_eq (out : ByteArray) (crc : UInt32) (ch : UInt8) (n : Nat) :
    emit out crc ch n =
      (⟨out.data ++ (List.replicate n ch).toArray⟩,
        (List.replicate n ch).foldl Crc.updateByte crc) := by
  induction n generalizing out crc with
  | zero => simp [emit]
  | succ n ih =>
    rw [emit, ih]
    simp only [ByteArray.push, Prod.mk.injEq, ByteArray.mk.injEq]
    refine ⟨?_, by simp [List.replicate_succ]⟩
    rw [← Array.append_singleton, Array.append_assoc]
    congr 1
    simp [List.replicate_succ]

theorem result_of (out : ByteArray) (crc : UInt32) (xs ys o : List UInt8)
    (hout : (decState xs).out = o ++ (decState ys).out) (hcut : cut xs = cut ys) :
    result out crc xs =
      result ⟨out.data ++ o.toArray⟩ (o.foldl Crc.updateByte crc) ys := by
  unfold result decodeRle1
  rw [hcut, hout]
  simp

theorem result_of_foldl (out : ByteArray) (crc : UInt32) (xs ys o : List UInt8)
    (h : decState xs = ys.foldl decStep { out := o, run := none }) :
    result out crc xs =
      result ⟨out.data ++ o.toArray⟩ (o.foldl Crc.updateByte crc) ys := by
  apply result_of
  · rw [h, foldl_out]
    rfl
  · unfold cut
    rw [h, foldl_run]
    rfl

theorem result_nil (out : ByteArray) (crc : UInt32) : result out crc [] = .ok (out, crc) := by
  simp [result, cut, decState, decodeRle1]

/-! The decoder's states after the runs `unRLE` reads in one pass. -/

theorem decState_one (k0 k1 : UInt8) (ys : List UInt8) (h : k1 ≠ k0) :
    decState (k0 :: k1 :: ys) = (k1 :: ys).foldl decStep { out := [k0], run := none } := by
  simp only [decState, List.foldl_cons]
  rw [show decStep {} k0 = { out := [k0], run := some (k0, 1) } by simp [decStep],
    decStep_ne _ k0 k1 1 (by omega) h]

theorem decState_two (k0 k2 : UInt8) (ys : List UInt8) (h : k2 ≠ k0) :
    decState (k0 :: k0 :: k2 :: ys) =
      (k2 :: ys).foldl decStep { out := [k0, k0], run := none } := by
  simp only [decState, List.foldl_cons]
  rw [show decStep (decStep {} k0) k0 = { out := [k0, k0], run := some (k0, 2) } by
      simp [decStep],
    decStep_ne _ k0 k2 2 (by omega) h]

theorem decState_three (k0 k3 : UInt8) (ys : List UInt8) (h : k3 ≠ k0) :
    decState (k0 :: k0 :: k0 :: k3 :: ys) =
      (k3 :: ys).foldl decStep { out := [k0, k0, k0], run := none } := by
  simp only [decState, List.foldl_cons]
  rw [show decStep (decStep (decStep {} k0) k0) k0 =
      { out := [k0, k0, k0], run := some (k0, 3) } by simp [decStep],
    decStep_ne _ k0 k3 3 (by omega) h]

theorem decState_four (k0 cnt : UInt8) (ys : List UInt8) :
    decState (k0 :: k0 :: k0 :: k0 :: cnt :: ys) =
      ys.foldl decStep { out := List.replicate (cnt.toNat + 4) k0, run := none } := by
  simp only [decState, List.foldl_cons]
  congr 1
  rw [Nat.add_comm, List.replicate_add]
  simp [decStep]

/-- The bytes of a block of `nblock` bytes from the byte `k0` on, where the walk `w` has just
read `k0`: none if `k0` lies past the end of the block. -/
def blockFrom (tt : Array UInt32) (randomised : Bool) (nblock : Nat) (w : Walk) (k0 : UInt8) :
    List UInt8 :=
  if w.used ≤ nblock then k0 :: walkBytes tt randomised w (nblock - w.used) else []

theorem blockFrom_step {tt : Array UInt32} {randomised : Bool} {nblock : Nat} {w w1 : Walk}
    {k0 k1 : UInt8} (hle : w.used ≤ nblock) (hn : w.next tt randomised = (k1, w1)) :
    blockFrom tt randomised nblock w k0 = k0 :: blockFrom tt randomised nblock w1 k1 := by
  have hu : w1.used = w.used + 1 := by rw [← next_used tt randomised w, hn]
  unfold blockFrom
  rw [ite_eq_left hle]
  by_cases h : w1.used ≤ nblock
  · rw [ite_eq_left h, show nblock - w.used = nblock - w1.used + 1 by omega, walkBytes, hn]
  · rw [ite_eq_right h, show nblock - w.used = 0 by omega, walkBytes]

theorem blockFrom_end {tt : Array UInt32} {randomised : Bool} {nblock : Nat} {w : Walk}
    {k0 : UInt8} (h : nblock < w.used) : blockFrom tt randomised nblock w k0 = [] := by
  unfold blockFrom
  rw [ite_eq_right (by omega)]

/-- The bytes after a run of fewer than four bytes `k0`: none, or another byte first. -/
def Ends (k0 : UInt8) (ys : List UInt8) : Prop :=
  ys = [] ∨ ∃ k zs, ys = k :: zs ∧ k ≠ k0

theorem result_run (out : ByteArray) (crc : UInt32) (k0 : UInt8) (j : Nat) (ys : List UInt8)
    (hj1 : 1 ≤ j) (hj : j ≤ 3) (hys : Ends k0 ys)
    (hdec : ∀ k zs, k ≠ k0 → decState (List.replicate j k0 ++ k :: zs) =
      (k :: zs).foldl decStep { out := List.replicate j k0, run := none }) :
    result out crc (List.replicate j k0 ++ ys) =
      result (emit out crc k0 j).1 (emit out crc k0 j).2 ys := by
  rw [emit_eq]
  rcases hys with rfl | ⟨k, zs, rfl, hk⟩
  · apply result_of
    · rw [List.append_nil, decState, foldl_replicate [] k0 j hj1 (by omega)]
      simp [decState]
    · rw [List.append_nil]
      unfold cut decState
      rw [foldl_replicate [] k0 j hj1 (by omega)]
      simp only [List.foldl_nil]
      split <;> simp_all
  · exact result_of_foldl _ _ _ _ _ (hdec k zs hk)

theorem result_one (out : ByteArray) (crc : UInt32) (k0 : UInt8) (ys : List UInt8)
    (hys : Ends k0 ys) :
    result out crc (k0 :: ys) = result (emit out crc k0 1).1 (emit out crc k0 1).2 ys :=
  result_run out crc k0 1 ys (by omega) (by omega) hys (fun k zs hk => decState_one k0 k zs hk)

theorem result_two (out : ByteArray) (crc : UInt32) (k0 : UInt8) (ys : List UInt8)
    (hys : Ends k0 ys) :
    result out crc (k0 :: k0 :: ys) =
      result (emit out crc k0 2).1 (emit out crc k0 2).2 ys :=
  result_run out crc k0 2 ys (by omega) (by omega) hys (fun k zs hk => decState_two k0 k zs hk)

theorem result_three (out : ByteArray) (crc : UInt32) (k0 : UInt8) (ys : List UInt8)
    (hys : Ends k0 ys) :
    result out crc (k0 :: k0 :: k0 :: ys) =
      result (emit out crc k0 3).1 (emit out crc k0 3).2 ys :=
  result_run out crc k0 3 ys (by omega) (by omega) hys (fun k zs hk => decState_three k0 k zs hk)

theorem result_four (out : ByteArray) (crc : UInt32) (k0 cnt : UInt8) (ys : List UInt8) :
    result out crc (k0 :: k0 :: k0 :: k0 :: cnt :: ys) =
      result (emit out crc k0 (cnt.toNat + 4)).1 (emit out crc k0 (cnt.toNat + 4)).2 ys := by
  rw [emit_eq]
  exact result_of_foldl _ _ _ _ _ (decState_four k0 cnt ys)

theorem result_cut (out : ByteArray) (crc : UInt32) (k0 : UInt8) :
    result out crc [k0, k0, k0, k0] = .error (.data "Block: run cut off by the block end") := by
  simp [result, cut, decState, decStep]

theorem ends_blockFrom {tt : Array UInt32} {randomised : Bool} {nblock : Nat} {w : Walk}
    {k0 k : UInt8} (h : w.used ≤ nblock → k ≠ k0) :
    Ends k0 (blockFrom tt randomised nblock w k) := by
  unfold blockFrom Ends
  split
  · rename_i hw
    exact Or.inr ⟨k, _, rfl, h hw⟩
  · exact Or.inl rfl

/-- One pass of `unRLE`, with the passes after it given (`hrec`): the run it reads, from `k0`
on, decodes as the specification does. -/
theorem unRLE_pass (tt : Array UInt32) (randomised : Bool) (nblock fuel : Nat) (w : Walk)
    (k0 : UInt8) (out : ByteArray) (crc : UInt32) (hle : w.used ≤ nblock)
    (hrec : ∀ (w' : Walk) (k' : UInt8) (out' : ByteArray) (crc' : UInt32),
      w'.used ≤ nblock + 1 → w.used < w'.used →
      unRLE tt randomised nblock w' k' out' crc' fuel =
        result out' crc' (blockFrom tt randomised nblock w' k'))
    (hcut : ∀ (w' : Walk) (k' : UInt8) (out' : ByteArray) (crc' : UInt32),
      w'.used = nblock + 2 → w'.used = w.used + 5 →
      unRLE tt randomised nblock w' k' out' crc' fuel =
        .error (.data "Block: run cut off by the block end")) :
    unRLE tt randomised nblock w k0 out crc (fuel + 1) =
      result out crc (blockFrom tt randomised nblock w k0) := by
  rcases hn1 : w.next tt randomised with ⟨k1, w1⟩
  rcases hn2 : w1.next tt randomised with ⟨k2, w2⟩
  rcases hn3 : w2.next tt randomised with ⟨k3, w3⟩
  rcases hn4 : w3.next tt randomised with ⟨cnt, w4⟩
  rcases hn5 : w4.next tt randomised with ⟨k5, w5⟩
  have hu1 : w1.used = w.used + 1 := by rw [← next_used tt randomised w, hn1]
  have hu2 : w2.used = w1.used + 1 := by rw [← next_used tt randomised w1, hn2]
  have hu3 : w3.used = w2.used + 1 := by rw [← next_used tt randomised w2, hn3]
  have hu4 : w4.used = w3.used + 1 := by rw [← next_used tt randomised w3, hn4]
  have hu5 : w5.used = w4.used + 1 := by rw [← next_used tt randomised w4, hn5]
  have h1 : (w.used == nblock + 1) = false := by
    rw [beq_eq_false_iff_ne]
    omega
  have h2 : ¬ w.used > nblock + 1 := by omega
  rw [unRLE]
  simp only [h1, h2, hn1, hn2, hn3, hn4, hn5, Bool.false_eq_true, ↓reduceIte]
  rw [blockFrom_step hle hn1]
  by_cases hA : (w1.used == nblock + 1 || k1 != k0) = true
  · rw [ite_eq_left hA, hrec w1 k1 _ _ (by omega) (by omega), result_one]
    refine ends_blockFrom fun hw => ?_
    simpa [Nat.ne_of_lt (Nat.lt_succ_of_le hw)] using hA
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hA
  obtain ⟨hw1, rfl⟩ := hA
  rw [ite_eq_right (by simp [hw1]), blockFrom_step (by omega) hn2]
  by_cases hB : (w2.used == nblock + 1 || k2 != k1) = true
  · rw [ite_eq_left hB, hrec w2 k2 _ _ (by omega) (by omega), result_two]
    refine ends_blockFrom fun hw => ?_
    simpa [Nat.ne_of_lt (Nat.lt_succ_of_le hw)] using hB
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hB
  obtain ⟨hw2, rfl⟩ := hB
  rw [ite_eq_right (by simp [hw2]), blockFrom_step (by omega) hn3]
  by_cases hC : (w3.used == nblock + 1 || k3 != k2) = true
  · rw [ite_eq_left hC, hrec w3 k3 _ _ (by omega) (by omega), result_three]
    refine ends_blockFrom fun hw => ?_
    simpa [Nat.ne_of_lt (Nat.lt_succ_of_le hw)] using hC
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hC
  obtain ⟨hw3, rfl⟩ := hC
  rw [ite_eq_right (by simp [hw3]), blockFrom_step (by omega) hn4]
  by_cases hw4 : w4.used ≤ nblock
  · rw [hrec w5 k5 _ _ (by omega) (by omega), blockFrom_step hw4 hn5, result_four]
  · rw [blockFrom_end (by omega), result_cut, hcut w5 k5 _ _ (by omega) (by omega)]

/-- `unRLE` from the walk `w`, which has just read the byte `k0`, decodes the rest of the block
as the specification does (`result`), given one pass of fuel per byte left. -/
theorem unRLE_eq (tt : Array UInt32) (randomised : Bool) (nblock : Nat) (fuel : Nat) :
    ∀ (w : Walk) (k0 : UInt8) (out : ByteArray) (crc : UInt32),
      w.used ≤ nblock + 1 → nblock + 1 - w.used < fuel →
      unRLE tt randomised nblock w k0 out crc fuel =
        result out crc (blockFrom tt randomised nblock w k0) := by
  induction fuel with
  | zero => intro w k0 out crc _ h; omega
  | succ fuel ih =>
    intro w k0 out crc hw hfuel
    by_cases hend : w.used = nblock + 1
    · rw [unRLE, blockFrom_end (by omega), result_nil]
      simp [hend]
    refine unRLE_pass tt randomised nblock fuel w k0 out crc (by omega)
      (fun w' k' out' crc' h1 h2 => ih w' k' out' crc' h1 (by omega)) ?_
    intro w' k' out' crc' h1 h2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [unRLE]
    have h3 : (w'.used == nblock + 1) = false := by
      rw [beq_eq_false_iff_ne]
      omega
    have h4 : w'.used > nblock + 1 := by omega
    simp [h3, h4]

theorem cut_eq_true_iff (xs : List UInt8) : cut xs = true ↔ Truncated xs := by
  unfold cut Truncated
  split
  · rename_i c h
    exact ⟨fun _ => ⟨c, h⟩, fun _ => rfl⟩
  · rename_i h
    simp only [Bool.false_eq_true, false_iff, not_exists]
    exact fun c hc => h c hc

/-- The walk of `output`, before its first step: at the link of entry `origPtr`
(`decompress.c:572`), nothing read, the randomisation mask at its start. -/
def start (tt : Array UInt32) (origPtr : Nat) : Walk :=
  { tPos := (tt[origPtr]! >>> 8).toNat, used := 0, rand := Rand.init }

/-- The bytes of a block once `origPtr` and the counts are checked: the first `nblock` bytes of
the walk from `origPtr`. -/
def walkFrom (tt : Array UInt32) (randomised : Bool) (origPtr nblock : Nat) : List UInt8 :=
  walkBytes tt randomised (start tt origPtr) nblock

/-- `output` once `origPtr < nblock` and `cftab` has succeeded: the spec's RLE1 decoding of the
walk's bytes, an error if they end right after four equal bytes, and the CRC check. -/
theorem output_eq (h : Decompress.Header.Header) (b : Decompress.Symbols.Block) (c : Array Nat)
    (hptr : h.origPtr < b.tt.size) (hc : cftab b.unzftab b.tt.size = .ok c) :
    output h b =
      let xs := walkFrom (links b.tt c) h.blockRandomised h.origPtr b.tt.size
      if cut xs then .error (.data "Block: run cut off by the block end")
      else if Crc.finalise ((decodeRle1 xs).foldl Crc.updateByte Crc.init) != h.storedBlockCRC
      then .error (.data "Block: block CRC mismatch")
      else .ok { bytes := ⟨(decodeRle1 xs).toArray⟩,
                 blockCRC := Crc.finalise ((decodeRle1 xs).foldl Crc.updateByte Crc.init) } := by
  have hnptr : ¬ h.origPtr ≥ b.tt.size := by omega
  have hstart : Walk.mk ((links b.tt c)[h.origPtr]! >>> 8).toNat 0 Rand.init =
      start (links b.tt c) h.origPtr := rfl
  simp only [output, hnptr, ↓reduceIte, hc, bind, Except.bind, hstart]
  rcases hn : (start (links b.tt c) h.origPtr).next (links b.tt c) h.blockRandomised with
    ⟨k0, w1⟩
  have hu : w1.used = 1 := by
    rw [← show (start (links b.tt c) h.origPtr).used + 1 = 1 from rfl,
      ← next_used (links b.tt c) h.blockRandomised, hn]
  have hxs : walkFrom (links b.tt c) h.blockRandomised h.origPtr b.tt.size =
      blockFrom (links b.tt c) h.blockRandomised b.tt.size w1 k0 := by
    obtain ⟨n, hn'⟩ : ∃ n, b.tt.size = n + 1 := ⟨b.tt.size - 1, by omega⟩
    rw [walkFrom, hn', walkBytes, hn, blockFrom, ite_eq_left (by omega), hu]
    rfl
  simp only
  rw [unRLE_eq _ _ _ _ w1 k0 _ _ (by omega) (by omega), ← hxs]
  unfold result
  have hempty : (ByteArray.emptyWithCapacity b.tt.size).data = #[] := rfl
  by_cases hcut : cut (walkFrom (links b.tt c) h.blockRandomised h.origPtr b.tt.size) = true
  · simp only [hcut, ↓reduceIte]
  · simp only [hcut, Bool.false_eq_true, ↓reduceIte, hempty, Array.empty_append]
    split <;> rfl

end Bzip2.Proofs.Rle.Output

import Bzip2.Oracle.Stream.Decompress.Output
import Bzip2.Oracle.Decompress.Block
import Bzip2.Proofs.Rle.Output
import Bzip2.Proofs.Rle.Split

/-!
# Stream invariance: the output stage writes the block as `unRLE` does

`rem o` is what the output stage still has to write from the state `o` if it had unlimited room,
and whether the walk then ends in a run cut off by the end of the block. Both loops of
`Bzip2.Oracle.Stream.Decompress.Output.run` refine it, whatever the room of each call: a call
that does not report the block corrupt writes the first `avail` bytes of `rem` and leaves the
rest (`run_spec`), and a call never reports it corrupt unless `rem` ends cut off
(`corrupt_false_of_flag`). A block is written out exactly when `rem` is empty and not cut off
(`finished_iff`). From the state `Parser.finishBlock` makes, `Block.unRLE` writes the bytes of
`rem` (`unRLE_of_rem_of_one_le`).

The definitions:
* `readRun` reads one run of RLE1 from the walk as the small loop does (`bzlib.c:782-800`): a
  run of one to three bytes ends at a different byte or at the end of the block, four equal
  bytes are followed by a count and then by the next byte.
* `tail` is what the walk still gives, run by run, until `nblock_used` is `nblock + 1`. Past that
  (four equal bytes at the end of the block, whose count and next byte are read from past it,
  `bzlib.c:779-780`) it is cut off. It recurses on `nblock + 1 - nblock_used`, without fuel.
* `rem o` is the `stateOutLen` pending copies of `stateOutCh`, then `tail` of the walk and `k0`.
  At the end of the block `k0` is not looked at: there the loops keep either the byte after the
  run or the run's own byte (`bzlib.c:642-643` against `bzlib.c:785`), and `rem` does not tell
  them apart.

The proofs: each loop writes, by induction on its fuel, the first `avail` bytes of what is left
and folds them into the CRC (`Writes`), as long as the fuel is enough: the small loop takes a
step of the walk at each pass but the last, the fast loop at each three entries (`cost`). The
fast loop's entries other than the top have their own remainders (`remAt`): at
`s_state_out_len_eq_one` the last byte of the run is left whatever `len` says, and before a new
run nothing of a run is. Corruption is reported only where `tail` is cut off.

The stub `unRLE_of_rem` does not hold as stated (`not_unRLE_of_rem`): its walk may not have taken
any step, and `unRLE` then needs `nb + 2` passes, one more than the `nb + 1` of the statement,
when every run of the block is one byte. `unRLE_of_rem_of_one_le` adds `1 ≤ w.used`, which holds
for the walk `Parser.finishBlock` hands over: it has read `k0`.
-/

namespace Bzip2.Proofs.StreamInvariance.Output

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress

/-- The run of the byte `k0` that the walk `w` reads next in a block of `nb` bytes: its length,
the byte read after it and the walk then. -/
def readRun (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8) :
    Nat × UInt8 × Walk :=
  let (k1, w) := w.next tt rnd
  if w.used == nb + 1 then (1, k0, w)
  else if k1 != k0 then (1, k1, w)
  else
    let (k1, w) := w.next tt rnd
    if w.used == nb + 1 then (2, k0, w)
    else if k1 != k0 then (2, k1, w)
    else
      let (k1, w) := w.next tt rnd
      if w.used == nb + 1 then (3, k0, w)
      else if k1 != k0 then (3, k1, w)
      else
        let (k1, w) := w.next tt rnd
        let (k0, w) := w.next tt rnd
        (k1.toNat + 4, k0, w)

/-- A run takes at least one step of the walk and has at least one byte. -/
theorem readRun_spec (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8) :
    w.used < (readRun tt rnd nb w k0).2.2.used ∧ 1 ≤ (readRun tt rnd nb w k0).1 := by
  rcases hn1 : w.next tt rnd with ⟨k1, w1⟩
  rcases hn2 : w1.next tt rnd with ⟨k2, w2⟩
  rcases hn3 : w2.next tt rnd with ⟨k3, w3⟩
  rcases hn4 : w3.next tt rnd with ⟨k4, w4⟩
  rcases hn5 : w4.next tt rnd with ⟨k5, w5⟩
  have hu1 : w1.used = w.used + 1 := by rw [← Rle.Output.next_used tt rnd w, hn1]
  have hu2 : w2.used = w1.used + 1 := by rw [← Rle.Output.next_used tt rnd w1, hn2]
  have hu3 : w3.used = w2.used + 1 := by rw [← Rle.Output.next_used tt rnd w2, hn3]
  have hu4 : w4.used = w3.used + 1 := by rw [← Rle.Output.next_used tt rnd w3, hn4]
  have hu5 : w5.used = w4.used + 1 := by rw [← Rle.Output.next_used tt rnd w4, hn5]
  simp only [readRun, hn1, hn2, hn3, hn4, hn5]
  split_ifs <;> dsimp only <;> omega

/-- What the walk `w` of a block of `nb` bytes, with the byte `k0` read and not yet written,
still gives: the bytes, and whether it ends in a run cut off by the end of the block. -/
def tail (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8) :
    List UInt8 × Bool :=
  if w.used = nb + 1 then ([], false)
  else if nb + 1 < w.used then ([], true)
  else
    let t := tail tt rnd nb (readRun tt rnd nb w k0).2.2 (readRun tt rnd nb w k0).2.1
    (List.replicate (readRun tt rnd nb w k0).1 k0 ++ t.1, t.2)
termination_by nb + 1 - w.used
decreasing_by
  have := (readRun_spec tt rnd nb w k0).1
  omega

/-- At the end of the block (`nblock_used = nblock + 1`) nothing is left. -/
theorem tail_of_eq {tt : Array UInt32} {rnd : Bool} {nb : Nat} {w : Walk} (k0 : UInt8)
    (h : w.used = nb + 1) : tail tt rnd nb w k0 = ([], false) := by
  rw [tail, ite_eq_left h]

/-- Past the end of the block nothing is left, and the block is cut off. -/
theorem tail_of_lt {tt : Array UInt32} {rnd : Bool} {nb : Nat} {w : Walk} (k0 : UInt8)
    (h : nb + 1 < w.used) : tail tt rnd nb w k0 = ([], true) := by
  rw [tail, ite_eq_right (by omega), ite_eq_left h]

/-- Inside the block, what is left is the next run and what follows it. -/
theorem tail_of_le {tt : Array UInt32} {rnd : Bool} {nb : Nat} {w : Walk} (k0 : UInt8)
    (h : w.used ≤ nb) : tail tt rnd nb w k0 =
      (List.replicate (readRun tt rnd nb w k0).1 k0 ++
          (tail tt rnd nb (readRun tt rnd nb w k0).2.2 (readRun tt rnd nb w k0).2.1).1,
        (tail tt rnd nb (readRun tt rnd nb w k0).2.2 (readRun tt rnd nb w k0).2.1).2) := by
  rw [tail, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What is still to write after `len` copies of `ch` are pending, the walk is at `w` and the
byte `k0` is read and not yet written: the bytes and the cut-off flag. -/
def remFrom (tt : Array UInt32) (rnd : Bool) (nb len : Nat) (ch : UInt8) (w : Walk)
    (k0 : UInt8) : List UInt8 × Bool :=
  (List.replicate len ch ++ (tail tt rnd nb w k0).1, (tail tt rnd nb w k0).2)

/-- The bytes the output stage still has to write from `o` (the pending copies of `stateOutCh`,
then what `Block.unRLE` writes from the walk and `k0`) and whether the walk ends in a run cut off
by the end of the block (`unRLE`'s error). -/
def rem (o : Output.State) : List UInt8 × Bool :=
  remFrom o.tt o.randomised o.nblock o.stateOutLen o.stateOutCh o.walk o.k0

/-! ### The registers of the loops -/

/-- `Regs.write n` appends `n` copies of the run's byte, folds them into the CRC and
takes them off the run and the room. -/
theorem write_eq (r : Output.Regs) (n : Nat) :
    (r.write n).out.data.toList = r.out.data.toList ++ List.replicate n r.ch ∧
    (r.write n).crc = (List.replicate n r.ch).foldl Crc.updateByte r.crc ∧
    (r.write n).len = r.len - n ∧ (r.write n).avail = r.avail - n ∧ (r.write n).ch = r.ch ∧
    (r.write n).k0 = r.k0 ∧ (r.write n).walk = r.walk := by
  have h := Rle.Output.emit_eq r.out r.crc r.ch n
  simp only [Output.Regs.write, h]
  simp

/-- What `r` still has to write in a block of `nb` bytes. -/
def regsRem (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs) :
    List UInt8 × Bool :=
  remFrom tt rnd nb r.len r.ch r.walk r.k0

/-- What a loop that starts from the registers `r`, with `rest` still to write, must return:
`res` reports the block corrupt only if `rest` ends cut off; otherwise it wrote the first
`r.avail` bytes of `rest` and has the others still to write. -/
def Writes (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs)
    (rest : List UInt8 × Bool) (res : Output.Regs × Bool) : Prop :=
  (res.2 = true → rest.2 = true) ∧
  (res.2 = false →
    res.1.out.data.toList = r.out.data.toList ++ rest.1.take r.avail ∧
    regsRem tt rnd nb res.1 = (rest.1.drop r.avail, rest.2) ∧
    res.1.crc = (rest.1.take r.avail).foldl Crc.updateByte r.crc ∧
    res.1.avail = r.avail - min r.avail rest.1.length)

/-- Writing `p` first, then what is left from `r1`, is writing `p ++ rest1` from `r`, when
`p` fits in the room. -/
theorem writes_prefix {tt : Array UInt32} {rnd : Bool} {nb : Nat} {r r1 : Output.Regs}
    {rest1 : List UInt8 × Bool} {res : Output.Regs × Bool} (p : List UInt8)
    (hp : p.length ≤ r.avail) (hout : r1.out.data.toList = r.out.data.toList ++ p)
    (hcrc : r1.crc = p.foldl Crc.updateByte r.crc) (hav : r1.avail = r.avail - p.length)
    (h : Writes tt rnd nb r1 rest1 res) : Writes tt rnd nb r (p ++ rest1.1, rest1.2) res := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun hc => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := h2 hc
  rw [List.take_append, List.take_of_length_le hp,
    List.drop_append, List.drop_eq_nil_of_le hp, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g1, hout, hav, List.append_assoc]
  · rw [g2, hav]
  · rw [g3, hcrc, hav, List.foldl_append]
  · rw [g4, hav, List.length_append]
    omega

/-- A loop that returns with no room left has written all the room. -/
theorem writes_stop {tt : Array UInt32} {rnd : Bool} {nb : Nat} (r : Output.Regs)
    (h : r.avail = 0) : Writes tt rnd nb r (regsRem tt rnd nb r) (r, false) := by
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  simp [h]

/-- A loop that returns at the end of the block with nothing written has written the rest,
which is empty. -/
theorem writes_done {tt : Array UInt32} {rnd : Bool} {nb : Nat} (r r' : Output.Regs)
    (hout : r'.out = r.out) (hcrc : r'.crc = r.crc) (hav : r'.avail = r.avail)
    (hrem : regsRem tt rnd nb r' = ([], false)) : Writes tt rnd nb r ([], false) (r', false) := by
  refine ⟨fun h => by simp at h, fun _ => ?_⟩
  simp [hout, hcrc, hav, hrem]

/-- A loop that reports the block corrupt meets `Writes` when the rest ends cut off. -/
theorem writes_corrupt {tt : Array UInt32} {rnd : Bool} {nb : Nat} (r r' : Output.Regs)
    (rest : List UInt8 × Bool) (h : rest.2 = true) : Writes tt rnd nb r rest (r', true) :=
  ⟨fun _ => h, fun h => by simp at h⟩

/-! ### The small loop -/

/-- The registers after the small loop reads the run of `r.k0` (`bzlib.c:782-800`). -/
def afterRun (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs) : Output.Regs :=
  { r with len := (readRun tt rnd nb r.walk r.k0).1, ch := r.k0,
           k0 := (readRun tt rnd nb r.walk r.k0).2.1,
           walk := (readRun tt rnd nb r.walk r.k0).2.2 }

/-- One pass of the small loop (`bzlib.c:761-801`): the pending run as the room permits,
then the tests on the room and the end of the block, then the next run as `readRun` reads it. -/
theorem smallLoop_succ (tt : Array UInt32) (rnd : Bool) (nb fuel : Nat) (r : Output.Regs) :
    Output.smallLoop tt rnd nb (fuel + 1) r =
      let r1 := r.write (min r.len r.avail)
      if r1.avail == 0 then (r1, false)
      else if r1.walk.used == nb + 1 then (r1, false)
      else if r1.walk.used > nb + 1 then (r1, true)
      else Output.smallLoop tt rnd nb fuel (afterRun tt rnd nb r1) := by
  rw [Output.smallLoop]
  generalize r.write (min r.len r.avail) = r1
  dsimp only
  rcases hn1 : r1.walk.next tt rnd with ⟨k1, w1⟩
  rcases hn2 : w1.next tt rnd with ⟨k2, w2⟩
  rcases hn3 : w2.next tt rnd with ⟨k3, w3⟩
  rcases hn4 : w3.next tt rnd with ⟨k4, w4⟩
  rcases hn5 : w4.next tt rnd with ⟨k5, w5⟩
  simp only [afterRun, readRun, hn1, hn2, hn3, hn4, hn5]
  split_ifs <;> rfl

/-- Writing `n` bytes of the pending run takes them off the front of what is left. -/
theorem regsRem_write (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs) (n : Nat)
    (hn : n ≤ r.len) : regsRem tt rnd nb r =
      (List.replicate n r.ch ++ (regsRem tt rnd nb (r.write n)).1,
        (regsRem tt rnd nb (r.write n)).2) := by
  obtain ⟨-, -, wl, -, wch, wk, ww⟩ := write_eq r n
  simp only [regsRem, remFrom, wl, wch, wk, ww, ← List.append_assoc, ← List.replicate_add]
  rw [Nat.add_sub_cancel' hn]

/-- With no run pending, reading the next run does not change what is left. -/
theorem regsRem_afterRun (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs)
    (hl : r.len = 0) (hu : r.walk.used ≤ nb) :
    regsRem tt rnd nb r = regsRem tt rnd nb (afterRun tt rnd nb r) := by
  simp only [regsRem, remFrom, hl, List.replicate_zero, List.nil_append, afterRun]
  rw [tail_of_le _ hu]

/-- With no run pending at the end of the block, nothing is left. -/
theorem regsRem_of_eq (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs)
    (hl : r.len = 0) (hu : r.walk.used = nb + 1) : regsRem tt rnd nb r = ([], false) := by
  simp [regsRem, remFrom, hl, tail_of_eq _ hu]

/-- Past the end of the block, what is left ends cut off. -/
theorem regsRem_of_lt (tt : Array UInt32) (rnd : Bool) (nb : Nat) (r : Output.Regs)
    (hu : nb + 1 < r.walk.used) : (regsRem tt rnd nb r).2 = true := by
  simp [regsRem, remFrom, tail_of_lt _ hu]

/-- The small loop, given one pass per step of the walk left and one more, writes what is left
to write as far as the room goes. -/
theorem smallLoop_spec (tt : Array UInt32) (rnd : Bool) (nb : Nat) (fuel : Nat) :
    ∀ r : Output.Regs, nb + 2 ≤ fuel + r.walk.used → 0 < fuel →
      Writes tt rnd nb r (regsRem tt rnd nb r) (Output.smallLoop tt rnd nb fuel r) := by
  induction fuel with
  | zero => intro r _ h; omega
  | succ fuel ih =>
    intro r hf _
    have hm : min r.len r.avail ≤ r.len := Nat.min_le_left _ _
    obtain ⟨wo, wc, wl, wa, -, -, ww⟩ := write_eq r (min r.len r.avail)
    rw [smallLoop_succ, regsRem_write tt rnd nb r _ hm]
    dsimp only
    set r1 := r.write (min r.len r.avail) with hr1
    have hp : (List.replicate (min r.len r.avail) r.ch).length ≤ r.avail := by
      rw [List.length_replicate]
      exact Nat.min_le_right _ _
    have hpl : r1.avail = r.avail - (List.replicate (min r.len r.avail) r.ch).length := by
      rw [List.length_replicate, wa]
    refine writes_prefix _ hp wo wc hpl ?_
    by_cases ha : r1.avail = 0
    · rw [ite_eq_left (by simp [ha])]
      exact writes_stop r1 ha
    rw [ite_eq_right (by simp [ha])]
    have hl : r1.len = 0 := by omega
    by_cases he : r1.walk.used = nb + 1
    · rw [ite_eq_left (by simp [he]), regsRem_of_eq tt rnd nb r1 hl he]
      exact writes_done r1 r1 rfl rfl rfl (regsRem_of_eq tt rnd nb r1 hl he)
    rw [ite_eq_right (by simp [he])]
    by_cases hg : r1.walk.used > nb + 1
    · rw [ite_eq_left hg]
      exact writes_corrupt _ _ _ (regsRem_of_lt tt rnd nb r1 hg)
    rw [ite_eq_right hg, regsRem_afterRun tt rnd nb r1 hl (by omega)]
    have hlt := (readRun_spec tt rnd nb r1.walk r1.k0).1
    have hw : r1.walk.used = r.walk.used := by rw [ww]
    exact ih (afterRun tt rnd nb r1) (by simp only [afterRun]; omega) (by omega)

/-! ### The fast loop -/

/-- `Writes` reads only the output, the CRC and the room of the registers it starts from. -/
theorem writes_congr {tt : Array UInt32} {rnd : Bool} {nb : Nat} {r r' : Output.Regs}
    {rest : List UInt8 × Bool} {res : Output.Regs × Bool} (hout : r'.out = r.out)
    (hcrc : r'.crc = r.crc) (hav : r'.avail = r.avail) (h : Writes tt rnd nb r' rest res) :
    Writes tt rnd nb r rest res := by
  simpa only [Writes, hout, hcrc, hav] using h

/-- At the end of the block, the byte read ahead does not matter. -/
theorem tail_congr {tt : Array UInt32} {rnd : Bool} {nb : Nat} {w : Walk} (k k' : UInt8)
    (h : w.used = nb + 1) : tail tt rnd nb w k = tail tt rnd nb w k' := by
  rw [tail_of_eq k h, tail_of_eq k' h]

/-- What is left to write from the registers `r` at the entry `e` of the fast loop: at
`oneLeft`, the last byte of the run is still to write, whatever `r.len`; at `newRun`, nothing of
the run is. -/
def remAt (tt : Array UInt32) (nb : Nat) : Output.Entry → Output.Regs → List UInt8 × Bool
  | .top, r => regsRem tt false nb r
  | .oneLeft, r => remFrom tt false nb 1 r.ch r.walk r.k0
  | .newRun, r => tail tt false nb r.walk r.k0

/-- How many entries of the fast loop at most come before the next step of the walk, plus one. -/
def cost : Output.Entry → Nat
  | .top => 3
  | .oneLeft => 2
  | .newRun => 1

/-- No entry of the fast loop costs more than three. -/
theorem cost_le (e : Output.Entry) : cost e ≤ 3 := by
  cases e <;> decide

/-- The fast loop reading a new run (`bzlib.c:640-660`) goes on with the run as `readRun` reads
it, at the entry that writes it. -/
theorem fastLoop_newRun (tt : Array UInt32) (nb fuel : Nat) (r : Output.Regs)
    (hu : r.walk.used ≤ nb) :
    ∃ e r', Output.fastLoop tt nb (fuel + 1) .newRun r = Output.fastLoop tt nb fuel e r' ∧
      r'.out = r.out ∧ r'.crc = r.crc ∧ r'.avail = r.avail ∧ r.walk.used < r'.walk.used ∧
      remAt tt nb e r' = tail tt false nb r.walk r.k0 := by
  simp only [Output.fastLoop]
  rw [ite_eq_right (by omega), ite_eq_right (by simp only [beq_iff_eq]; omega),
    tail_of_le _ hu]
  rcases hn1 : r.walk.next tt false with ⟨k1, w1⟩
  rcases hn2 : w1.next tt false with ⟨k2, w2⟩
  rcases hn3 : w2.next tt false with ⟨k3, w3⟩
  rcases hn4 : w3.next tt false with ⟨k4, w4⟩
  rcases hn5 : w4.next tt false with ⟨k5, w5⟩
  have hu1 : w1.used = r.walk.used + 1 := by rw [← Rle.Output.next_used tt false r.walk, hn1]
  have hu2 : w2.used = w1.used + 1 := by rw [← Rle.Output.next_used tt false w1, hn2]
  have hu3 : w3.used = w2.used + 1 := by rw [← Rle.Output.next_used tt false w2, hn3]
  have hu4 : w4.used = w3.used + 1 := by rw [← Rle.Output.next_used tt false w3, hn4]
  have hu5 : w5.used = w4.used + 1 := by rw [← Rle.Output.next_used tt false w4, hn5]
  simp only [readRun, hn1, hn2, hn3, hn4, hn5]
  split_ifs <;> refine ⟨_, _, rfl, rfl, rfl, rfl, by dsimp only; omega, ?_⟩ <;> try rfl
  -- the run of one byte that ends the block: the byte read after it is not looked at
  rename_i h
  dsimp only [remAt, remFrom]
  rw [tail_congr k1 r.k0 (beq_iff_eq.mp h)]

/-- The fast loop, given three entries per step of the walk left and enough for the entry it
starts at, writes what is left to write as far as the room goes. -/
theorem fastLoop_spec (tt : Array UInt32) (nb : Nat) (fuel : Nat) :
    ∀ (e : Output.Entry) (r : Output.Regs), 3 * (nb + 1 - r.walk.used) + cost e ≤ fuel →
      Writes tt false nb r (remAt tt nb e r) (Output.fastLoop tt nb fuel e r) := by
  induction fuel with
  | zero =>
    intro e r hf
    cases e <;> simp [cost] at hf
  | succ fuel ih =>
    intro e r hf
    cases e with
    | top =>
      simp only [Output.fastLoop]
      by_cases hl : r.len > 0
      · rw [ite_eq_left hl]
        have hm : min (r.len - 1) r.avail ≤ r.len := by omega
        obtain ⟨wo, wc, wl, wa, -, -, ww⟩ := write_eq r (min (r.len - 1) r.avail)
        dsimp only [remAt]
        rw [regsRem_write tt false nb r _ hm]
        set r1 := r.write (min (r.len - 1) r.avail) with hr1
        have hp : (List.replicate (min (r.len - 1) r.avail) r.ch).length ≤ r.avail := by
          rw [List.length_replicate]
          exact Nat.min_le_right _ _
        have hpl : r1.avail = r.avail - (List.replicate (min (r.len - 1) r.avail) r.ch).length := by
          rw [List.length_replicate, wa]
        refine writes_prefix _ hp wo wc hpl ?_
        by_cases ha : r1.avail = 0
        · rw [ite_eq_left (by simp [ha])]
          exact writes_stop r1 ha
        rw [ite_eq_right (by simp [ha])]
        have hl1 : r1.len = 1 := by omega
        have hw : r1.walk.used = r.walk.used := by rw [ww]
        have h := ih .oneLeft r1 (by simp only [cost] at hf ⊢; omega)
        simpa only [remAt, regsRem, hl1] using h
      · rw [ite_eq_right hl]
        have h := ih .newRun r (by simp only [cost] at hf ⊢; omega)
        simpa only [remAt, regsRem, remFrom, show r.len = 0 by omega, List.replicate_zero,
          List.nil_append] using h
    | oneLeft =>
      simp only [Output.fastLoop]
      by_cases ha : r.avail = 0
      · rw [ite_eq_left (by simp [ha])]
        exact writes_stop { r with len := 1 } ha
      rw [ite_eq_right (by simp [ha])]
      have he := Rle.Output.emit_eq r.out r.crc r.ch 1
      rw [he]
      refine writes_prefix [r.ch] (by simp only [List.length_singleton]; omega)
        (by simp) (by simp) (by simp) (ih .newRun _ ?_)
      simp only [cost] at hf ⊢
      omega
    | newRun =>
      by_cases hg : r.walk.used > nb + 1
      · simp only [Output.fastLoop]
        rw [ite_eq_left hg]
        exact writes_corrupt _ _ _ (by simp [remAt, tail_of_lt _ hg])
      by_cases he : r.walk.used = nb + 1
      · simp only [Output.fastLoop]
        rw [ite_eq_right hg, ite_eq_left (by simp [he])]
        have ht := tail_of_eq (tt := tt) (rnd := false) r.k0 he
        simp only [remAt, ht]
        exact writes_done _ _ rfl rfl rfl (by simp [regsRem, remFrom, ht])
      obtain ⟨e, r', hrun, hout, hcrc, hav, hlt, hrem⟩ :=
        fastLoop_newRun tt nb fuel r (by omega)
      rw [hrun]
      simp only [remAt]
      rw [← hrem]
      have := cost_le e
      exact writes_congr hout hcrc hav (ih e r' (by simp only [cost] at hf; omega))

/-! ### One call -/

/-- The registers one call of `Output.run` starts from, with `avail` bytes of room. -/
def regs0 (o : Output.State) (avail : Nat) : Output.Regs :=
  { len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
    avail, out := ByteArray.empty }

/-- The small loop of a call meets `Writes` for `rem`. -/
theorem small_writes (o : Output.State) (avail : Nat) (r : Output.Regs) (c : Bool)
    (heq : Output.smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o avail) = (r, c)) :
    Writes o.tt o.randomised o.nblock (regs0 o avail) (rem o) (r, c) :=
  heq ▸ smallLoop_spec o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o avail)
    (by simp only [regs0]; omega) (by omega)

/-- The fast loop of a call on a block that is not randomised meets `Writes` for `rem`. -/
theorem fast_writes (o : Output.State) (avail : Nat) (r : Output.Regs) (c : Bool)
    (hr : o.randomised = false)
    (heq : Output.fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o avail) = (r, c)) :
    Writes o.tt o.randomised o.nblock (regs0 o avail) (rem o) (r, c) := by
  have h := fastLoop_spec o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o avail)
    (by simp only [cost]; omega)
  rw [heq] at h
  rw [hr]
  simpa only [rem, remAt, regsRem, regs0, hr] using h

/-- A call whose loop meets `Writes` and reports no corruption meets `run_spec`. -/
theorem run_of_writes (o : Output.State) (avail : Nat) (r : Output.Regs) (c : Bool)
    (hw : Writes o.tt o.randomised o.nblock (regs0 o avail) (rem o) (r, c)) (hc : c = false) :
    r.out.toList = (rem o).1.take avail ∧
    rem (o.save r) = ((rem o).1.drop avail, (rem o).2) ∧
    (o.save r).crc = ((rem o).1.take avail).foldl Crc.updateByte o.crc ∧
    r.avail = avail - min avail (rem o).1.length ∧
    (o.save r).tt = o.tt ∧ (o.save r).randomised = o.randomised ∧
    (o.save r).nblock = o.nblock ∧ (o.save r).storedCrc = o.storedCrc := by
  obtain ⟨g1, g2, g3, g4⟩ := hw.2 hc
  refine ⟨?_, g2, g3, g4, rfl, rfl, rfl, rfl⟩
  rw [Rle.Split.toList_eq, g1]
  rfl

/-- One call of the output loop, small or fast, that does not report the block corrupt, writes
the first `avail` bytes of `rem o` and leaves a state whose `rem` is the rest. -/
theorem run_spec (small : Bool) (o : Output.State) (avail : Nat)
    (h : (Output.run small o avail).corrupt = false) :
    (Output.run small o avail).bytes.toList = (rem o).1.take avail ∧
    rem (Output.run small o avail).state = ((rem o).1.drop avail, (rem o).2) ∧
    (Output.run small o avail).state.crc =
      ((rem o).1.take avail).foldl Crc.updateByte o.crc ∧
    (Output.run small o avail).avail = avail - min avail (rem o).1.length ∧
    (Output.run small o avail).state.tt = o.tt ∧
    (Output.run small o avail).state.randomised = o.randomised ∧
    (Output.run small o avail).state.nblock = o.nblock ∧
    (Output.run small o avail).state.storedCrc = o.storedCrc := by
  have hr0 :
      ({ len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
         avail, out := ByteArray.empty } : Output.Regs) = regs0 o avail := rfl
  simp only [Output.run, hr0] at h ⊢
  by_cases hs : (small || o.randomised) = true
  · rcases heq : Output.smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o avail) with
      ⟨r, c⟩
    simp only [hs, heq, ↓reduceIte] at h ⊢
    exact run_of_writes o avail r c (small_writes o avail r c heq) h
  · rcases heq : Output.fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o avail) with
      ⟨r, c⟩
    cases c
    · simp only [hs, heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact run_of_writes o avail r false
        (fast_writes o avail r false (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hs)).2 heq) rfl
    · simp [hs, heq] at h

/-- A block whose walk does not end in a cut-off run is never reported corrupt, whatever the mode
and the room of the call. -/
theorem corrupt_false_of_flag (small : Bool) (o : Output.State) (avail : Nat)
    (h : (rem o).2 = false) : (Output.run small o avail).corrupt = false := by
  have hr0 :
      ({ len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
         avail, out := ByteArray.empty } : Output.Regs) = regs0 o avail := rfl
  simp only [Output.run, hr0]
  by_cases hs : (small || o.randomised) = true
  · rcases heq : Output.smallLoop o.tt o.randomised o.nblock (o.nblock + 4) (regs0 o avail) with
      ⟨r, c⟩
    simp only [hs, ↓reduceIte]
    cases c
    · rfl
    · have := (small_writes o avail r true heq).1 rfl
      simp [h] at this
  · rcases heq : Output.fastLoop o.tt o.nblock (3 * o.nblock + 12) .top (regs0 o avail) with
      ⟨r, c⟩
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases c
    · rfl
    · have := (fast_writes o avail r true (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hs)).2 heq).1 rfl
      simp [h] at this

/-- A block is written out (`Output.State.finished`, what `BZ2_bzDecompress` tests before the
block CRC) exactly when nothing is left to write and the walk does not end cut off. -/
theorem finished_iff (o : Output.State) : o.finished = true ↔ rem o = ([], false) := by
  simp only [Output.State.finished, Bool.and_eq_true, beq_iff_eq, rem, remFrom, Prod.mk.injEq,
    List.append_eq_nil_iff, List.replicate_eq_nil_iff]
  rcases Nat.lt_trichotomy o.walk.used (o.nblock + 1) with hlt | heq | hgt
  · have := (readRun_spec o.tt o.randomised o.nblock o.walk o.k0).2
    rw [tail_of_le _ (by omega)]
    simp only [List.append_eq_nil_iff, List.replicate_eq_nil_iff]
    omega
  · simp [tail_of_eq _ heq, heq]
  · simp only [tail_of_lt _ hgt]
    simp only [and_false, Bool.true_eq_false, iff_false, not_and]
    omega

/-! ### `Block.unRLE` -/

/-- One pass of `unRLE` (`bzlib.c:557-586`) writes the run `readRun` reads and goes on from the
walk after it, with a byte read ahead that the rest of the block does not tell apart. -/
theorem unRLE_pass (tt : Array UInt32) (rnd : Bool) (nb fuel : Nat) (w : Walk) (k0 : UInt8)
    (out : ByteArray) (crc : UInt32) (hu : w.used ≤ nb) :
    ∃ k', unRLE tt rnd nb w k0 out crc (fuel + 1) =
        unRLE tt rnd nb (readRun tt rnd nb w k0).2.2 k'
          (emit out crc k0 (readRun tt rnd nb w k0).1).1
          (emit out crc k0 (readRun tt rnd nb w k0).1).2 fuel ∧
      tail tt rnd nb (readRun tt rnd nb w k0).2.2 k' =
        tail tt rnd nb (readRun tt rnd nb w k0).2.2 (readRun tt rnd nb w k0).2.1 := by
  rw [unRLE, ite_eq_right (by simp only [beq_iff_eq]; omega), ite_eq_right (by omega)]
  rcases hn1 : w.next tt rnd with ⟨k1, w1⟩
  rcases hn2 : w1.next tt rnd with ⟨k2, w2⟩
  rcases hn3 : w2.next tt rnd with ⟨k3, w3⟩
  rcases hn4 : w3.next tt rnd with ⟨k4, w4⟩
  rcases hn5 : w4.next tt rnd with ⟨k5, w5⟩
  simp only [readRun, hn1, hn2, hn3, hn4, hn5]
  by_cases a1 : w1.used = nb + 1
  · simp only [a1, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact ⟨k1, rfl, tail_congr _ _ a1⟩
  simp only [beq_eq_false_iff_ne.mpr a1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases b1 : k1 = k0
  swap
  · simp only [bne_iff_ne.mpr b1, ↓reduceIte]
    exact ⟨k1, rfl, rfl⟩
  simp only [b1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases a2 : w2.used = nb + 1
  · simp only [a2, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact ⟨k2, rfl, tail_congr _ _ a2⟩
  simp only [beq_eq_false_iff_ne.mpr a2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases b2 : k2 = k0
  swap
  · simp only [bne_iff_ne.mpr b2, ↓reduceIte]
    exact ⟨k2, rfl, rfl⟩
  simp only [b2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases a3 : w3.used = nb + 1
  · simp only [a3, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact ⟨k3, rfl, tail_congr _ _ a3⟩
  simp only [beq_eq_false_iff_ne.mpr a3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases b3 : k3 = k0
  swap
  · simp only [bne_iff_ne.mpr b3, ↓reduceIte]
    exact ⟨k3, rfl, rfl⟩
  simp only [b3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

/-- `unRLE`, given one pass per step of the walk left and one more, writes what the walk still
gives, when it does not end in a cut-off run. -/
theorem unRLE_spec (tt : Array UInt32) (rnd : Bool) (nb : Nat) (fuel : Nat) :
    ∀ (w : Walk) (k0 : UInt8) (out : ByteArray) (crc : UInt32),
      nb + 2 ≤ fuel + w.used → 0 < fuel → (tail tt rnd nb w k0).2 = false →
      unRLE tt rnd nb w k0 out crc fuel =
        .ok (⟨out.data ++ (tail tt rnd nb w k0).1.toArray⟩,
          (tail tt rnd nb w k0).1.foldl Crc.updateByte crc) := by
  induction fuel with
  | zero => intro w k0 out crc _ h; omega
  | succ fuel ih =>
    intro w k0 out crc hf _ hflag
    rcases Nat.lt_trichotomy w.used (nb + 1) with hlt | heq | hgt
    · obtain ⟨k', hrun, ht⟩ := unRLE_pass tt rnd nb fuel w k0 out crc (by omega)
      have hlt' := (readRun_spec tt rnd nb w k0).1
      rw [tail_of_le _ (by omega)] at hflag ⊢
      rw [← ht] at hflag ⊢
      rw [hrun, ih _ _ _ _ (by omega) (by omega) hflag, Rle.Output.emit_eq]
      simp only [List.foldl_append, Array.append_assoc, List.append_toArray]
    · rw [unRLE, ite_eq_left (by simp [heq]), tail_of_eq _ heq]
      simp
    · rw [tail_of_lt _ hgt] at hflag
      simp at hflag

/-! ### The statements -/

/-- The output state `Parser.finishBlock` hands over (`decompress.c:524-584`): the links in `tt`,
the walk after its first step with the byte `k0` read, nothing pending, the CRC state fresh. -/
def start (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8)
    (storedCrc : UInt32) : Output.State :=
  { tt := tt, randomised := rnd, nblock := nb, walk := w, k0 := k0, stateOutLen := 0,
    stateOutCh := 0, crc := Crc.init, storedCrc := storedCrc }

/-- From the state `Parser.finishBlock` makes (`decompress.c:524-584`), whose walk has taken its
first step, when the whole block can be written (`rem` ends no cut-off run), `Block.unRLE` on the
same walk gives the same bytes and the CRC state of folding them in. -/
theorem unRLE_of_rem_of_one_le (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk)
    (k0 : UInt8) (storedCrc : UInt32) (bytes : List UInt8) (hw : 1 ≤ w.used)
    (h : rem (start tt rnd nb w k0 storedCrc) = (bytes, false)) :
    ∃ out : ByteArray, out.toList = bytes ∧
      unRLE tt rnd nb w k0 (ByteArray.emptyWithCapacity nb) Crc.init (nb + 1) =
        .ok (out, bytes.foldl Crc.updateByte Crc.init) := by
  simp only [rem, start, remFrom, List.replicate_zero, List.nil_append, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [unRLE_spec tt rnd nb (nb + 1) w k0 _ _ (by omega) (by omega) h2, h1]
  refine ⟨_, ?_, rfl⟩
  have hempty : (ByteArray.emptyWithCapacity nb).data = #[] := rfl
  rw [Rle.Split.toList_eq, hempty, Array.empty_append, List.toList_toArray]

/-- `unRLE_of_rem` as stated does not hold: a walk that has not taken its first step
(`w.used = 0`) needs `nb + 2` passes of `unRLE` when its runs are all single bytes. Here a block
of no byte, whose walk then reads one byte past its end: `rem` is that byte, and `unRLE` with one
pass of fuel runs out. -/
theorem not_unRLE_of_rem :
    ¬ ∀ (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8)
      (storedCrc : UInt32) (bytes : List UInt8),
      rem (start tt rnd nb w k0 storedCrc) = (bytes, false) →
      ∃ out : ByteArray, out.toList = bytes ∧
        unRLE tt rnd nb w k0 (ByteArray.emptyWithCapacity nb) Crc.init (nb + 1) =
          .ok (out, bytes.foldl Crc.updateByte Crc.init) := by
  intro hall
  have hrem : rem (start #[] false 0 ⟨0, 0, Rand.init⟩ 0 0) = ([0], false) := by
    simp only [rem, start, remFrom, List.replicate_zero, List.nil_append]
    rw [tail_of_le _ (by decide)]
    simp [readRun, Walk.next, tail_of_eq]
  obtain ⟨out, -, hout⟩ := hall _ _ _ _ _ _ _ hrem
  simp [unRLE, Walk.next] at hout

/-- From the state `Parser.finishBlock` makes (`decompress.c:524-584`), when the whole block can
be written (`rem` ends no cut-off run), `Block.unRLE` on the same walk gives the same bytes and
the CRC state of folding them in. FALSE as stated (`not_unRLE_of_rem`, a walk with `w.used = 0`);
`unRLE_of_rem_of_one_le` is the statement with `1 ≤ w.used`. -/
theorem unRLE_of_rem (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8)
    (storedCrc : UInt32) (bytes : List UInt8)
    (h : rem (start tt rnd nb w k0 storedCrc) = (bytes, false)) :
    ∃ out : ByteArray, out.toList = bytes ∧
      unRLE tt rnd nb w k0 (ByteArray.emptyWithCapacity nb) Crc.init (nb + 1) =
        .ok (out, bytes.foldl Crc.updateByte Crc.init) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Output

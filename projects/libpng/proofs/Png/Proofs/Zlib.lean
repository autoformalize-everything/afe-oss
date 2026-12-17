import Png.Spec.Zlib
import Png.Decoder.Zlib
import Png.Oracle.Zlib
import Png.Proofs.Zlib.Adler
import Png.Proofs.Zlib.Fields

/-!
# Proofs: the decoder's zlib module is the spec's

The image data of a PNG is one zlib datastream (`png-3.md §10.1`), cut into IDAT chunks at arbitrary
places (`png-3.md §10.2`). The concatenation of the chunks' data fields, the payloads, carries that
datastream and may hold more: unused bytes at the end of the final IDAT chunk, which a decoder
should ignore (`png-3.md §11.2.3`). So the payloads are not always the datastream alone, and
`decompress`, on both sides, accepts those bytes when they all lie in the last payload.
`Png.Spec.Zlib` says what a decoder must make of the payloads, and `Png.Decoder.Zlib` restates those
definitions the way an executable wants them: machine words in place of lists of bytes, arrays as
accumulators, loops that carry the length of their input. This module proves that, for every
argument, the two compute the same:

* `decoder_adler32_eq_spec`: the check value that ends the datastream (`Zlib/Adler.lean`);
* `decoder_stored_eq_spec`: the two stored-blocks references give the same results on every
  sequence of calls on a new stream;
* `decoder_decompress_eq_spec`: `decompress`, for every `Quirks`, inflate, list of row sizes, room
  after the image and list of IDAT payloads.

DEFLATE itself is outside the formalization (`docs/PLAN.md`, section 4): both sides are
parameterised by an abstract `Inflate`, and the last theorem holds for all of them at once. The
oracle's side of the same calls, `Png.Oracle.Zlib.Impl` (with `ByteArray`s, zlib's return codes and
a `reset`), is imported because the proofs layer imports all three layers, and nothing below is
stated about it: the theorems relate the decoder to the spec.

This module follows no C source of its own. The C code behind `readImage` on both sides is libpng's
progressive reader, entered through `png_process_data` (`pngpread.c:49-62`) with the whole
datastream in one call (`docs/PLAN.md`, section 3), in the default `pnglibconf.h` configuration:
the reader is compiled only when `PNG_PROGRESSIVE_READ_SUPPORTED` is defined (`pngpread.c:15`), and
the prebuilt `pnglibconf.h` defines it. That is libpng's `scripts/pnglibconf.h.prebuilt`, which
`png.h` says can be copied to `pnglibconf.h` when that is missing (`png.h:325-328`). The reader's
part for the IDAT data is `png_process_IDAT_data` (`pngpread.c:496-606`), which `Png.Spec.Zlib`
cites. The sequential reader (`png_read_info`, `png_read_row`) and the simplified API
(`png_image_finish_read`) are not modelled (`docs/PLAN.md`, section 5). That qualifies the C
reference only: what is proved here is that the decoder's definitions are the spec's, for every
`Quirks` and every `Inflate`, and nothing about libpng.

## `toSpec`

The decoder cannot import `Png.Spec.Zlib` (only `Png.Spec.Quirks`), so it has its own `Status`,
`Inflated`, `Inflate` and `After`, under the spec's names and with the spec's constructors and
fields. `toSpec i` is the spec's `Inflate` that the decoder's `i` is: the same states, the same new
state and the same calls, with the status of each result renamed (`statusToSpec`,
`inflatedToSpec`); `afterToSpec` renames what `readImage` met after the last row. `toSpec` is
reducible, so that `(toSpec i).State` is `i.State`: a state of the decoder's inflate is one of the
spec's, which is what lets the two stored-blocks references be compared state by state.

## The stored-blocks references (`Stored`)

Both read a byte at a time but keep different states. The decoder's holds the field being read as
a `UInt32` with a count of its bytes, and the running Adler-32 as the two sums `a` and `b`; the
spec's holds the bytes read as a list, and the packed Adler-32. `Stored.Related d s` says that
the two are the same state of the stream: the same mode (the decoder's `lens` is the spec's
`stored`), `last` and `length` (which is 0 outside `copy` mode: `Related.idle`), the count the
length of the held bytes and the word their big-endian number, the spec's check value the two sums
packed, and the sums below 65521. The held bytes are fewer than the field needs, or none, so a word
never overflows (`Related.pending`).

`Stored.go_related` shows, by induction on the input, that `go` from related states gives the same
result and related states at the end, for every room, count of used bytes and output so far (the
decoder's output in order, the spec's newest first). A byte is taken by cases on the mode: `done`
and `bad` end the call, `copy` writes it when there is room (`Stored.related_copy`), and in the five
modes that read a field it joins the field (`Stored.related_field`), which it completes in the way
of that mode (`Stored.related_head`, `Stored.related_dictid`, `Stored.related_type`,
`Stored.related_lens`, `Stored.related_check`) with the lemmas of `Zlib/Fields.lean` (the header
checks, `BFINAL` and `BTYPE`, `LEN` and `NLEN`, and the number that the bytes of a field make).
`decoder_stored_eq_spec` follows by induction on the calls (`Stored.feedFrom_related`) from the new
streams being related.
The edge cases are the ones of the stored reference: a call that stops inside a field has consumed
its bytes, a stored byte is only copied when there is room, a block of length 0 is over as soon as
its `NLEN` is read, the stream stays `done` or `bad` once it is, and a compressed block is `bad`.

## `readImage` and `decompress` (`Read`)

The decoder's `readLoop` and the spec's `readFrom` are the same loop over the payloads and the rows
that remain, with these differences, each of which the proof settles:

* the decoder carries the length of the current input (`len`) where the spec takes `input.length`:
  `Read.readLoop_eq` assumes `len = input.length`, which holds at the start (the empty input), at
  each next payload (`p.length`) and after each call (`len - used` is the length of the rest,
  `used` being cut to the length);
* the decoder cuts a call's `used` and `out` itself (`min r.1.used len`, `take room`), where the
  spec's `Inflate.call` does (`Read.call_toSpec`);
* the output so far is an `Array` on the decoder's side and a list on the spec's, `(acc ++ out)`
  and `acc.toList ++ out` (`Array.toList_appendList`);
* that a call failed is a `Bool` (`failed`) on one side and a `Prop` (`Inflated.failed`) on the
  other (`Read.failed_iff`), and that no rows are left is `rows.isEmpty` on one and `rows = []` on
  the other;
* `After` and `Status` are renamed (`Read.afterToSpec_ofEnd`, `Read.status_eq_iff`).

Neither loop runs on fuel: each is a well-founded recursion on a measure of the same shape (the
payloads that remain, the length of the current one, what remains to write of the rows), the
decoder's with its carried `len` where the spec has `input.length`. So no lemma about fuel or
termination is needed: the proof is by the decoder's own induction principle
(`Decoder.Zlib.readLoop.induct`), with the spec's equation lemmas, in eleven cases for the ways the
loop can go: the payload is used up (the last one, with rows left or none, or another follows); a
call failed (with no rows left, or some); no rows are left and the call wrote something, or ended
the stream, or neither (and the loop goes on); rows are left and the call ended the stream (with
the last row written, or not), or did not (and the loop goes on).

`decoder_decompress_eq_spec` follows: both start with `run` on the concatenated payloads with room
for one byte more than the rows (the same on both sides, `toSpec` only renaming the status) and,
failing that test, go by what `readImage` met (`readImage_eq`) and by the three quirks that accept
what comes after the image.

Nothing is assumed of the arguments: the abstract inflate is any one, the rows and the payloads
are any lists (empty ones, and rows of size 0, included), and the quirks are any.
-/

namespace Png.Proofs.Zlib

open Png

/-- The spec's name for a decoder's `Status`. -/
def statusToSpec : Decoder.Zlib.Status → Spec.Zlib.Status
  | .streamEnd => .streamEnd
  | .needMore => .needMore
  | .dataError => .dataError

/-- The spec's name for a decoder's `Inflated`. -/
def inflatedToSpec (r : Decoder.Zlib.Inflated) : Spec.Zlib.Inflated :=
  { out := r.out, used := r.used, status := statusToSpec r.status }

/-- The spec's `Inflate` that a decoder's is. -/
@[reducible] def toSpec (i : Decoder.Zlib.Inflate) : Spec.Zlib.Inflate where
  State := i.State
  init := i.init
  step := fun s input room =>
    let r := i.step s input room
    (inflatedToSpec r.1, r.2)

namespace Stored

open Png.Decoder.Zlib.Stored (Mode State)

/-- The spec's name for a decoder's `Stored.Mode`: `lens` is the spec's `stored`. -/
def modeToSpec : Decoder.Zlib.Stored.Mode → Spec.Zlib.Stored.Mode
  | .head => .head
  | .dictid => .dictid
  | .type => .type
  | .lens => .stored
  | .copy => .copy
  | .check => .check
  | .done => .done
  | .bad => .bad

/-- The decoder's state `d` and the spec's state `s` are the same state of the stored-blocks
reference. -/
structure Related (d : Decoder.Zlib.Stored.State) (s : Spec.Zlib.Stored.State) : Prop where
  mode : modeToSpec d.mode = s.mode
  last : d.last = s.last
  length : d.length = s.length
  idle : d.mode ≠ .copy → d.length = 0
  a_lt : d.a.toNat < 65521
  b_lt : d.b.toNat < 65521
  check : s.check = (d.b <<< 16) ||| d.a
  count : d.count = s.hold.length
  hold : d.hold.toNat = Spec.Zlib.Stored.be s.hold
  pending : s.hold.length < d.mode.need ∨ s.hold = []

/-- A new stream of the decoder's reference is the same state as a new stream of the spec's. -/
theorem related_init : Related Decoder.Zlib.Stored.init Spec.Zlib.Stored.init where
  mode := rfl
  last := rfl
  length := rfl
  idle := fun _ => rfl
  a_lt := by decide
  b_lt := by decide
  check := by decide
  count := rfl
  hold := rfl
  pending := Or.inr rfl

/-- A field has just been completed: the mode, `last` and `length` change, and nothing is held. -/
theorem related_reset {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) {m : Mode} {sm : Spec.Zlib.Stored.Mode} (hm : modeToSpec m = sm)
    {ld ls : Bool} (hl : ld = ls) {nd ns : Nat} (hn : nd = ns) (hidle : m ≠ .copy → nd = 0) :
    Related { d with mode := m, last := ld, hold := 0, count := 0, length := nd }
      { s with mode := sm, last := ls, hold := [], length := ns } where
  mode := hm
  last := hl
  length := hn
  idle := hidle
  a_lt := h.a_lt
  b_lt := h.b_lt
  check := h.check
  count := rfl
  hold := rfl
  pending := Or.inr rfl


/-- A sum reduced modulo 65521 is below 65521. -/
theorem toNat_mod_lt (a : UInt32) : (a % 65521).toNat < 65521 := by
  rw [UInt32.toNat_mod]
  have h : (65521 : UInt32).toNat = 65521 := by decide
  rw [h]
  exact Nat.mod_lt _ (by omega)

/-- The spec's reference in `copy` mode takes a stored byte: it counts it down, adds it to the
check value, and writes it. -/
theorem take_copy {s : Spec.Zlib.Stored.State} (hm : s.mode = .copy) (x : UInt8) :
    s.take x = ({ s with length := s.length - 1, check := Spec.Zlib.adlerStep s.check x }.settle,
      some x) := by
  simp [Spec.Zlib.Stored.State.take, hm]

/-- A stored byte is copied: both sides count it down and add it to the checksum. -/
theorem related_copy {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (hm : d.mode = .copy) (x : UInt8) :
    Related
      (let a := (d.a + x.toUInt32) % 65521
       let b := (d.b + a) % 65521
       if d.length ≤ 1 then { d with mode := d.afterBlock, length := 0, a, b }
       else { d with length := d.length - 1, a, b })
      (s.take x).1 := by
  have hsm : s.mode = .copy := by rw [← h.mode, hm]; rfl
  have hs : s.hold = [] := by
    have := h.pending
    rw [hm] at this
    simpa [Decoder.Zlib.Stored.Mode.need] using this
  have hc : d.count = 0 := by rw [h.count, hs]; rfl
  have hh : d.hold.toNat = 0 := by rw [h.hold, hs]; rfl
  have hA := Adler.adlerStep_pack d.a d.b x (by have := h.a_lt; omega) (by have := h.b_lt; omega)
  rw [take_copy hsm]
  simp only [Spec.Zlib.Stored.State.settle]
  by_cases hl : d.length ≤ 1
  · have hl' : s.length - 1 = 0 := by have := h.length; omega
    simp only [hl, hl', ite_true, hsm, true_and]
    refine ⟨?_, h.last, rfl, fun _ => rfl, toNat_mod_lt _, toNat_mod_lt _, ?_, ?_, ?_, Or.inr rfl⟩
    · simp only [Decoder.Zlib.Stored.State.afterBlock, h.last]
      split <;> rfl
    · rw [h.check]
      exact hA
    · rw [hc]
      rfl
    · rw [hh]
      rfl
  · have hl' : ¬ s.length - 1 = 0 := by have := h.length; omega
    simp only [hl, hl', ite_false, hsm, and_false, ite_false]
    refine ⟨by rw [hm]; rfl, h.last, by rw [h.length], fun hne => absurd hm hne,
      toNat_mod_lt _, toNat_mod_lt _, ?_, h.count, h.hold, h.pending⟩
    rw [h.check]
    exact hA


/-- While the byte to come is at most the fourth of its field (`d.count + 1 ≤ 4`), the bytes held,
as the decoder holds them in a word, are below `2 ^ 24`: shifting a byte in loses nothing. -/
theorem hold_lt {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (hc : d.count + 1 ≤ 4) : d.hold.toNat < 2 ^ 24 := by
  have hb := Fields.be_lt s.hold
  have hl : s.hold.length ≤ 3 := by rw [← h.count]; omega
  rw [h.hold]
  have : 256 ^ s.hold.length ≤ 256 ^ 3 := Nat.pow_le_pow_right (by omega) hl
  have h24 : (2 : Nat) ^ 24 = 256 ^ 3 := by decide
  omega

/-- A byte of a field that is not yet complete is held. -/
theorem related_partial {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hlt : d.count + 1 < d.mode.need) :
    Related { d with hold := (d.hold <<< 8) ||| x.toUInt32, count := d.count + 1 }
      { s with hold := s.hold ++ [x] } := by
  have hl : (s.hold ++ [x]).length = d.count + 1 := by rw [h.count]; simp
  have hne : d.mode.need ≤ 4 := by cases d.mode <;> simp [Decoder.Zlib.Stored.Mode.need]
  refine ⟨h.mode, h.last, h.length, h.idle, h.a_lt, h.b_lt, h.check, hl.symm, ?_, Or.inl ?_⟩
  · simp only
    rw [Fields.toNat_push _ _ (hold_lt h (by omega)), h.hold, Fields.be_append_single]
  · simp only
    omega


/-- The spec's reference holds a byte of a field that is not yet complete. -/
theorem take_partial {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hlt : d.count + 1 < d.mode.need) :
    s.take x = ({ s with hold := s.hold ++ [x] }, none) := by
  have hl : (s.hold ++ [x]).length = d.count + 1 := by rw [h.count]; simp
  have hm := h.mode
  cases hdm : d.mode <;> rw [hdm] at hm hlt <;>
    simp only [Decoder.Zlib.Stored.Mode.need, modeToSpec] at hm hlt <;>
    simp only [Spec.Zlib.Stored.State.take, ← hm, Spec.Zlib.Stored.State.push]
  · split
    · rename_i heq
      have := congrArg List.length heq
      simp only [List.length_cons, List.length_nil] at this
      omega
    · rfl
  · have hne : ¬ s.hold.length = 3 := by simp at hl; omega
    simp [hne]
  · omega
  · split
    · rename_i heq
      have := congrArg List.length heq
      simp only [List.length_cons, List.length_nil] at this
      omega
    · rfl
  · omega
  · have hne : ¬ s.hold.length = 3 := by simp at hl; omega
    simp [hne]
  · omega
  · omega


/-- The second byte of the header completes the field: both references test it and go on, or
fail, alike, and write nothing. -/
theorem related_head {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hdm : d.mode = .head) (hc : d.count + 1 = 2) :
    Related (d.field ((d.hold <<< 8) ||| x.toUInt32)) (s.take x).1 ∧ (s.take x).2 = none := by
  have hsm : s.mode = .head := by rw [← h.mode, hdm]; rfl
  have hl : s.hold.length = 1 := by rw [← h.count]; omega
  obtain ⟨c, hcs⟩ := List.length_eq_one_iff.mp hl
  have hv : ((d.hold <<< 8) ||| x.toUInt32).toNat = c.toNat * 256 + x.toNat := by
    rw [Fields.toNat_push _ _ (hold_lt h (by omega)), h.hold, hcs]
    simp [Spec.Zlib.Stored.be]
  have hidle : ∀ m : Mode, m ≠ .copy → d.length = 0 := fun _ _ => h.idle (by rw [hdm]; simp)
  simp only [Spec.Zlib.Stored.State.take, hsm, Spec.Zlib.Stored.State.push, hcs,
    Decoder.Zlib.Stored.State.field, hdm, List.singleton_append]
  by_cases hok : Spec.Zlib.Stored.headerOk c x
  · have hok' := (Fields.head_ok _ c x hv).mpr hok
    by_cases hd : x.toNat / 32 % 2 = 1
    · have hd' : ¬ ((((d.hold <<< 8) ||| x.toUInt32) &&& 32 == 0) = true) :=
        fun hh => (Fields.head_dict _ c x hv).mp hh hd
      simp only [hok', hok, hd, hd', ite_true, and_true]
      exact related_reset h rfl h.last h.length (hidle _)
    · have hd' := (Fields.head_dict _ c x hv).mpr hd
      simp only [hok', hok, hd, hd', ite_true, ite_false, and_true]
      exact related_reset h rfl h.last h.length (hidle _)
  · have hok' : ¬ ((((d.hold <<< 8) ||| x.toUInt32) >>> 8 &&& 15 == 8 &&
        decide (((d.hold <<< 8) ||| x.toUInt32) >>> 8 >>> 4 ≤ 7) &&
        ((d.hold <<< 8) ||| x.toUInt32) % 31 == 0) = true) :=
      fun hh => hok ((Fields.head_ok _ c x hv).mp hh)
    simp only [hok', hok, ite_false, and_true]
    exact related_reset h rfl h.last h.length (hidle _)


/-- The fourth byte of a dictionary identifier completes the field: both references fail, and
write nothing. -/
theorem related_dictid {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hdm : d.mode = .dictid) (hc : d.count + 1 = 4) :
    Related (d.field ((d.hold <<< 8) ||| x.toUInt32)) (s.take x).1 ∧ (s.take x).2 = none := by
  have hsm : s.mode = .dictid := by rw [← h.mode, hdm]; rfl
  have hl : (s.hold ++ [x]).length = 4 := by have := h.count; simp; omega
  have hidle : ∀ m : Mode, m ≠ .copy → d.length = 0 := fun _ _ => h.idle (by rw [hdm]; simp)
  simp only [Spec.Zlib.Stored.State.take, hsm, Spec.Zlib.Stored.State.push, hl,
    Decoder.Zlib.Stored.State.field, hdm, ite_true, and_true]
  exact related_reset h rfl h.last h.length (hidle _)

/-- A block header byte completes the field: both references take its `BFINAL` and `BTYPE`
alike, and write nothing. -/
theorem related_type {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hdm : d.mode = .type) (hc : d.count + 1 = 1) :
    Related (d.field ((d.hold <<< 8) ||| x.toUInt32)) (s.take x).1 ∧ (s.take x).2 = none := by
  have hsm : s.mode = .type := by rw [← h.mode, hdm]; rfl
  have hs : s.hold = [] := by
    have : s.hold.length = 0 := by rw [← h.count]; omega
    exact List.length_eq_zero_iff.mp this
  have hv : ((d.hold <<< 8) ||| x.toUInt32).toNat = x.toNat := by
    rw [Fields.toNat_push _ _ (hold_lt h (by omega)), h.hold, hs]
    simp [Spec.Zlib.Stored.be]
  have hidle : ∀ m : Mode, m ≠ .copy → d.length = 0 := fun _ _ => h.idle (by rw [hdm]; simp)
  have hlast := Fields.type_last _ x hv
  simp only [Spec.Zlib.Stored.State.take, hsm, Decoder.Zlib.Stored.State.field, hdm, hlast]
  by_cases hk : x.toNat / 2 % 4 = 0
  · have hk' := (Fields.type_kind _ x hv).mpr hk
    simp only [hk, hk', ite_true, and_true]
    exact related_reset h rfl rfl h.length (hidle _)
  · have hk' : ¬ ((((d.hold <<< 8) ||| x.toUInt32) >>> 1) &&& 3 == 0) = true :=
      fun hh => hk ((Fields.type_kind _ x hv).mp hh)
    simp only [hk, hk', ite_false, and_true]
    exact related_reset h rfl rfl h.length (hidle _)

/-- The fourth byte of the check value completes the field: both references compare it with the
checksum alike, and write nothing. -/
theorem related_check {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hdm : d.mode = .check) (hc : d.count + 1 = 4) :
    Related (d.field ((d.hold <<< 8) ||| x.toUInt32)) (s.take x).1 ∧ (s.take x).2 = none := by
  have hsm : s.mode = .check := by rw [← h.mode, hdm]; rfl
  have hl : (s.hold ++ [x]).length = 4 := by have := h.count; simp; omega
  have hv : ((d.hold <<< 8) ||| x.toUInt32).toNat = Spec.Zlib.Stored.be (s.hold ++ [x]) := by
    rw [Fields.toNat_push _ _ (hold_lt h (by omega)), h.hold, Fields.be_append_single]
  have hidle : ∀ m : Mode, m ≠ .copy → d.length = 0 := fun _ _ => h.idle (by rw [hdm]; simp)
  have hiff : (((d.hold <<< 8) ||| x.toUInt32) == (d.b <<< 16) ||| d.a) = true ↔
      Spec.Zlib.Stored.be (s.hold ++ [x]) = s.check.toNat := by
    simp only [beq_iff_eq]
    rw [← UInt32.toNat_inj, hv, h.check]
  simp only [Spec.Zlib.Stored.State.take, hsm, Spec.Zlib.Stored.State.push, hl,
    Decoder.Zlib.Stored.State.field, hdm, ite_true]
  by_cases hk : Spec.Zlib.Stored.be (s.hold ++ [x]) = s.check.toNat
  · have hk' := hiff.mpr hk
    simp only [hk, hk', ite_true, and_true]
    exact related_reset h rfl h.last h.length (hidle _)
  · have hk' : ¬ ((((d.hold <<< 8) ||| x.toUInt32) == (d.b <<< 16) ||| d.a) = true) :=
      fun hh => hk (hiff.mp hh)
    simp only [hk, hk', ite_false, and_true]
    exact related_reset h rfl h.last h.length (hidle _)


/-- A list of length 3 is three elements. -/
theorem length_eq_three {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, rfl⟩

/-- The fourth byte of `LEN` and `NLEN` completes the field: both references read the lengths
and check them alike, and write nothing. -/
theorem related_lens {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hdm : d.mode = .lens) (hc : d.count + 1 = 4) :
    Related (d.field ((d.hold <<< 8) ||| x.toUInt32)) (s.take x).1 ∧ (s.take x).2 = none := by
  have hsm : s.mode = .stored := by rw [← h.mode, hdm]; rfl
  have hl : s.hold.length = 3 := by rw [← h.count]; omega
  obtain ⟨l0, l1, n0, hcs⟩ := length_eq_three hl
  have hv : ((d.hold <<< 8) ||| x.toUInt32).toNat =
      ((l0.toNat * 256 + l1.toNat) * 256 + n0.toNat) * 256 + x.toNat := by
    rw [Fields.toNat_push _ _ (hold_lt h (by omega)), h.hold, hcs]
    simp [Spec.Zlib.Stored.be]
  have hidle : d.length = 0 := h.idle (by rw [hdm]; simp)
  have hlen := Fields.lens_len _ l0 l1 n0 x hv
  have hnlen := Fields.lens_nlen _ l0 l1 n0 x hv
  simp only [Spec.Zlib.Stored.State.take, hsm, Spec.Zlib.Stored.State.push, hcs,
    Decoder.Zlib.Stored.State.field, hdm, List.cons_append, List.nil_append]
  generalize (d.hold <<< 8 ||| x.toUInt32) = v at hv hlen hnlen ⊢
  have hb1 := l1.toNat_lt
  have hb2 := x.toNat_lt
  have hb3 := n0.toNat_lt
  have hb0 := l0.toNat_lt
  have hxor := Fields.lens_ok (v >>> 24 ||| v >>> 8 &&& (0xFF00 : UInt32))
    (v >>> 8 &&& (0xFF : UInt32) ||| (v &&& (0xFF : UInt32)) <<< 8) (by omega) (by omega)
  by_cases hx : l0.toNat + 256 * l1.toNat + (n0.toNat + 256 * x.toNat) = 65535
  · have hx' := hxor.mpr (by omega)
    simp only [hx, hx', ite_true, and_true]
    by_cases hz : l0.toNat + 256 * l1.toNat = 0
    · have hz' : (v >>> 24 ||| v >>> 8 &&& (0xFF00 : UInt32) == 0) = true := by
        simp only [beq_iff_eq]
        rw [← UInt32.toNat_inj, hlen]
        exact hz
      simp only [hz', ite_true, Spec.Zlib.Stored.State.settle, hz, and_true,
        Decoder.Zlib.Stored.State.afterBlock]
      refine related_reset h ?_ h.last (by omega) (fun _ => hidle)
      rw [h.last]
      split <;> rfl
    · have hz' : ¬ ((v >>> 24 ||| v >>> 8 &&& (0xFF00 : UInt32) == 0) = true) := by
        simp only [beq_iff_eq]
        rw [← UInt32.toNat_inj, hlen]
        exact hz
      simp only [hz', ite_false, Spec.Zlib.Stored.State.settle, hz, and_false, ite_false]
      exact related_reset h rfl h.last hlen (fun hne => absurd rfl hne)
  · have hx' : ¬ ((v >>> 24 ||| v >>> 8 &&& (0xFF00 : UInt32)) ^^^
        (v >>> 8 &&& (0xFF : UInt32) ||| (v &&& (0xFF : UInt32)) <<< 8) == 0xFFFF) = true :=
      fun hh => hx (by have := hxor.mp hh; omega)
    simp only [hx, hx', ite_false, and_true]
    exact related_reset h rfl h.last h.length (fun _ => hidle)


/-- One byte of a field: the decoder's next state. -/
def nextField (d : Decoder.Zlib.Stored.State) (x : UInt8) : Decoder.Zlib.Stored.State :=
  if d.count + 1 < d.mode.need then
    { d with hold := (d.hold <<< 8) ||| x.toUInt32, count := d.count + 1 }
  else d.field ((d.hold <<< 8) ||| x.toUInt32)

/-- A byte of a field (header, dictionary identifier, block header, `LEN` and `NLEN`, trailer):
both references read it, and write nothing. -/
theorem related_field {d : Decoder.Zlib.Stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (x : UInt8) (hdone : d.mode ≠ .done) (hbad : d.mode ≠ .bad)
    (hcopy : d.mode ≠ .copy) :
    Related (nextField d x) (s.take x).1 ∧ (s.take x).2 = none := by
  by_cases hlt : d.count + 1 < d.mode.need
  · simp only [nextField, hlt, ↓reduceIte]
    exact ⟨take_partial h x hlt ▸ related_partial h x hlt, by rw [take_partial h x hlt]⟩
  · have hle : d.count + 1 = d.mode.need := by
      have hp := h.pending
      have hc := h.count
      have hn : 0 < d.mode.need := by
        cases hdm : d.mode <;>
          first
          | exact absurd hdm hcopy
          | exact absurd hdm hdone
          | exact absurd hdm hbad
          | simp [Decoder.Zlib.Stored.Mode.need]
      rcases hp with hp | hp
      · omega
      · have : s.hold.length = 0 := by rw [hp]; rfl
        omega
    simp only [nextField, hlt, ↓reduceIte]
    cases hdm : d.mode
    · exact related_head h x hdm (by rw [hle, hdm]; rfl)
    · exact related_dictid h x hdm (by rw [hle, hdm]; rfl)
    · exact related_type h x hdm (by rw [hle, hdm]; rfl)
    · exact related_lens h x hdm (by rw [hle, hdm]; rfl)
    · exact absurd hdm hcopy
    · exact related_check h x hdm (by rw [hle, hdm]; rfl)
    · exact absurd hdm hdone
    · exact absurd hdm hbad


/-- The decoder's next state after a stored byte. -/
def nextCopy (d : Decoder.Zlib.Stored.State) (x : UInt8) : Decoder.Zlib.Stored.State :=
  let a := (d.a + x.toUInt32) % 65521
  let b := (d.b + a) % 65521
  if d.length ≤ 1 then { d with mode := d.afterBlock, length := 0, a, b }
  else { d with length := d.length - 1, a, b }

/-- The spec's reference in `copy` mode: a stored byte is read when there is room for it. -/
theorem spec_go_copy {s : Spec.Zlib.Stored.State} (hsm : s.mode = .copy) (x : UInt8)
    (rest : List UInt8) (room used : Nat) (out : List UInt8) :
    Spec.Zlib.Stored.go s (x :: rest) room used out =
      if room = 0 then ({ out := out.reverse, used, status := .needMore }, s)
      else Spec.Zlib.Stored.go (s.take x).1 rest (room - 1) (used + 1) (x :: out) := by
  rw [Spec.Zlib.Stored.go.eq_2]
  simp only [hsm, true_and]
  by_cases hroom : room = 0
  · simp [hroom]
  · simp only [hroom, ite_false, take_copy hsm]

/-- The spec's reference in a mode that reads a field: the byte is read, nothing is written and
there is no room to ask for. -/
theorem spec_go_field {s : Spec.Zlib.Stored.State} (hdone : s.mode ≠ .done) (hbad : s.mode ≠ .bad)
    (hcopy : s.mode ≠ .copy) (x : UInt8) (hn : (s.take x).2 = none) (rest : List UInt8)
    (room used : Nat) (out : List UInt8) :
    Spec.Zlib.Stored.go s (x :: rest) room used out =
      Spec.Zlib.Stored.go (s.take x).1 rest room (used + 1) out := by
  obtain ⟨s', hs'⟩ : ∃ s', s.take x = (s', none) := ⟨(s.take x).1, Prod.ext rfl hn⟩
  rw [Spec.Zlib.Stored.go.eq_2, hs']
  cases hsm : s.mode <;> simp_all

/-- The decoder's reference in `copy` mode. -/
theorem go_copy {d : Decoder.Zlib.Stored.State} (hm : d.mode = .copy) (x : UInt8)
    (rest : List UInt8) (room used : Nat) (out : Array UInt8) :
    Decoder.Zlib.Stored.go d (x :: rest) room used out =
      if room = 0 then ({ out := out.toList, used, status := .needMore }, d)
      else Decoder.Zlib.Stored.go (nextCopy d x) rest (room - 1) (used + 1) (out.push x) :=
  Decoder.Zlib.Stored.go.eq_4 _ _ _ _ _ _ hm

/-- The decoder's reference in a mode that reads a field. -/
theorem go_field {d : Decoder.Zlib.Stored.State} (hdone : d.mode ≠ .done) (hbad : d.mode ≠ .bad)
    (hcopy : d.mode ≠ .copy) (x : UInt8) (rest : List UInt8) (room used : Nat)
    (out : Array UInt8) :
    Decoder.Zlib.Stored.go d (x :: rest) room used out =
      Decoder.Zlib.Stored.go (nextField d x) rest room used.succ out := by
  rw [Decoder.Zlib.Stored.go.eq_5 _ _ _ _ _ _ hdone hbad hcopy]
  by_cases hc : d.count + 1 < d.mode.need
  · simp only [nextField, hc, ↓reduceIte]
  · simp only [nextField, hc, ↓reduceIte]

/-- One call of the decoder's reference, as the spec's: the same results, and states that are
still the same state. -/
theorem go_related (input : List UInt8) :
    ∀ (d : Decoder.Zlib.Stored.State) (s : Spec.Zlib.Stored.State) (room used : Nat)
      (outD : Array UInt8) (outS : List UInt8), Related d s → outD.toList = outS.reverse →
      inflatedToSpec (Decoder.Zlib.Stored.go d input room used outD).1 =
          (Spec.Zlib.Stored.go s input room used outS).1 ∧
        Related (Decoder.Zlib.Stored.go d input room used outD).2
          (Spec.Zlib.Stored.go s input room used outS).2 := by
  induction input with
  | nil =>
    intro d s room used outD outS h ho
    have hm := h.mode
    cases hdm : d.mode <;> rw [hdm] at hm <;> simp only [modeToSpec] at hm
    all_goals
      simp [Decoder.Zlib.Stored.go.eq_1, Decoder.Zlib.Stored.go.eq_2, Decoder.Zlib.Stored.go.eq_3,
        Spec.Zlib.Stored.go.eq_1, hdm, ← hm, inflatedToSpec, statusToSpec, ho, h]
  | cons x rest ih =>
    intro d s room used outD outS h ho
    have hm := h.mode
    by_cases hdone : d.mode = .done
    · have hsm : s.mode = .done := by rw [← hm, hdone]; rfl
      rw [Decoder.Zlib.Stored.go.eq_1 _ _ _ _ _ hdone]
      simp only [Spec.Zlib.Stored.go.eq_2, hsm]
      exact ⟨by simp [inflatedToSpec, statusToSpec, ho], h⟩
    by_cases hbad : d.mode = .bad
    · have hsm : s.mode = .bad := by rw [← hm, hbad]; rfl
      rw [Decoder.Zlib.Stored.go.eq_2 _ _ _ _ _ hbad]
      simp only [Spec.Zlib.Stored.go.eq_2, hsm]
      exact ⟨by simp [inflatedToSpec, statusToSpec, ho], h⟩
    by_cases hcopy : d.mode = .copy
    · have hsm : s.mode = .copy := by rw [← hm, hcopy]; rfl
      rw [go_copy hcopy, spec_go_copy hsm]
      by_cases hroom : room = 0
      · simp only [hroom, ite_true]
        exact ⟨by simp [inflatedToSpec, statusToSpec, ho], h⟩
      · simp only [hroom, ite_false]
        exact ih _ _ _ _ _ _ (related_copy h hcopy x) (by simp [ho])
    · have hsdone : s.mode ≠ .done := by
        intro hh; apply hdone; rw [← hm] at hh; cases hdm : d.mode <;> simp_all [modeToSpec]
      have hsbad : s.mode ≠ .bad := by
        intro hh; apply hbad; rw [← hm] at hh; cases hdm : d.mode <;> simp_all [modeToSpec]
      have hscopy : s.mode ≠ .copy := by
        intro hh; apply hcopy; rw [← hm] at hh; cases hdm : d.mode <;> simp_all [modeToSpec]
      obtain ⟨hr, hn⟩ := related_field h x hdone hbad hcopy
      rw [go_field hdone hbad hcopy, spec_go_field hsdone hsbad hscopy x hn]
      exact ih _ _ _ _ _ _ hr ho


/-- One call of the decoder's reference, mapped to the spec's, is one call of the spec's. -/
theorem step_related {d : Decoder.Zlib.stored.State} {s : Spec.Zlib.Stored.State}
    (h : Related d s) (input : List UInt8) (room : Nat) :
    ((toSpec Decoder.Zlib.stored).step d input room).1 = (Spec.Zlib.stored.step s input room).1 ∧
      Related ((toSpec Decoder.Zlib.stored).step d input room).2
        (Spec.Zlib.stored.step s input room).2 :=
  go_related input d s room 0 #[] [] h rfl

/-- The results of any sequence of calls from related states are the same. -/
theorem feedFrom_related (calls : List (List UInt8 × Nat)) :
    ∀ (d : Decoder.Zlib.stored.State) (s : Spec.Zlib.Stored.State), Related d s →
      (toSpec Decoder.Zlib.stored).feedFrom d calls = Spec.Zlib.stored.feedFrom s calls := by
  induction calls with
  | nil => intro d s _; rfl
  | cons c calls ih =>
    intro d s h
    obtain ⟨input, room⟩ := c
    have hs := step_related h input room
    have e1 : (toSpec Decoder.Zlib.stored).feedFrom d ((input, room) :: calls) =
        ((toSpec Decoder.Zlib.stored).step d input room).1 ::
          (toSpec Decoder.Zlib.stored).feedFrom
            ((toSpec Decoder.Zlib.stored).step d input room).2 calls := rfl
    have e2 : Spec.Zlib.stored.feedFrom s ((input, room) :: calls) =
        (Spec.Zlib.stored.step s input room).1 ::
          Spec.Zlib.stored.feedFrom (Spec.Zlib.stored.step s input room).2 calls := rfl
    rw [e1, e2, hs.1, ih _ _ hs.2]

end Stored

/-- The two stored-blocks references give the same results on every sequence of calls on a new
stream. -/
theorem decoder_stored_eq_spec (calls : List (List UInt8 × Nat)) :
    (toSpec Decoder.Zlib.stored).feed calls = Spec.Zlib.stored.feed calls :=
  Stored.feedFrom_related calls _ _ Stored.related_init

/-- The spec's name for a decoder's `After`. -/
def afterToSpec : Decoder.Zlib.After → Spec.Zlib.After
  | .streamEnd => .streamEnd
  | .unused => .unused
  | .trailing => .trailing
  | .extra => .extra
  | .error => .error
  | .needMore => .needMore

namespace Read

/-- What a stream that ended met is the same in both, up to the names. -/
theorem afterToSpec_ofEnd (stop total lastStart : Nat) :
    afterToSpec (Decoder.Zlib.After.ofEnd stop total lastStart) =
      Spec.Zlib.After.ofEnd stop total lastStart := by
  unfold Decoder.Zlib.After.ofEnd Spec.Zlib.After.ofEnd
  split
  · rfl
  · split <;> rfl

/-- The rows that remain after a call are the same in both. -/
theorem advance_eq (rows : List Nat) (done n : Nat) :
    Decoder.Zlib.advance rows done n = Spec.Zlib.advance rows done n := by
  cases rows <;> rfl

/-- The room of a call is the same in both. -/
theorem roomOf_eq (rows : List Nat) (done full : Nat) :
    Decoder.Zlib.roomOf rows done full = Spec.Zlib.roomOf rows done full := by
  cases rows <;> rfl

/-- The decoder's test that a call failed is the spec's, for the result with the status
renamed. -/
theorem failed_iff (st : Decoder.Zlib.Status) (used : Nat) (out : List UInt8) :
    Decoder.Zlib.failed st used out = true ↔
      Spec.Zlib.Inflated.failed { out := out, used := used, status := statusToSpec st } := by
  cases st <;> simp [Decoder.Zlib.failed, Spec.Zlib.Inflated.failed, statusToSpec]

/-- A call of `toSpec i` as `readFrom` makes it: the decoder's result cut to the input and the
room, with the status renamed. -/
theorem call_toSpec (i : Decoder.Zlib.Inflate) (s : i.State) (input : List UInt8) (room : Nat) :
    (toSpec i).call s input room =
      ({ out := (i.step s input room).1.out.take room,
         used := min (i.step s input room).1.used input.length,
         status := statusToSpec (i.step s input room).1.status }, (i.step s input room).2) :=
  rfl


/-- The decoder's `!l.isEmpty` holds exactly when the spec's `l ≠ []` does. -/
theorem not_isEmpty_eq_true_iff (l : List UInt8) : (!l.isEmpty) = true ↔ l ≠ [] := by
  cases l <;> simp

/-- A status renamed is `streamEnd` exactly when it was. -/
theorem status_eq_iff (st : Decoder.Zlib.Status) :
    statusToSpec st = .streamEnd ↔ st = .streamEnd := by
  cases st <;> simp [statusToSpec]

/-- The decoder's loop is the spec's, with the outcome renamed, whenever `len` is the length of
the input. -/
theorem readLoop_eq (i : Decoder.Zlib.Inflate) (full total lastStart : Nat) :
    ∀ (s : i.State) (rows : List Nat) (done consumed : Nat) (acc : Array UInt8)
      (input : List UInt8) (len : Nat) (later : List (List UInt8)), len = input.length →
      (Decoder.Zlib.readLoop i full total lastStart s rows done consumed acc input len later).map
          (fun r => (r.1, afterToSpec r.2)) =
        Spec.Zlib.readFrom (toSpec i) full total lastStart s rows done consumed acc.toList input
          later := by
  intro s rows done consumed acc input len later
  induction s, rows, done, consumed, acc, input, len, later using
    Decoder.Zlib.readLoop.induct i full with
  | case1 s rows done consumed acc len hrows =>
    intro hlen
    obtain rfl : rows = [] := List.isEmpty_iff.mp hrows
    rw [Decoder.Zlib.readLoop.eq_1, Spec.Zlib.readFrom.eq_1]
    simp [afterToSpec]
  | case2 s rows done consumed acc len hrows =>
    intro hlen
    rw [Decoder.Zlib.readLoop.eq_1, Spec.Zlib.readFrom.eq_1]
    have : ¬ rows = [] := fun h => hrows (by simp [h])
    simp [hrows, this]
  | case3 s rows done consumed acc len p ps ih =>
    intro hlen
    rw [Decoder.Zlib.readLoop.eq_2, Spec.Zlib.readFrom.eq_2]
    exact ih rfl
  | case4 s rows done consumed acc len later x xs room r used out hf hrows =>
    intro hlen
    subst hlen
    obtain rfl : rows = [] := List.isEmpty_iff.mp hrows
    rw [Decoder.Zlib.readLoop.eq_3, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf [] done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, roomOf_eq] at hf ⊢
    have hf' := (failed_iff _ _ _).mp hf
    simp only [hf, hf', dite_true, ite_true, List.isEmpty_nil, Option.map_some]
    rfl
  | case5 s rows done consumed acc len later x xs room r used out hf hrows =>
    intro hlen
    subst hlen
    have hne : rows ≠ [] := fun h => hrows (by simp [h])
    obtain ⟨row, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [Decoder.Zlib.readLoop.eq_4, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf (row :: rest) done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, roomOf_eq] at hf ⊢
    have hf' := (failed_iff _ _ _).mp hf
    simp only [hf, hf', dite_true, ite_true, List.isEmpty_cons, Option.map_none,
      reduceCtorEq, ite_false, Bool.false_eq_true]
  | case6 s done consumed acc len later x xs room r used out hf hout =>
    intro hlen
    subst hlen
    rw [Decoder.Zlib.readLoop.eq_3, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf [] done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, roomOf_eq] at hf hout ⊢
    simp only [failed_iff, not_isEmpty_eq_true_iff] at hf hout ⊢
    simp only [hf, hout, dite_false, ite_false, ne_eq, not_false_eq_true, ite_true,
      Option.map_some]
    rfl
  | case7 s done consumed acc len later x xs room r used out hf hout hend =>
    intro hlen
    subst hlen
    rw [Decoder.Zlib.readLoop.eq_3, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf [] done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, roomOf_eq] at hf hout hend ⊢
    simp only [failed_iff, not_isEmpty_eq_true_iff, ne_eq, Decidable.not_not] at hf hout ⊢
    simp only [hf, dite_false, ite_false]
    simp only [hout, eq_true hend, status_eq_iff, not_true_eq_false, ite_true, ite_false,
      Option.map_some, afterToSpec_ofEnd]
  | case8 s done consumed acc len later x xs room r used out stop hf hout hend ih =>
    intro hlen
    subst hlen
    rw [Decoder.Zlib.readLoop.eq_3, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf [] done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, stop, roomOf_eq] at hf hout hend ih ⊢
    simp only [failed_iff, not_isEmpty_eq_true_iff, ne_eq, Decidable.not_not] at hf hout ⊢
    simp only [hf, dite_false, ite_false]
    simp only [hout, hend, status_eq_iff, not_true_eq_false, ite_true, ite_false]
    exact ih (by simp)
  | case9 s done consumed acc len later x xs row rest room r used out hf next hend hnext =>
    intro hlen
    subst hlen
    rw [Decoder.Zlib.readLoop.eq_4, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf (row :: rest) done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, next, roomOf_eq, advance_eq] at hf hend hnext ⊢
    simp only [failed_iff] at hf ⊢
    simp only [List.isEmpty_iff] at hnext ⊢
    simp only [hf, dite_false, ite_false, reduceCtorEq]
    simp only [eq_true hend, status_eq_iff, ite_true, hnext, Option.map_some,
      Array.toList_appendList, afterToSpec_ofEnd]
  | case10 s done consumed acc len later x xs row rest room r used out hf next hend hnext =>
    intro hlen
    subst hlen
    rw [Decoder.Zlib.readLoop.eq_4, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf (row :: rest) done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, next, roomOf_eq, advance_eq] at hf hend hnext ⊢
    simp only [failed_iff] at hf ⊢
    simp only [List.isEmpty_iff] at hnext ⊢
    simp only [hf, dite_false, ite_false, reduceCtorEq]
    simp only [eq_true hend, status_eq_iff, ite_true, hnext, ite_false, Option.map_none]
  | case11 s done consumed acc len later x xs row rest room r used out stop hf next hend ih =>
    intro hlen
    subst hlen
    rw [Decoder.Zlib.readLoop.eq_4, Spec.Zlib.readFrom.eq_3]
    generalize hc : (toSpec i).call s (x :: xs) (Spec.Zlib.roomOf (row :: rest) done full) = c
    obtain ⟨r', s'⟩ := c
    rw [call_toSpec] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [room, r, used, out, next, stop, roomOf_eq, advance_eq] at hf hend ih ⊢
    simp only [failed_iff] at hf ⊢
    simp only [hf, dite_false, ite_false, reduceCtorEq]
    simp only [hend, status_eq_iff, ite_false]
    rw [← Array.toList_appendList]
    exact ih (by simp)

end Read

/-- `readImage`, libpng's progressive reading of the IDAT payloads (the module doc says which
reader and which build), is the same in both, up to the names of the outcomes. -/
theorem readImage_eq (i : Decoder.Zlib.Inflate) (rows : List Nat) (full : Nat)
    (idat : List (List UInt8)) :
    (Decoder.Zlib.readImage i rows full idat).map (fun r => (r.1, afterToSpec r.2)) =
      Spec.Zlib.readImage (toSpec i) rows full idat :=
  Read.readLoop_eq i full _ _ i.init rows 0 0 #[] [] 0 idat rfl

/-- The decoder's `adler32` is the spec's. -/
theorem decoder_adler32_eq_spec (l : List UInt8) :
    Decoder.Zlib.adler32 l = Spec.Zlib.adler32 l :=
  Adler.adler32_eq l

/-- Decompressing the IDAT payloads is the same in both. -/
theorem decoder_decompress_eq_spec (q : Spec.Quirks) (i : Decoder.Zlib.Inflate) (rows : List Nat)
    (full : Nat) (idat : List (List UInt8)) :
    Decoder.Zlib.decompress q i rows full idat =
      Spec.Zlib.decompress q (toSpec i) rows full idat := by
  have hread := readImage_eq i rows full idat
  have hrun : (toSpec i).run idat.flatten (rows.sum + 1) =
      inflatedToSpec (i.run idat.flatten (rows.sum + 1)) := rfl
  unfold Decoder.Zlib.decompress Spec.Zlib.decompress
  rw [hrun]
  rw [← hread]
  generalize i.run idat.flatten (rows.sum + 1) = r
  generalize Decoder.Zlib.readImage i rows full idat = res
  simp only [inflatedToSpec, Read.status_eq_iff]
  split
  · rfl
  · rcases res with _ | ⟨out, aft⟩
    · rfl
    · cases aft <;> rfl

end Png.Proofs.Zlib

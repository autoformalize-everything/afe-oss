/-!
# bzip2: where the C decoder is more lenient than the format

`Bzip2.Spec.Format` describes what `bzip2 -d` accepts, and the C decoder accepts more than the
format defines: it reads fields it never checks, and tolerates values no conforming writer
produces. Each such leniency is a field of `Quirks`. The decoder takes a `Quirks` argument
(`Format.decode`, default `Quirks.upstream`); with a field `false` it rejects what that leniency
would let through, and otherwise reads exactly as before.

* `Quirks.upstream`: all leniencies on, the vendored C behaviour. Every result proved about
  `Format.decode` with the default argument is about this mode.
* `Quirks.strict`: all off, the format as its writer defines it.

Each field is documented in `docs/DEVIATIONS.md` (the C lines, the rule it relaxes, what C
does, and a classification); `tools/check_deviations.py` keeps the two in step. A field only
widens what is accepted. It never changes what an accepted stream decodes to.
-/

namespace Bzip2.Spec

/-- The leniencies of the C decoder, one per field; `true` means the C behaviour. -/
structure Quirks where
  /-- More than `BZ_MAX_SELECTORS` = 18002 selectors (`bzlib_private.h:125`): C reads them all
  and keeps the first 18002 (`decompress.c:299-306`). Strict: a data error. -/
  ignoreExcessSelectors : Bool
  /-- A code-length table whose Kraft sum is below 1: C builds its decoding tables from any
  lengths in 1..20 (`decompress.c:323-352`, `huffman.c:170-200`). Strict: a data error. -/
  allowIncompleteHuffman : Bool
  /-- A code-length table whose Kraft sum is above 1, i.e. not a prefix code; some of its
  codewords can never be decoded (see `Bzip2.Spec.Huffman`). Strict: a data error. -/
  allowOversubscribedHuffman : Bool
  /-- An RLE1 repeat count above 251 (a run longer than 255 bytes): C adds any count byte to 4
  (`bzlib.c:584`, `659`, `754`, `799`), while the writer caps runs at 255
  (`bzlib.c:276-277`). Strict: a data error. -/
  allowLongRuns : Bool
  /-- Non-zero padding after a stream's combined CRC: C never reads those bits; the writer
  pads with zeros (`compress.c:46-54`). Strict: a data error. -/
  ignorePaddingBits : Bool
  /-- Bytes after the last stream that do not start a stream: `bzip2 -d` warns "trailing
  garbage after EOF ignored" and succeeds (`bzip2.c:531-543`). Strict: a magic error. -/
  allowTrailingGarbage : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Quirks

/-- The format as its writer defines it: no leniency. -/
def strict : Quirks where
  ignoreExcessSelectors := false
  allowIncompleteHuffman := false
  allowOversubscribedHuffman := false
  allowLongRuns := false
  ignorePaddingBits := false
  allowTrailingGarbage := false

/-- The vendored C decoder (`bzip2 -d`): every leniency. -/
def upstream : Quirks where
  ignoreExcessSelectors := true
  allowIncompleteHuffman := true
  allowOversubscribedHuffman := true
  allowLongRuns := true
  ignorePaddingBits := true
  allowTrailingGarbage := true

/-- `q` allows at most what `q'` allows. -/
def le (q q' : Quirks) : Prop :=
  (q.ignoreExcessSelectors → q'.ignoreExcessSelectors) ∧
  (q.allowIncompleteHuffman → q'.allowIncompleteHuffman) ∧
  (q.allowOversubscribedHuffman → q'.allowOversubscribedHuffman) ∧
  (q.allowLongRuns → q'.allowLongRuns) ∧
  (q.ignorePaddingBits → q'.ignorePaddingBits) ∧
  (q.allowTrailingGarbage → q'.allowTrailingGarbage)

instance : LE Quirks := ⟨le⟩

instance (q q' : Quirks) : Decidable (q ≤ q') := by
  unfold LE.le instLE le
  infer_instance

/-! The fields of `upstream` and `strict`, for `simp`: proofs about the default mode see
`require (rule || Quirks.upstream.field)` and need it to reduce to `require true`. -/

@[simp] theorem upstream_ignoreExcessSelectors : upstream.ignoreExcessSelectors = true := rfl
@[simp] theorem upstream_allowIncompleteHuffman : upstream.allowIncompleteHuffman = true := rfl
@[simp] theorem upstream_allowOversubscribedHuffman :
    upstream.allowOversubscribedHuffman = true := rfl
@[simp] theorem upstream_allowLongRuns : upstream.allowLongRuns = true := rfl
@[simp] theorem upstream_ignorePaddingBits : upstream.ignorePaddingBits = true := rfl
@[simp] theorem upstream_allowTrailingGarbage : upstream.allowTrailingGarbage = true := rfl
@[simp] theorem strict_ignoreExcessSelectors : strict.ignoreExcessSelectors = false := rfl
@[simp] theorem strict_allowIncompleteHuffman : strict.allowIncompleteHuffman = false := rfl
@[simp] theorem strict_allowOversubscribedHuffman :
    strict.allowOversubscribedHuffman = false := rfl
@[simp] theorem strict_allowLongRuns : strict.allowLongRuns = false := rfl
@[simp] theorem strict_ignorePaddingBits : strict.ignorePaddingBits = false := rfl
@[simp] theorem strict_allowTrailingGarbage : strict.allowTrailingGarbage = false := rfl

example : strict ≤ upstream := by decide
example : ¬ upstream ≤ strict := by decide

end Quirks

end Bzip2.Spec

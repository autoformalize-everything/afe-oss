/-!
The Lean side of the bzip2 trial's Rocq–Lean differential fuzzer (`trial/difffuzz/`): one module
`Bzip2.DiffFuzz.<function>` per harness `trial/difffuzz/<function>.c`, holding the Oracle calls
that harness makes, as `@[export]` functions over `ByteArray`s and machine numbers in the format
of `Bzip2.Ffi.Unit.Bytes`. The Lake library `Bzip2DiffFuzz` builds every such module by glob.
-/

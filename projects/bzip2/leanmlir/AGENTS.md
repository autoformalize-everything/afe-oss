# The `leanmlir` track: notes for agents

This track proves bzip2's library functions in [Lean-MLIR](https://github.com/opencompl/lean-mlir):
each C function is imported mechanically from clang's LLVM IR into Lean-MLIR's SLLVM dialect,
and proofs are about that program's meaning. Read this file, then `README.md` (round 0's
experience with `BZ2_hbAssignCodes`) and `../trial/CONTRACT.md` (what a task delivers).

## The rule that overrides the others

**A function task never changes the toolchain.** That is `patches/`, `tools/`,
`Bzip2LeanMLIR/` (the shared library), `lakefile.toml`, `lake-manifest.json`, the image, and
everything under another function's `fn/<g>/`. If the program cannot be stated, the semantics is
wrong or missing something, the importer mis-translates, or a lemma you need belongs in the
shared library: **stop, write `blocked` in your results record with the reason and the evidence
(file, line, error), and finish.** Do not work around it (no local copy of the program, no
axiom, no weaker statement). A lemma that would belong in the shared library may be written in
your own `fn/<f>/` and reported in `notes` as a follow-up.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `fn/<f>/Program.lean` | `<f>` imported: `Bzip2LeanMLIR.Fn.<f>.fn`, `.env`, `.sem` | `tools/import_c.py` only (setup) |
| `fn/<f>/ir.ll` | the LLVM IR it was imported from, with the struct types and globals it uses | `tools/import_c.py` only |
| `fn/<f>/*.lean` (others) | your proofs; any module name under `fn/<f>/`, namespace `Bzip2LeanMLIR.Fn.<f>` | the task for `<f>` |
| `results/<f>.toml` | the results record (CONTRACT.md §4) | the task for `<f>` |
| `Bzip2LeanMLIR/CFG.lean` | the CFG semantics: `Fn`, `Node`, `Env`, `Fn.run`, lemmas | setup |
| `Bzip2LeanMLIR/{Dialect,Bits,Loop}.lean` | round 0's `scf` glue and bit lemmas | setup |
| `Bzip2LeanMLIR/ImportTests.lean` | `#guard` runs of imported programs | setup |
| `fn/BZ2_hbAssignCodes/RoundZero/` | round 0's hand transcription and its L2 proof | setup (read it for recipes) |
| `patches/` | our patches to Lean-MLIR (`git am` order) | setup |
| `tools/import_c.py` | the importer; its docstring lists how each IR instruction is translated | setup |
| `upstream.sha256` | hashes of the C sources the importer reads | setup |

A module `fn/<f>/Foo.lean` is the Lean module `<f>.Foo`. Import your callees' programs and
proofs as `import <g>.Program`, `import <g>.Spec` (never edit them).

## Commands

The image `afe-bzip2-leanmlir:dev` has everything; there is no network.

```sh
sh tools/prepare.sh                   # links .lean-mlir and .lake/packages to the image's Lean-MLIR
lake build <f>.Program                # the imported program (seconds; BZ2_decompress ~6 min)
lake build <f>.Proof                  # your module
lake env lean fn/<f>/Scratch.lean     # a scratch file (delete it before you finish)
./check-task.sh <f>                   # the acceptance check; logs in build/check/<f>/
python3 tools/import_c.py --check <f> # does Program.lean regenerate identically?
```

Keep scratch elaborations to a minute or two. `#eval`/`#guard` of `Fn.runBounded` works on
small memories (see `ImportTests.lean`); `Fn.run` is noncomputable.

## The formal form (read `Bzip2LeanMLIR/CFG.lean`, 250 lines)

A function is an `Fn`:
- **slots** `tys`: every value that lives across nodes (parameters, phis, values used in another
  node, call arguments and results, global addresses, the return value). `Program.lean` lists
  each slot with the IR value it holds. A slot nobody wrote is `poison`.
- **nodes**, node 0 the entry:
  - `.code ins outs nodeK`: `nodeK` is a straight-line SLLVM `Com` over slots `ins` (variable
    `i` is slot `ins[i]`) returning the next node's index (`i32`) and the new values of `outs`.
    One LLVM basic block is one code node (cut every 48 instructions, and at each call). The
    terminator is a `select` chain on the node index; the successor's phis are written under the
    same condition (`select c new old`), so a slot keeps its value on other edges.
  - `.call "g" args res next`: call `g` through the environment; `.callPtr fp args res next`:
    call the function pointer in slot `fp`; `.ret`: return the slots `fn.ret`.
- `Fn.run env fn args`: step from node 0 until `.ret`. **UB** (`.poison`) on: a poison node
  index (branch on poison), an index naming no node (`unreachable` jumps to `2^32-1`), any UB in
  a node or callee, and **non-termination** (it takes the least fuel at which `runFuel`
  finishes). So "`run` returns a value" means "no UB and terminates".
- `Env`: `global name` (addresses of tables, string constants, functions; file-local globals
  are named `file.c:name`), `call name argTys retTys args`, `callPtr p ...`.
  `Fn.<f>.env X` binds the library callees to their imported programs (`Fn.callee`, which is UB
  if the call site's types differ from the callee's) and leaves libc, `fp.*` floating point and
  function pointers to `X`. `Fn.<f>.sem X = fn.run (env X)` is the function's meaning.

The memory (Lean-MLIR's SLLVM, `SSA/Projects/SLLVM/Dialect/Semantics/`): blocks of bytes, each
one `BitVec (8 * length)`, little-endian; a pointer is a block id and a 64-bit byte offset.
`load w`/`store w` are UB on a poison pointer, a dead or missing block, or an access past the
block's end; **`store` of a poison value is UB** (SLLVM cannot store poison). No alignment. Our
patches:
- `0001`: `store` replaces the stored bits (upstream or-ed them in at the wrong offset);
- `0002`, `0003`: `bool`/`int`/`nat` types and `forN`/`ifN` for `scf` (round 0 only);
- `0004`: pointers in memory. A pointer is stored as `ptrToInt p` (block id in bits 40-63,
  offset in bits 0-39; **poison** if the id is `≥ 2^24` or the offset `≥ 2^40`) and loaded as
  `intToPtr`. `null` is `intToPtr 0` (block 0, offset 0): **assume block 0 is never live**.
  `icmpPtr .eq/.ne` compares block and offset; orderings are poison across blocks.
  `selectPtr` is `select` on pointers.

How C/IR features come out (details in `tools/import_c.py`'s docstring):
- `getelementptr` is `ptr.add` of the byte offset (struct offsets from the x86-64 layout;
  variable indices `sext` to i64 and multiplied); `inbounds` is dropped.
- `alloca` allocates a fresh, **zero-filled** block (C would leave it indeterminate).
- A phi's `undef` input leaves the slot as it was (poison if never written).
- `llvm.memset` with constant arguments is byte stores; floating point (`sitofp`, `fpext`,
  `fmul`, `fdiv`; only in verbosity output) is a call of `fp.<op>.<types>` in the `Env`, with
  floats as 32/64-bit integers.
- `BZ2_bz__AssertH__fail` calls `exit` (an `Env` call, which returns) and then reaches
  `unreachable`: **every call of it is UB**. So proving "no UB" includes proving that no
  assertion fails, which is what bzip2's `AssertH` means.
- `fprintf`, `malloc`/`free` (only through `bzalloc`/`bzfree` function pointers), `FILE*`
  functions are `Env` calls: a theorem must state what it assumes of them as hypotheses on `X`.

## Statements, by level

Put each level's theorem in its own module, e.g. `fn/<f>/Safe.lean`, `fn/<f>/Refines.lean`,
namespace `Bzip2LeanMLIR.Fn.<f>`. List every hypothesis of the top theorem, in words, in
`preconditions`. `check-task.sh` requires that each listed theorem's statement reaches
`Bzip2LeanMLIR.Fn.<f>.fn` (through `sem`/`env` is fine) from L1 up, and the `oracle` from L2 up.

- **L0 ingested.** `fn/<f>/Program.lean` regenerates and builds. Done in setup for all 64.
- **L1 safe.** No UB and termination under stated preconditions:
  ```lean
  theorem safe (X : Env) (hX : <what the callees outside the library do>)
      (args : HVector TyDenote.toType fn.argTys) (s : GlobalState) (h : <preconditions>) :
      ∃ r s', (sem X args : StateT GlobalState PoisonOr _) s = .value (r, s')
  ```
- **L2 functional.** The same, and the result and the memory afterwards are the Oracle's
  (`oracle` in the record): e.g. `... = .value (r, s') ∧ decode s' = Oracle.f (decode s)`, with
  the representation (`decode`, which bytes of which block) defined in your module. **Import
  the Oracle**: this track and the bzip2 project are both on Lean v4.36.0 and Mathlib v4.36.0,
  and the project (`..`, Lake package `bzip2`) is a dependency, so any module under `fn/<f>/`
  can `import Bzip2.Oracle.Compress.Huffman` and use `Bzip2.Oracle.Compress.Huffman.assignCodes`
  (as `fn/BZ2_hbAssignCodes/RoundZero/Eval.lean` does); likewise every `Bzip2.Oracle.*` module.
  Do not copy Oracle definitions: check-task.sh requires the `oracle` of the record to be
  defined in a `Bzip2.Oracle.*` module.
- **L3 modular.** The proof of `<f>` uses its callees' L2 theorems, not their code: step over a
  `.call "g"` node with `g`'s theorem (about `Fn.g.sem X`), meeting its preconditions. List the
  callees in `uses`; each needs its own record at L2 or above, or at L1 for a callee with no Oracle
  function in `trial/oracle-map.tsv`, such as `BZ2_bz__AssertH__fail`.
- **L4 end to end.** Chain to `Spec` through the `Oracle ⊑ Spec` theorem. `Bzip2.Spec.*` and
  `Bzip2.Proofs.*` are importable the same way as the Oracle (same toolchain; the first import
  builds them in `../.lake/build`).

## Recipes

From round 0 (`fn/BZ2_hbAssignCodes/RoundZero/`, `README.md`):
- `simp_peephole` / `simp only [simp_denote, simp_sllvm]` turn a `Com`'s denotation into an
  `EffectM` program (`RoundZero/Denote.lean`). `SLLVM.Op.icmp` is a composition (`∘`): unfold it
  (`Function.comp`) or `simp` gets stuck.
- Run `load`/`store` on a concrete block with lemmas like `RoundZero/Ops.lean`'s; `Bits.lean`
  has `extract_storeBits_same` (a load after a store at the same offset).
- Regions' `HVector` results must be destructured (`match`/`cases`) before valuation lookups
  reduce.
- Copy a node's simp normal form into a named definition and prove `node_denote : ... = mirror`
  once; later proofs rewrite with it (round 0's `thenS`, `innerS`).
- Overflow (`nsw`): carry an arithmetic bound in the invariant (round 0: `(vec + 2a) 2^s ≤
  a 2^22`).
- A `decide` on a big `BitVec` is slow; state bit facts generally and prove them with
  `BitVec` lemmas.

For the CFG form (from the setup; no proof has used them yet, so treat them as a starting point):
- `Fn.run_of_runFuel`: to prove `sem X args s = .value (r, s')`, give a fuel `n` with
  `runFuel ... n 0 (init ...) s = .value (some r, s')`. `Fn.run_eq` covers the UB case too.
- `Fn.runFuel_succ` unfolds one step; `Fn.step` looks up `fn.nodes[pc]?` (a list: `simp [fn]`
  or a lemma `fn.nodes[k]? = some (.code ...) := rfl`) and runs the node.
- Loops: prove a lemma "from node `h` with state satisfying `Inv k`, `runFuel (m + c*k)` reaches
  node `e` with `Inv'`" by induction on `k`; slots are a function `State tys` updated with
  `Function.update` (`write`), so `Function.update_self`/`update_of_ne` do the bookkeeping.
- Read `ir.ll` next to `Program.lean`: slot comments and the `-- %x = ...` comments on each
  operation map the Lean back to the IR, and `upstream/` maps the IR back to the C.

## Pitfalls

- `Program.lean` is generated: never edit it. `check-task.sh` regenerates it in the image.
- A theorem about something other than the imported `fn` (a hand-written program, a copy of a
  node) does not count, at any level.
- `sorry`, `admit`, `axiom`, and `native_decide` (its axiom is not allowed) fail the check.
- `Fn.callee` is UB when argument or result types at the call site differ from the callee's;
  check-task.sh does not check this, a proof will find it.
- `lakefile.toml` turns on two Lean 4.36 `backward.*` options (defeq through instances, simp
  inside instances) that Lean-MLIR's proofs and round 0's need; patches/0006 does the same for
  Lean-MLIR. If a proof fails only in a fresh `lean` call, pass them too (`lake env lean` does
  not read the lakefile's `moreLeanArgs`).
- Import the Oracle; never copy or restate it. A definition with the Oracle's name in your own
  module fails check-task.sh.

## Results record

`results/<f>.toml`, every field present (CONTRACT.md §4). `level` is the highest level whose
theorems check; `theorems` are fully qualified; `blocked` says why the function stops below the
next level (empty if it does not stop); `notes` names follow-ups for the shared library.

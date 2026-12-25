# The `amd64` track: notes for agents

libbz2's functions **as x86-64 machine code**: the bytes clang 22.1.8 emits for them, on the formal
processor model of Anthropic's [rattle](https://github.com/anthropics/rattle) repository (its folder
`x86-model`; nothing of the Rattle language or of AnTT is used). Everything of ours is Lean 4.36,
the converter and the checks included. It is the x86-64 counterpart of `../prooflib`
(AArch64): same C, same compiler, same flags but for the target.

**Status: set up, at L0.** 63 of the 64 functions are listed and checked; `bz_config_ok` has no
code. There is no call contract yet, so `check-task.sh` accepts nothing above L0 (see Gaps).

## Layout

| Path | What |
|---|---|
| `objects/build.sh`, `SHA256SUMS` | compiles the seven objects from `../upstream`; their pinned hashes |
| `Ingest.lean` | the converter: ELF object to `fn/<f>/Code.lean`, decoding with the model's own decoder |
| `Bzip2Amd64/Listing.lean` | what a listing says: `Line`, `Ok`, and the lemmas its proof uses |
| `fn/<f>/Code.lean` | generated: `lines`, and `ok : Ok size lines` |
| `Check.lean`, `check-task.sh`, `verify.sh` | the checks (`../trial/CONTRACT.md` section 5) |
| `tests/run-checks.sh` | tests that the checks reject what they must |
| `results/<f>.toml` | the records |
| `patches/` | our changes to x86-model (Lean 4.36), applied in the image |
| `vendor/x86-model` | link to the model, prebuilt in the image (`scripts/use-image-packages.sh`) |

## Commands

In the `afe-bzip2-amd64` image, from this directory, without network:

```sh
scripts/use-image-packages.sh                      # once per checkout
./check-task.sh <f>
./verify.sh -j 8                                   # everything, from clean
tests/run-checks.sh                                # after changing a check
lake env lean --run Ingest.lean <f> objects/build/<obj>.o   # regenerate a listing
llvm-objdump -dr objects/build/<obj>.o --disassemble-symbols=<f>
```

## What L0 says, and what is trusted

`ok : Ok size lines` says that the lines cover the function's bytes without gaps and, for each line:
- its bytes decode to its instruction on **every** processor with `baseFeatures` (SSE2 and older);
- if the linker fills a field in it, the bytes decode whatever the linker writes, on the base
  processor (`DecodesLinked`);
- clang's long alignment NOPs are the exception to the first: decoded on the base processor only
  (`Line.Pads`).

The kernel checks this. Trusted: Lean; the model (tested against chips by its authors, not proved,
and those tests are not public); that the bytes, symbols and addends are the object's, which
`check-task.sh` compares through `Ingest.lean`'s ELF reader. Not trusted: clang, `llvm-objdump`, and
how `Ingest.lean` splits and names instructions.

## The program logic

`X86Demo/ProofInfra` in the model has a weakest precondition for one thread that already deals with
store buffers, paging, page faults and interrupts: `WpEnv.Computes` (one instruction),
`Program.Steps`, `Spec`, and the soundness theorem `adequate`. Read `x86-demo/README.md`,
`ProofInfra/Sem.lean`, `ProofInfra/Proofs/Insn.lean`, then `X86Demo/Proofs/Instructions.lean`, whose
rules show how an instruction's meaning unfolds.

## Gaps: setup work before L1

1. **Call contract.** The logic is about whole processes that end by `exit_group`. We need the
   counterpart of ProofLib's `AbiCallOk` for the System V ABI: from entry to `ret`, with callee-saved
   registers, the stack and the framed memory kept.
2. **Instruction rules.** It has rules for a few 64-bit register instructions, stack slots, `jcc`,
   `div` and `imul`. libbz2 also needs 32-, 16- and 8-bit forms, loads and stores with scaled
   indexes, shifts, `cmov`, `setcc`, `movzx`/`movsx`, and a little SSE2.
3. **Placement.** `DecodesLinked` covers any link, but there is no model yet of a placement that
   gives symbols their addresses, nor of the data sections (`BZ2_crc32Table`, `BZ2_rNums`, strings).
4. **A decompiler**, as prooflib has, from listings to structured blocks. Without one, large functions
   (`BZ2_decompress`: 3,945 instructions) are out of reach.
5. **The long NOPs** on every processor, for proofs that run through one.

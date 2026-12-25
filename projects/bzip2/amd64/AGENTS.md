# The `amd64` track: notes for agents

libbz2's functions **as x86-64 machine code**: the bytes clang 22.1.8 emits for them, on the formal
processor model of Anthropic's [rattle](https://github.com/anthropics/rattle) repository (its folder
`x86-model`; nothing of the Rattle language or of AnTT is used). Everything of ours is Lean 4.36,
the converter and the checks included. It is the x86-64 counterpart of `../prooflib`
(AArch64): same C, same compiler, same flags but for the target.

**Status.** 63 of the 64 functions have L0 listings. `bz_config_ok` has no code.
`mmed3` and `BZ2_hbAssignCodes` additionally reach L2 with the System V integer call
contract below. Older L0 records still describe the original setup blocker.

## Layout

| Path | What |
|---|---|
| `objects/build.sh`, `SHA256SUMS` | compiles the seven objects from `../upstream`; their pinned hashes |
| `Ingest.lean` | the converter: ELF object to `fn/<f>/Code.lean`, decoding with the model's own decoder |
| `Bzip2Amd64/Listing.lean` | what a listing says: `Line`, `Ok`, and the lemmas its proof uses |
| `Bzip2Amd64/Execution.lean` | progress to a single commit in a Linux run |
| `Bzip2Amd64/Call.lean` | the ABI contract, listing rule and soundness theorem |
| `Bzip2Amd64/Memory.lean` | stores seen through linear addresses: `Sole`, `Mapped`, `get_store` |
| `Bzip2Amd64/Instructions.lean` | additional integer and flat data-memory instruction rules |
| `fn/mmed3/Proof.lean` | the first L2 proof, including the private Oracle reference |
| `fn/BZ2_hbAssignCodes/Proof.lean` | loops, array loads and stores, a saved register; `Codes.lean` has the pure facts |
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

## System V calls

`CallOk lines depth pre post` quantifies over the entry address, integer registers,
address space, memory and return address. For any entry satisfying `Called` and `pre`,
it gives an instruction budget and a proof of `Path` within it. `CallOk.sound` gives
the same budget for every fair `X86.User.Run x86Isa` with the model's `linux` kernel.
The resulting `Segment` ends with the thread ready at the saved return address and
RSP increased by eight. `Returned` preserves RBX, RBP, R12 through R15 and DF, and
establishes `post.result` on the entry, final RAX and memory. `Matches` preserves
MXCSR and the x87 control word. For narrow arguments or results, project just the
specified bits in the relation. Other bits can take any value.

Memory is the calling thread's view including buffered stores. `Frame` keeps every
mapped byte at every model step except linear addresses named by `post.writes` and
the `depth` bytes immediately below entry RSP. Include red zone use in that depth.
An alias outside those regions also protects the byte. `guarded` restricts new stores
while allowing old buffered writes to drain. `Segment.end_frame` gives the final frame.

### Assumptions

- `Called` requires the actual listing bytes executable at entry RIP plus each offset,
  wholly below 2^47, with the base features on every core. DF is clear. RSP is below
  2^47 and is 8 modulo 16. Its eight readable bytes hold the little-endian return
  address, also below 2^47. The proof ends before fetching from that address.
- `Plain` requires 64-bit user code, TF and AC clear, protection key zero unrestricted,
  null data segments and FS base below 2^47 minus one page. Instruction starts use the
  model's `ThreadMode` and `NothingPending`, including user CET off, no hardware
  breakpoints enabled and no pending trap or interrupt shadow.
- The run starts with one ready thread. `Here` and `Execution.Sound` require all
  other threads absent, the current process selected, no exit, no pending signal
  for the thread and no registered restartable sequences. All bytes are stable against
  interference. Code is immutable,
  prefetched code agrees, other agents' store buffers are drained and the thread's
  buffered stores have write rights. For example, use separate text and stack pages,
  mark the text as code and the stack writable, and start with empty buffers and
  prefetch queues. A buffered push of the return address is also allowed.
- **No registered rseq, so an ordinary glibc process is not covered.** glibc 2.35 and later
  registers a restartable-sequence area for every thread by default (the image's 2.36 does), so
  `CallOk.sound` says nothing about a call from such a thread. A process started with
  `GLIBC_TUNABLES=glibc.pthread.rseq=0` in its environment meets this assumption, as does a libc
  that does not register, such as glibc before 2.35. It is assumed because, with an area
  registered, the model's Linux may write it when returning from an interrupt (`refreshRseq`):
  a user-memory write outside the frame, which the resume proof (`Job.resume` in
  `Bzip2Amd64/Execution.lean`) does not handle.
- The world is passive (no external actions on the process, able to take its owed
  silent steps). The run is fair in the model's sense. The proof uses its guarantee
  of eventual commits for an unblocked thread. Interrupts, core changes, prefetch,
  paging and retries can occur. `Job.advance` proves progress to the first commit.
  Every intermediate state is modelled and the only exceptions are delayed page
  faults on mapped addresses that Linux handles by resuming. Only commits count
  against the budget.

### Proving a function

1. Keep the generated listing intact. Import it and the shared rules in
   `fn/<f>/Proof.lean`. State a closed theorem directly as
   `CallOk lines depth pre ⟨writes, result⟩`. Put function-specific assumptions in
   `pre` on the entry, including any required data permissions.
2. Supply a budget including RET. For unchanged memory use `Path.step ok` with the
   line index, membership bound, non-NOP proof, entry conditions, frame and RIP
   equation. It uses `Loaded.cycle` to fetch and decode on the actual core. Apply the
   appropriate `WpEnv.Computes` rule (reuse the model's `jcc`, `push` and `pop`), prove
   each branch, then discharge the frame and `Returned`. See `mmed3`
   (`blocksort.c:581-592`) for a budget of 11 with a shorter taken branch and zero
   scratch bytes.
   With loops or stores, state goals as `Within c F Q N` (the postcondition is reached on
   any budget of at least `N`) and advance with `Within.step`, which also reloads the
   listing after stores; branches of different length then compose with `Within.mono`.
   For a store, `PointsTo.guarded_frame` supplies write permission and `Frame.store`
   keeps the frame; both ask that the written addresses have no alias (`Sole`).
   `PointsTo.store_same` and `PointsTo.store_apart` say what is read afterwards, and
   `PointsTo.of_frame` restores unchanged input bytes. See `BZ2_hbAssignCodes`
   (`huffman.c:152-166`): invariants `Keeps`, `At` and `Held`, a depth of 8 for one PUSH.
3. Record every assumption in `results/<f>.toml`, set `terminates = true`, and list
   the fully qualified contract theorems. The checker audits `ok` separately. L1
   establishes safety and return. For L2 and above, apply the Oracle directly in
   the result field and use the name in `../trial/oracle-map.tsv` even for private
   declarations. L3 uses proved callee contracts and lists callees in `uses` at L2
   or higher (L1 suffices where the map has no Oracle). L4 also chains to the Spec.
   The checker verifies statement shape, names, levels and allowed dependencies.
   Review the meaning of the pre/postconditions and modular or Spec reasoning by hand.
4. Run `./check-task.sh <f>`. If the toolchain cannot express the next level, record
   the blocker and stop. Shared toolchain changes belong in setup tasks.

### Calling rule for future work

For a CALL from aligned stack pointer S, establish the push of the continuation PC
at S − 8 and the callee entry conditions and precondition there. Reserve the return
slot plus the callee depth below S, disjoint from live caller storage. Show that
this scratch region and the callee's named writes fit the caller's frame. Apply the
callee contract, resume the proof at the continuation with RSP = S and the callee
postcondition, and quantify over all permitted caller-saved clobbers. Add the CALL
and callee budgets to the continuation bound. This is a proposed composition rule.

## Gaps

1. **Calls.** The contract covers integer leaves. The CALL instruction and the
   composition rule above still need proofs.
2. **Registered rseq.** `CallOk.sound` excludes default glibc processes (see Assumptions).
   Covering them needs the resume proof to handle Linux's writes to the rseq area, with that area
   required to be apart from the protected memory and excluded from the frame.
3. **Instruction rules.** In addition to the model's rules we have register CMP8,
   CMP32, CMP64, CMP32 with an immediate, MOV32, CMOV32, unsigned MOVZX from
   8 to 32 bits, 32-bit ALU register and immediate forms, 64-bit immediate ALU,
   INC32, TEST32 against itself, TEST8 with an immediate, LEA32, near JMP64,
   and near RET64 without an immediate adjustment. The ALU, INC and TEST rules here say
   that DF is kept, which `Returned` needs; the model's `testSelf` and 64-bit register ALU
   rules do not. `effectiveOffset_indexed` computes `base + index*scale + disp`, and
   `equal_compare`, `notEqual_compare`, `greater_compare32` read conditions after CMP.
   Flat data-memory MOVZX of one byte and MOV32 stores accept any address expression,
   including scaled indexes; the stores require four-byte alignment. Other widths,
   shifts, SETcc, sign extension and SSE2 remain.
4. **Placement.** `DecodesLinked` covers any link, but there is no model yet of a placement that
   gives symbols their addresses, nor of the data sections (`BZ2_crc32Table`, `BZ2_rNums`, strings).
5. **A decompiler**, as prooflib has, from listings to structured blocks. Without one, large functions
   (`BZ2_decompress`: 3,945 instructions) are out of reach.
6. **The long NOPs** on every processor, for proofs that run through one.

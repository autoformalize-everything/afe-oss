# Bounded model checking pilot: CBMC on the Huffman table functions

A pilot (PLAN.md, WS4 item 3): can CBMC prove `BZ2_hbAssignCodes` and
`BZ2_hbCreateDecodeTables` (`huffman.c:152-200`) free of undefined behaviour and equal to a
clean reference, for every input up to the C's own bounds, and should bounded model checking
be a standard check before proof work on a new project? **Answer: not for functions like
these.** It works on toy bounds, and the cost grows too fast to reach the real ones.

## What was checked

`huffman.c` (this directory) is the harness; its header comment states the properties.
For a fixed alphabet size `ALPHA` and every choice of code lengths, it asserts:

- no out-of-bounds access, signed overflow or bad shift in either function (CBMC's
  `--bounds-check --pointer-check --pointer-overflow-check --signed-overflow-check
  --undefined-shift-check`, with `--unwinding-assertions`);
- `PROPS & 1`: both functions equal closed forms of the canonical code (sums over the symbols,
  not the C's loops);
- `PROPS & 2`: for prefix codes, the tables decode every codeword to its symbol as
  `GET_MTF_VAL` does (`decompress.c:88-101`).

`MODE 0` gives the decoder's arguments (lengths 1..20, `minLen`/`maxLen` their extremes,
`decompress.c:339-352`); `MODE 1` gives the functions' whole domain (lengths 0..21, any range).

Run, with CBMC 6.6 (Ubuntu's `cbmc` package; it runs unpacked with `dpkg -x`, without root,
given `LD_LIBRARY_PATH` for its `libminisat`):

    cbmc -I upstream -DALPHA=4 -DMODE=0 -DPROPS=0 bmc/huffman.c upstream/huffman.c \
      --function main --unwind 24 --unwinding-assertions --bounds-check --pointer-check \
      --pointer-overflow-check --signed-overflow-check --undefined-shift-check

`--unwind` must exceed both `ALPHA` and 23 (`BZ_MAX_CODE_LEN`). Cap its memory
(`systemd-run --user --scope -p MemoryMax=12G ...`): many runs at once exhausted a 94 GB
machine.

## Results

One 64-core host, CBMC 6.6.0, `MODE 0`. All runs that finished verified; none found a defect.

| `ALPHA` | `PROPS` | SAT solver | time | peak memory |
|---|---|---|---|---|
| 1 | 0 | CaDiCaL | 4 s | 0.5 GB |
| 2 | 3 | MiniSat | 56 s | 1.2 GB |
| 4 | 0 | MiniSat | 262 s | 1.2 GB |
| 4 | 0 | CaDiCaL | 117 s | 1.9 GB |
| 4 | 0 | CaDiCaL, `--slice-formula` | 141 s | 0.4 GB |
| 4 | 3 | MiniSat | over 300 s (stopped) | 2.1 GB |
| 16 | 0 | MiniSat | over 900 s (stopped) | 3.6 GB |

- The time is the solver's: symbolic execution takes under 2 s, the SAT call the rest. Neither
  half of the undefined-behaviour checks is cheap alone (bounds and pointers 116 s, overflow
  and shifts 142 s, at `ALPHA = 4`): the cost is in the loops over symbolic `minLen..maxLen`
  that feed every index and sum, not in one kind of check.
- From 1 to 4 to 16 symbols the time goes from seconds to minutes to more than a quarter of an
  hour; the C's bound is 258. The closed-form comparison, which asks the solver to prove
  arithmetic identities over symbolic shifts, is slower still.
- Setup was cheap: an hour for the harness, the package unpacked without root, no annotations
  in the C.

## Recommendation

- Not a standard gate for functions whose loops run over data-dependent ranges, as these do:
  the bounds that matter are out of reach, and a bound of 4 symbols proves little the fuzzers do
  not already show. `fuzz/unit/huffman_diff.c` compares the same functions (and
  `BZ2_hbMakeCodeLengths`) with the oracle on any input; 480 000 inputs in 5 minutes found no
  difference.
- It can pay for small kernels with fixed loop bounds and bit arithmetic (a CRC step, a table
  entry, a bit-buffer write), where one run covers every input. Try it there before writing the
  proof, case by case.
- The proofs that the plan's C bridge (WS6) needs for these functions are better done
  deductively, by induction over the loops, which is what Lean does; CBMC's result here is
  not a shortcut to them.

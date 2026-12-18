# Writing a bridge proof

How `fn/BZ2_hbAssignCodes/Proof.lean` is built, as steps to repeat for the next function.
`AGENTS.md` says what each level must state and what a task may touch.

1. **Read the lifted code.** `fn/<f>/Lifted.lean` starts with the function's IR. Each block
   is a definition that takes its phis first, then the values live into it, and returns the
   next `Step`: `pure (.jump (.bbK ...))` or `pure (.ret v)`. `lifted E fuel args` runs from
   the entry block. Read the blocks next to the IR and the C. A struct field is a constant byte
   offset in a `gep`; the C struct is in `upstream/bzlib_private.h`, and the IR's struct type
   at the top of the IR gives the field order.

2. **Fix the memory shape.** Write the memory as a fixed base with the objects the function
   writes replaced:

   ```lean
   mk base cb oc c := base.set! cb { oc with bytes := enc32 c }
   ```

   Prove `mk_cb`, `mk_lb` and `mk_set` once. Then specialise the `Ops` lemmas to the function's
   pointers (`gep_len`, `load_len`, `gep_code`, `store_code`), so the loop proofs rewrite with
   facts that carry no side conditions. The byte views:
   - `enc8 L` is an object holding the bytes `L`, and `enc32 c` one holding the little-endian
     32-bit values `c`;
   - `decode8_enc8` and `decode32_enc32` are their loads;
   - `store32_enc32` is a store into `enc32 c`.

3. **Name the loops in the oracle's terms.** Each IR loop becomes a fold over `List.range'` of
   the oracle's own step (`innerFold` over `assignStep`). Reuse the oracle proofs' step
   functions where they exist: the oracle loops are already decomposed in `Bzip2.Proofs`.

4. **One lemma per loop, head to exit, by induction on the iterations left:**

   ```lean
   ∃ k, ∀ fuel, (Step.run (step E) (fuel + k) (.head …)).run (mk c) =
     (Step.run (step E) fuel (.exit …)).run (mk c')
   ```

   In the step:
   - write `fuel + (k + 4)` as `fuel + k + 1 + 1 + 1 + 1`, one `+ 1` per block the iteration
     passes through, so `run_step_succ` applies once per block;
   - `simp only [run_step_succ, step, bb₁, run_bind, run_pure, <specialised op lemmas>, <BitVec facts>, ↓reduceIte, bb₂, …]`
     steps through the iteration;
   - `rw [ih_k fuel]` finishes.

   The existential `k` lets loop lemmas compose: the outer loop's `k` is the inner one's plus
   its own blocks.

5. **BitVec facts as Nat facts.** State values as `BitVec.ofNat 32 n` with `n < 2 ^ 31`, and
   prove each comparison, extension and overflow check once (`slt_ofNat32`,
   `toInt_signExtend_ofNat32`, `saddOverflow_one`, `ofNat_add_one32`) from `toInt_ofNat32`,
   ending in `omega`. Keep a bound in the loop invariant that keeps every value in range. For
   `vec` here that is `(vec + 2 * a) * 2 ^ s ≤ a * 2 ^ 22`, discharged with `nlinarith`.

6. **Relate to the oracle function.** A fold from the C's starting memory is not yet the
   oracle, which starts from its own initial values. Run the folds from two starting states side
   by side (`inner_sim`, `outer_sim`) to show the result does not depend on what the oracle
   overwrites. Then `assignCodes_eq_loop` and a congruence (`outerFold_congr`: the loops read
   only the first `a` lengths) give the oracle's function.

7. **The stack bound.** Add `fn/<f>/Stack.lean` with `<f>_stack` (`AGENTS.md`, "The stack").
   Add up `Mem.reserve n` for the `alloca E n` operations in `Lifted.lean`. This is the
   function's own frame. **Add the largest callee bound**, or zero if there are no calls,
   to get `X`. The caller's frame stays live throughout each call, and the callees return
   their space before the next call.

   Only a function that makes calls needs an extra hypothesis, and only on `<f>_stack`.
   Write it as `(hc : E.CallsFit [("BZ2_bzlibVersion", 0), ("fprintf", 0), ("exit", 0)])`
   for the assertion handler. List each distinct target once, with a numeral.

   - For `E.call "g"`, read `stack` from `results/g.toml`. Use the bound proved by
     `g_stack`, even if the call is unreachable on the inputs of your correctness proof.
   - For `callExt E "g"`, use zero. Libc allocates no stack objects of the semantics.
   - For `callInd`, use a single `("*", Y)` for every possible target. State the assumption
     about user code in the record. The allocator callbacks currently assume zero.

   Each pair guarantees that with `StackRoom E m Y` the call avoids `Stop.stack` and
   restores the live stack objects on return (`Mem.Same`). Use `Env.CallFits.of_stack` with
   the callee's `_stack` theorem when the environment runs its lifted entry with the same
   stack budget. `tests/StackLink.lean` proves this through `Library.link` for all the calls
   of `sendMTFValues`, including `BZ2_hbMakeCodeLengths` at 5216 bytes.

   Prove blocks without allocations by `stack_neutral` or, for zero-byte calls,
   `stack_neutral_calls hc`. For positive budgets, use `StackWithin.call` with the pair's
   membership proof and a proof that its bound fits the common maximum. Combine blocks
   with `StackWithin.bind` and `StackWithin.stepRun`. For a function that allocates in its
   entry block, prove `StackGrows E own 0` there. Then `StackGrows.bind_within` reserves
   the maximum for the remaining blocks and `StackGrows.of_frame` restores the stack.
   The `length_block` and `send_frame` proofs show the two steps for 96 + 5216 bytes.

   Give each recorded theorem `StackRoom E m X`. In `Example.lean`, run with exactly
   `X` bytes free and show the specified result (including `exit(3)` for the assertion
   handler). For positive `X`, show the same input stops with `Stop.stack` with 16 bytes
   less. The checker compares the list with the lifted calls, checks the library and
   external bounds, and verifies the frame plus maximum against `stack` and the theorems.

8. **Check.** Fill in `results/<f>.toml` (`stack = X` included) and run
   `bridge/check-task.sh <f>`.

Pitfalls met:
- `rw [h]` with `h : ∀ c, …` instantiates it once. Rewrite each occurrence (`rw [h c, h c']`).
- `simp` turns `Array.set!` into `setIfInBounds` before `getElem!_set!` can apply. Rewrite
  with `getElem!_set!` (or `Ops.get!_set!`) first.
- `(0 : BitVec 32)` in the lifted code is not syntactically `BitVec.ofNat 32 0`. Rewrite with
  `zero32` first.
- A `gep`'s result is `.mem b (o + ds.sum)`. State the specialised lemma's result in the form
  the next `load`/`store` lemma expects (`.mem cb ((j : Int) * 4)`), and let `simp` prove it.
- A `store` lemma's memory is `m.set! b { obj with bytes := writeBytes … }`, with the `obj`
  the memory held. With `mk`, `mk_set` folds it back.
- In `Lifted.lean`, a comparison is `Bits.sle x y`, a one-bit value, and the branch is
  `if (← i.branch) then …`. With both operands `Bits.ofBitVec`, the `bits_simp` lemmas make it
  `Bits.ofBool (BitVec.sle x y)` and `Bits.run_branch` the `Bool`; rewrite that to `decide (…)`
  with the `slt_ofNat32`-style facts, then `decide_true`/`decide_false` and `↓reduceIte`.
- Every value in a statement is a `BitVec` that Lean coerces to `Bits.ofBitVec`, so a numeral
  is `(0 : BitVec 32)`, not `0`, and a sum is `(a + 1 : BitVec 32)`: otherwise the instance
  that Lean finds for `Bits` is not the one in the lifted code.
- Memory a function has not written is undefined: a word array it fills in is `Nat → Option Nat`
  (`none` before the store), and a load lemma takes the hypothesis `H j = some v`
  (`BZ2_hbMakeCodeLengths/Mem.lean`: `arr`, `loadH_St`).

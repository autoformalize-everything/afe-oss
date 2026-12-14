# Writing a bridge proof

How `Proofs/HbAssignCodes.lean` is built, as steps to repeat for the next function.

1. **Lift.** Add the function to the lift line in `bridge/verify.sh` and run
   `python3 bridge/tools/lift_llvm.py FILE.c FUNC --module NAME`. If it stops on an
   instruction, extend the lifter and `Semantics.lean` together, and say in the semantics doc
   what the new operation means and when it is UB. Read the generated blocks next to the IR in
   the file's header. Each block takes its phis first, then the values live into it.

2. **Fix the memory shape.** Write the memory as a fixed base with the regions the function
   writes replaced (`mk base cb c := base.set! cb ⟨32, c⟩`). Prove `mk_cb`, `mk_lb` and
   `mk_set` once. Then specialise the `Ops` lemmas to the function's pointers (`gep_len`,
   `load_len`, `gep_code`, `store_code`), so the loop proofs rewrite with facts that carry no
   side conditions about regions.

3. **Name the loops in the oracle's terms.** Each IR loop becomes a fold over `List.range'` of
   the oracle's own step (`innerFold` over `assignStep`). Reuse the oracle proofs' step
   functions where they exist: the oracle loops are already decomposed in `Bzip2.Proofs`.

4. **One lemma per loop, head to exit, by induction on the iterations left:**
   `∃ k, ∀ fuel, (head (fuel + k) …).run (mk c) = (exit fuel …).run (mk c')`. In the step:
   - write `fuel + (k + 4)` as `fuel + k + 1 + 1 + 1 + 1`, one `+ 1` per block the iteration
     passes through, so each block's equation applies;
   - `simp only [block₁, run_bind, <specialised op lemmas>, <BitVec facts>, ↓reduceIte, block₂, …]`
     steps through the iteration;
   - `rw [ih_k fuel]` finishes. The existential `k` lets loop lemmas compose: the outer loop's
     `k` is the inner one's plus its own blocks.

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

7. **Check.** Add the top-level theorems to `bridge/axioms.lean`, and run `sh bridge/verify.sh`.

Pitfalls met:
- `rw [h]` with `h : ∀ c, …` instantiates it once. Rewrite each occurrence (`rw [h c, h c']`).
- `simp` turns `Array.set!` into `setIfInBounds` before `getElem!_set!` can apply. Rewrite
  with `getElem!_set!` first.
- Passing `rfl` for a lemma's width hypothesis fixes the width as `r.bits`, so `rw` then misses
  `gep 8 …`. Give the width explicitly (`run_gep (bits := 8) …`).
- `(0 : BitVec 32)` in the lifted code is not syntactically `BitVec.ofNat 32 0`. Rewrite with
  `zero32` first.

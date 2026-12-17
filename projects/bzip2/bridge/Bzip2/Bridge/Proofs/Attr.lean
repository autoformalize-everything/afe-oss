import Lean

/-!
# The simp set of the bridge's proofs

`bits_simp` collects the lemmas that turn an operation on fully defined values (`Bits.ofBitVec`,
what a proof of a lifted function starts from) into the same operation on `BitVec`s. A proof
steps through a block with `simp only [bits_simp, run_bind, ...]`.
-/

register_simp_attr bits_simp

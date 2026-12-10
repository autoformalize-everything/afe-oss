import Lake
open Lake DSL

/-! `BZ2_hbAssignCodes` proved over its AArch64 machine code with DeepMind's ProofLib.
`vendor/code-verification` is a symlink to a checkout of
https://github.com/google-deepmind/code-verification at the commit in `scripts/rebuild.sh`
(made by that script; not committed). -/

package «bzip2-prooflib» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require prooflib from "vendor/code-verification/arm64-semantics/ProofLib"

@[default_target]
lean_lib Bzip2ProofLib where
  roots := #[`Bzip2ProofLib]

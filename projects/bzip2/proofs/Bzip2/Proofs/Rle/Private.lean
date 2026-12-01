import Lean.Elab.Term

/-!
# Reaching the oracle's private helpers

Some loops of the oracle are `private` definitions (`Symbols.loop` and `Symbols.loop.runLength`
in `Bzip2.Oracle.Decompress.Symbols`, `flushRun` in `Bzip2.Oracle.Compress.Mtf`). A proof about
the public function that calls them has to unfold them. Lean 4.36 has no `open private`, and
`import all` needs the module system, which the oracle's modules do not use; so this module
gives a term that names such a declaration from outside: `oraclePrivate% n` is the private
declaration with the full name `n` of whichever imported module has one, for instance
`oraclePrivate% Bzip2.Oracle.Decompress.Symbols.loop.eq_2`. A name reserved for an equation
lemma (`.eq_1`, `.eq_def`, ...) is generated first, as Lean does for the names it reserves.

It is used inside proofs only: no statement of these proofs mentions a private declaration.
-/

namespace Bzip2.Proofs.Rle.Private

open Lean Elab Term in
/-- `oraclePrivate% n`: the declaration with the full name `n` that an imported module declares
`private` (or the equation lemma `n` of such a declaration). -/
elab "oraclePrivate% " n:ident : term => do
  let env ← getEnv
  let id := n.getId.eraseMacroScopes
  for mod in env.header.moduleNames do
    let name := mkPrivateNameCore mod id
    if env.contains name || isReservedName env name then
      executeReservedNameAction name
      return ← mkConstWithLevelParams name
  throwError "no imported module declares a private {id}"

end Bzip2.Proofs.Rle.Private

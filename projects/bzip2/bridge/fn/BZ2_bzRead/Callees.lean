import fn.myfeof.Spec

/-!
# `BZ2_bzRead`: what it needs of the C library

`Callees E L` has the clauses of the contract for C's stdio (`Bzip2/Bridge/Stdio.lean`) that the
proof uses, and no others: nothing of `fopen`, `fwrite`, `strcmp` and the rest.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract AgreeOn)

/-- What `BZ2_bzRead` needs of the C library: the contract's clauses for its calls of `ferror` and
`fread`, those that `myfeof` needs, and four about the C library's state, which are about no call:
a stream belongs to a library that is ready, the footprint lies in the objects there are and is
apart from the library's own globals, and what is outside it does not matter. -/
structure Callees (E : Env) (L : Lib) : Prop where
  ferror : L.Ferror fun args => callExt E "ferror" args
  fread : L.Fread fun args => callExt E "fread" args
  feof : myfeof.Callees E L
  holds_ready : ∀ {d f F m}, L.Holds d f F m → L.Ready m
  own_lt : ∀ {m b i}, L.Ready m → L.Own m b i → b < m.size
  own_globals : ∀ {m b o}, L.Ready m → ∀ g ∈ Globals.all, E.glob g.name = .mem b o →
    ∀ i, ¬ L.Own m b i
  frame : ∀ {m m'}, L.Ready m → AgreeOn (L.Own m) m m' →
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m'

/-- The contract gives it. -/
theorem Callees.of_contract {E : Env} {L : Lib} (h : Contract E L) : Callees E L :=
  ⟨h.ferror, h.fread, .of_contract h, h.holds_ready, h.own_lt, h.own_globals, h.frame⟩

end Bzip2.Bridge.Fn.BZ2_bzRead

import fn.BZ2_bz__AssertH__fail.Lifted
import fn.BZ2_bzlibVersion.Spec
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Bridge.Lifted.Globals

/-!
# `BZ2_bz__AssertH__fail`, lifted from C, ends the run with `exit(3)`

`Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail.lifted` is `BZ2_bz__AssertH__fail` (`bzlib.c:41-85`) as
`bridge/tools/lift_llvm.py` lifts it from Clang's LLVM IR, in three blocks:
* `bb` loads `stderr`, calls `BZ2_bzlibVersion`, calls `fprintf` on the stream `stderr` holds,
  with the report's format string, `errcode` for its `%d` and the version for its `%s`
  (`bzlib.c:43-54`), and branches on `errcode == 1007` (`bzlib.c:56`);
* `bb4` loads `stderr` again and calls `fprintf` with the note on error 1007 (`bzlib.c:57-81`);
* `bb7` calls `exit(3)` (`bzlib.c:84`), then is `unreachable`.

The function never returns: `exit` does not. So its L1 statement is the one `bridge/AGENTS.md`
gives for it, `= .error (.exit 3)`: the run has no undefined behaviour and ends with the process
exiting with status 3.

* `assertHFail_exits`: for every `errcode`, from a memory where `stderr` holds a stream
  (`StderrHolds`) and that has the property `Io`, under `Callees`, the run with three blocks of
  fuel or more ends in `exit(3)`.
* `assertHFail_safe` (L1): the same, in the form `bridge/AGENTS.md` gives.
* `run_loadPtr_stderr` and `stderr_of_run_loadPtr` describe the first load. Malformed bytes
  yield an invalid pointer. By `assertHFail_stderr_null`, with `stderr` null,
  as the differential test lays out the C library's globals, that load is undefined behaviour.
* `exit_libc`: the track's `exit` (`Libc.ext`) is what `Callees.exit` asks of `exit`.

What is assumed of the callees (`Callees`): `BZ2_bzlibVersion` meets the spec its own task proved
(`fn/BZ2_bzlibVersion/Spec.lean`); each `fprintf` returns an `int`, and if the second is needed,
the first leaves `stderr` holding a stream. The results may be undefined. `exit(3)` ends the run.
`fprintf` is the C library's: the bridge has no model
of it, so it is whatever the `Env` says. `Io` stands for what it needs of the memory (its `FILE`,
its buffers, the strings it reads) and keeps: the theorems hold for every `Io`. The calls are
`callExt`'s, which makes a call whose pointer argument is into a dead object undefined behaviour
(C11 6.2.4p2), so an `Io` that a model of `fprintf` can use says at least that the stream
`stderr` holds may be used (`Usable`). `Example.lean` builds an `Env`, a memory and such an `Io`
that meet every hypothesis.

L1 is this function's highest level: no Oracle function corresponds to it
(`trial/oracle-map.tsv`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail

open Bzip2.Bridge

/-! ## Loading `stderr` -/

/-- The C library's variable `stderr`, a `FILE *` at `glob "stderr"`, holds the pointer `s` in
the memory `m`: it is byte `o` of a live object `b` of `m`, the 8 bytes from `o` lie inside that
object, `o` is a multiple of 8 (the IR loads `stderr` with `align 8`), and those bytes are the 8
fragments of the stored pointer `s`. -/
def StderrHolds (glob : String → Ptr) (m : Mem) (s : Ptr) : Prop :=
  ∃ (b : Nat) (o : Int) (obj : Obj), glob "stderr" = .mem b o ∧ m[b]? = some obj ∧
    obj.live = true ∧ 0 ≤ o ∧ o + 8 ≤ obj.bytes.size ∧ o % 8 = 0 ∧
    readBytes obj.bytes o.toNat 8 = encodePtr s

/-- The eight fragments of a stored pointer hold that pointer. -/
theorem decodePtr_encodePtr (p : Ptr) : decodePtr (encodePtr p) = some p := by
  simp [encodePtr, decodePtr, List.range_succ]

/-- Eight bytes hold a pointer only as its eight fragments, in order. -/
theorem eq_encodePtr_of_decodePtr {bs : List Byte} {q : Ptr} (h : decodePtr bs = some q) :
    bs = encodePtr q := by
  unfold decodePtr at h
  split at h
  · split at h
    · rename_i hp
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hp
      cases h
      rfl
    · cases h
  · cases h

/-- `loadPtr` of the 8 bytes of a stored pointer `q`, inside a live object and aligned: `q`, and
the memory as it was. -/
theorem run_loadPtr_enc {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {q : Ptr}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + 8 ≤ obj.bytes.size)
    (ha : o % align = 0) (hq : readBytes obj.bytes o.toNat 8 = encodePtr q) :
    (loadPtr (.mem b o) align).run m = .ok (q, m) :=
  run_loadPtr h hl h0 hn ha (by rw [hq]; exact decodePtr_encodePtr q)

/-- The code's load of `stderr` (`bzlib.c:43`, and again at `bzlib.c:57`), where `stderr` holds
`s`: `s`, and the memory as it was. -/
theorem run_loadPtr_stderr {glob : String → Ptr} {m : Mem} {s : Ptr} (h : StderrHolds glob m s) :
    (loadPtr (glob "stderr") 8).run m = .ok (s, m) := by
  obtain ⟨b, o, obj, hg, hb, hl, h0, hn, ha, hs⟩ := h
  rw [hg]
  exact run_loadPtr_enc hb hl h0 hn ha hs

/-- An access that has no undefined behaviour is one that `run_access` describes: into a live
object, inside it, aligned; and it leaves the memory as it was. -/
theorem access_eq_ok {p : Ptr} {n align : Nat} {m m' : Mem} {r : Nat × Nat × Obj}
    (h : (access p n align).run m = .ok (r, m')) :
    ∃ b o obj, p = .mem b o ∧ m[b]? = some obj ∧ obj.live = true ∧ 0 ≤ o ∧
      o + n ≤ obj.bytes.size ∧ o % align = 0 ∧ r = (b, o.toNat, obj) ∧ m' = m := by
  unfold access at h
  rcases p with _ | ⟨b, o⟩ | f | _ | _
  · rw [run_ub] at h; cases h
  · rw [run_bind, run_get] at h
    dsimp only at h
    rcases hb : m[b]? with _ | obj
    · rw [hb, run_ub] at h; cases h
    · rw [hb] at h
      dsimp only at h
      split_ifs at h with hl hn ha
      · rw [run_pure] at h
        cases h
        exact ⟨b, o, obj, rfl, hb, hl, hn.1, hn.2, ha, rfl, rfl⟩
      · rw [run_ub] at h; cases h
      · rw [run_ub] at h; cases h
      · rw [run_ub] at h; cases h
  · rw [run_ub] at h; cases h
  · rw [run_ub] at h; cases h
  · rw [run_ub] at h; cases h

/-- The converse of `run_loadPtr_stderr`: a load of `stderr` that has no undefined behaviour reads
a pointer that `stderr` holds, or an invalid one: bytes that are not the eight fragments of one
pointer load as an invalid pointer, which may be copied and not used (stricter than C), so the
`fprintf` that follows is undefined behaviour. So `StderrHolds` asks nothing that the code's
first instruction does not need but that the pointer be valid. -/
theorem stderr_of_run_loadPtr {glob : String → Ptr} {m m' : Mem} {s : Ptr}
    (h : (loadPtr (glob "stderr") 8).run m = .ok (s, m')) :
    StderrHolds glob m s ∨ s = .invalid := by
  unfold loadPtr at h
  rw [run_bind] at h
  rcases ha : (access (glob "stderr") 8 8).run m with e | ⟨⟨b', o', obj'⟩, m1⟩
  · rw [ha] at h; cases h
  · rw [ha] at h
    obtain ⟨b, o, obj, hg, hb, hl, h0, hn, hal, hr, rfl⟩ := access_eq_ok ha
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    dsimp only at h
    rcases hq : decodePtr (readBytes obj'.bytes o.toNat 8) with _ | q
    · right
      rw [hq] at h
      cases h
      rfl
    · left
      rw [hq] at h
      cases h
      exact ⟨_, _, _, hg, hb, hl, h0, by exact_mod_cast hn, hal, eq_encodePtr_of_decodePtr hq⟩

/-! ## What the proof assumes of the callees -/

/-- What the proof assumes of the functions `BZ2_bz__AssertH__fail` calls, in the `Env` `E`, for
the call with `errcode = arg`. `Io` is any property of the memory that the C library's `fprintf`
needs and keeps (its `FILE`, its buffers, the strings it reads); the theorems hold for every
`Io`. -/
structure Callees (E : Env) (Io : Mem → Prop) (arg : BitVec 32) : Prop where
  /-- `BZ2_bzlibVersion` meets the spec its own task proved of its lifted code
  (`fn/BZ2_bzlibVersion/Spec.lean`, `entry_spec`): called with no arguments it returns the address
  of `BZ_VERSION`'s literal, `E.glob "bzlib.c:.str.5"`, and changes no memory. -/
  version : Fn.BZ2_bzlibVersion.Spec E (E.call "BZ2_bzlibVersion")
  /-- The first `fprintf` (`bzlib.c:43-54`): called as the code calls it, on the stream `stderr`
  holds, with the report's format string `bzlib.c:.str`, `errcode` and `BZ_VERSION`'s address,
  from a memory that has `Io` and where `stderr` holds a stream, it returns an `int`, and the
  memory after it must have `Io` and a readable `stderr` only on the path to the second
  call. Neither `fprintf` result needs any defined bits. -/
  fprintf1 : ∀ m s, Io m → StderrHolds E.glob m s → ∃ (v : Bits 32) (m' : Mem),
    (callExt E "fprintf" [.ptr s, .ptr (E.glob "bzlib.c:.str"), .int 32 arg,
      .ptr (E.glob "bzlib.c:.str.5")]).run m = .ok (.int 32 v, m') ∧
    (arg = 1007 → Io m' ∧ ∃ s', StderrHolds E.glob m' s')
  /-- The second `fprintf` (`bzlib.c:57-81`), which the code makes only when `errcode` is 1007:
  called as the code calls it, on the stream `stderr` holds, with the note's format string
  `bzlib.c:.str.1` and nothing else, from a memory that has `Io` and where `stderr` holds a
  stream, it returns an `int`. -/
  fprintf2 : arg = 1007 → ∀ m s, Io m → StderrHolds E.glob m s →
    ∃ (v : Bits 32) (m' : Mem),
    (callExt E "fprintf" [.ptr s, .ptr (E.glob "bzlib.c:.str.1")]).run m = .ok (.int 32 v, m')
  /-- `exit(3)` (`bzlib.c:84`) ends the run with status 3, from any memory, as the track's
  `exit` does (`exit_libc`). -/
  exit : ∀ m, (callExt E "exit" [.int 32 (3 : BitVec 32)]).run m = .error (.exit 3)

/-- The track's `exit` (`Libc.ext`, in `bridge/Bzip2/Bridge/Link.lean`), whatever the rest of the
C library: called with the `int` 3, it ends the run with status 3, from any memory. An `Env` whose
`call "exit"` is `Libc.ext other "exit"` meets `Callees.exit`. -/
theorem exit_libc (E : Env) (other : String → List Val → M Val)
    (hE : E.call "exit" = Libc.ext other "exit") (m : Mem) :
    (callExt E "exit" [.int 32 (3 : BitVec 32)]).run m = .error (.exit 3) := by
  rw [run_callExt (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; rfl), hE]
  rfl

/-! ## The run -/

/-- Block `bb7`: `exit(3)` ends the run. -/
theorem run_bb7 {E : Env} {Io : Mem → Prop} {arg : BitVec 32} (hc : Callees E Io arg) (m : Mem)
    (fuel : Nat) : (Step.run (step E) (fuel + 1) .bb7).run m = .error (.exit 3) := by
  rw [run_step_succ]
  simp only [step, bb7, run_bind, hc.exit m]

/-- **The run ends with `exit(3)`.** For every `errcode` `arg`, in an `Env` whose callees meet
`Callees`, from a memory `m` that has `Io` and in which `stderr` holds a stream `s`, with three
blocks of fuel or more: no undefined behaviour, and the run stops with the process exiting with
status 3. With `errcode = 1007` it passes through `bb`, `bb4` and `bb7`; otherwise through `bb`
and `bb7`. -/
theorem assertHFail_exits (E : Env) (Io : Mem → Prop) (arg : BitVec 32) (hc : Callees E Io arg)
    (m : Mem) (s : Ptr) (hio : Io m) (hs : StderrHolds E.glob m s) (hroom : StackRoom E m 0)
    (fuel : Nat) : (lifted E (fuel + 3) arg).run m = .error (.exit 3) := by
  obtain ⟨r, m0, hr, hr0, hm0⟩ := hc.version [] m hroom rfl
  rw [hr0, hm0] at hr
  obtain ⟨v, m1, h1, next⟩ := hc.fprintf1 m s hio hs
  unfold lifted
  rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega, run_step_succ]
  simp only [step, bb, run_bind, run_loadPtr_stderr hs, hr, Val.asPtr, run_pure, h1, Val.asInt,
    ↓reduceDIte, bits_simp, Bits.run_branch]
  by_cases harg : arg = 1007
  · obtain ⟨hio1, s1, hs1⟩ := next harg
    obtain ⟨v2, m2, h2⟩ := hc.fprintf2 harg m1 s1 hio1 hs1
    subst harg
    simp only [beq_self_eq_true, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [step, bb4, run_bind, run_loadPtr_stderr hs1, h2, Val.asInt, ↓reduceDIte, run_pure,
      bits_simp]
    exact run_bb7 hc m2 fuel
  · have hne : (arg == 1007) = false := by simpa using harg
    simp only [hne, Bool.false_eq_true, ↓reduceIte, run_pure]
    exact run_bb7 hc m1 (fuel + 1)

/-- **L1, safe**, in the form `bridge/AGENTS.md` gives for this function: under the hypotheses of
`assertHFail_exits`, there is a fuel `k` (3 blocks) from which on the run ends with `exit(3)`, with
no undefined behaviour. -/
theorem assertHFail_safe (E : Env) (Io : Mem → Prop) (arg : BitVec 32) (hc : Callees E Io arg)
    (m : Mem) (s : Ptr) (hio : Io m) (hs : StderrHolds E.glob m s) (hroom : StackRoom E m 0) :
    ∃ k, ∀ fuel, (lifted E (fuel + k) arg).run m = .error (.exit 3) :=
  ⟨3, assertHFail_exits E Io arg hc m s hio hs hroom⟩

/-! ## Without `stderr` -/

/-- In the library's layout of the globals (`globalAddr Globals.all ext`, as the differential
test lays them out), `stderr` is none of libbz2's globals: it is wherever `ext` puts the C
library's. -/
theorem globalAddr_stderr (ext : String → Ptr) :
    globalAddr Globals.all ext "stderr" = ext "stderr" := rfl

/-- **The `stderr` hypothesis is needed.** If `E.glob "stderr"` is null, as in the differential
test, whose `ext` makes every C library global null (`bridge/tests/RunLibrary.lean`), the run
is undefined behaviour at its first instruction, the load of `stderr`, whatever the callees and
the memory. -/
theorem assertHFail_stderr_null (E : Env) (arg : BitVec 32) (m : Mem) (_hroom : StackRoom E m 0)
    (fuel : Nat) (h : E.glob "stderr" = .null) :
    (lifted E (fuel + 1) arg).run m = .error (.ub "access through the null pointer") := by
  unfold lifted
  rw [run_step_succ]
  simp only [step, bb, run_bind, loadPtr, access, h]
  rfl

end Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail

import fn.flush_RL.Spec
import fn.add_pair_to_block.Example

/-!
# `flush_RL` on both branches, with no stack at all

* **No run pending.** An `EState` holding the Oracle's initial `rl` (`state_in_ch = 256`, an
  empty block, the initial CRC, no flag set). `hyps` proves `Hyps` for it, so the theorems'
  hypotheses can be met; the run calls `init_RL` only and leaves `after` for `S.flushRL`.
* **A run pending.** `add_pair_to_block`'s own example (`fn/add_pair_to_block/Example.lean`): a run
  of three `'A'`s, an empty block of 16 bytes and the library's `BZ2_crc32Table`. The run calls
  `add_pair_to_block` and then `init_RL`, and leaves `after` for `S.flushRL`: the three bytes in
  the block, `nblock = 3`, `inUse[65]` set, and `state_in_ch = 256`, `state_in_len = 0`.

Both run with `E.stack = 0`: the stack bound of 0 bytes is reached with nothing to spare.
-/

namespace Bzip2.Bridge.Fn.flush_RL.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.flush_RL
open Bzip2.Oracle

/-! ## No run pending -/

/-- The Oracle state: just initialised, no run pending (`rl = {}`). -/
def S0 : Stream.Compress.State := { level := 9, workFactor := 30 }

/-- The `EState`'s bytes up to `blockCRC`: all 0 but `state_in_ch` (256) and `blockCRC` (the
CRC's initial value). -/
def obj : Obj where
  bytes := writeBytes (writeBytes (Array.replicate 652 (.val 0)) 92 (encode 32 (256 : BitVec 32)))
    648 (encode 32 Crc.init.toBitVec)
  kind := .heap

def mem : Mem := #[obj]

def base : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- `init_RL` is the lifted one; `flush_RL` must not call `add_pair_to_block` here. -/
def env : Env := { base with call := fun f args =>
  if f = "init_RL" then Fn.init_RL.entry base 1 args else ub "unexpected call" }

set_option maxRecDepth 100000

theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := ⟨by decide, rfl⟩

/-- The hypotheses of `flush_RL_refines` hold (the block pointer plays no part here). -/
theorem hyps : Hyps env.glob mem 0 0 0 0 obj obj S0 where
  init := ⟨rfl, rfl, rfl, by decide, by decide⟩
  pending c h := nomatch h
  empty _ := ⟨by decide, by decide, by decide, by decide, by decide⟩

-- The run leaves what the theorem says, with no stack at all.
#guard (lifted env 3 (.mem 0 0)).run mem ==
  .ok ((), after mem 0 0 0 0 S0.rl.block.size S0.flushRL.rl)
#guard (lifted env 3 (.mem 0 0)).run mem == .ok ((), Fn.init_RL.after mem 0 0 obj)

/-! ## A run pending -/

namespace P
open Fn.add_pair_to_block.Example

/-- The Oracle state: `add_pair_to_block`'s example state as `rl`. -/
def S1 : Stream.Compress.State := { level := 9, workFactor := 30, rl := S }

/-- The two callees are the lifted ones, with the library's globals and no stack. -/
def callees : Env := { Fn.add_pair_to_block.Example.env with stack := 0 }

def penv : Env := { callees with call := fun f args =>
  (if f = "add_pair_to_block" then Fn.add_pair_to_block.entry callees 1000 args
    else if f = "init_RL" then Fn.init_RL.entry callees 1 args
    else ub "unexpected call") }

def result : Except Stop (Unit × Mem) :=
  (lifted penv 3 (.mem sb 0)).run Fn.add_pair_to_block.Example.mem

-- The run leaves what the theorem says: the block holds `AAA`, `nblock = 3`, `inUse[65]` is
-- set, `state_in_ch = 256` and `state_in_len = 0`.
#guard result ==
  .ok ((), after Fn.add_pair_to_block.Example.mem sb 0 bk 0 S1.rl.block.size S1.flushRL.rl)
#guard (match result with
  | .ok (_, m) => readBytes (m[sb]!).bytes 92 8 == encode 32 (256 : BitVec 32) ++ encode 32 0 &&
      readBytes (m[sb]!).bytes 108 4 == encode 32 3 && (m[sb]!).bytes[128 + 65]! == .val 1 &&
      (m[bk]!).bytes.toList.take 4 == [.val 65, .val 65, .val 65, .val 0]
  | .error _ => false)

end P

end Bzip2.Bridge.Fn.flush_RL.Example

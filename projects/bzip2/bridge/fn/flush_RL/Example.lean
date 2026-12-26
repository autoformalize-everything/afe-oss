import fn.flush_RL.Proof

/-! An empty pending run at a live EState, with exactly zero stack bytes free. -/
namespace Bzip2.Bridge.Fn.flush_RL.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.flush_RL

def obj : Obj where
  bytes := writeBytes (Array.replicate 100 (.val 0)) 92 (encode 32 (256 : BitVec 32))
  kind := .heap

def mem : Mem := #[obj]

def base : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

def env : Env := { base with call := fun f args =>
  if f = "init_RL" then Fn.init_RL.entry base 1 args else ub "unexpected call" }

theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := ⟨by decide, rfl⟩

def hyps : Hyps env mem 0 0 obj where
  init := ⟨rfl, rfl, rfl, by decide, by decide⟩
  ch := 256
  ch_bytes := by decide
  pending := by
    intro h
    have hf : (256 : BitVec 32).ult (256 : BitVec 32) = false := by decide
    rw [hf] at h
    cases h

def result : Except Stop (Unit × Mem) := (lifted env 2 (.mem 0 0)).run mem

#guard result == .ok ((), Fn.init_RL.after mem 0 0 obj)

end Bzip2.Bridge.Fn.flush_RL.Example

import fn.fallbackSort.Lifted
import fn.fallbackQSort3.Mem
import Bzip2.Bridge.Proofs.Stack

/-!
# `fallbackSort`: the memory of a run

The entry block allocates `ftab` (`Int32 ftab[257]`, `alloca E 1028`) and `ftabCopy`
(`Int32 ftabCopy[256]`, `alloca E 1024`) (`blocksort.c:218-219`). While the function runs, the
memory is the caller's `m` with these two stack arrays pushed (`fs E m F C`), each modelled as a
word function `Nat → Option Nat` (`some v`: stored; `none`: four undefined bytes), with the
lemmas of `fn/fallbackQSort3/Mem.lean` (`arr`, `run_gep_arr`, `run_load_arr`, `run_store_arr`).
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr upd arr_size alloca_arr run_gep_arr run_load_arr run_store_arr
  ofFn_get!)

/-- The address the stack placement gives `ftab`: the first stack object, placed in `m`. -/
abbrev aF (E : Env) (m : Mem) : Nat := E.stackPlace m 1028

/-- The address of `ftabCopy`: placed in `m` with a fresh `ftab` pushed. -/
abbrev aC (E : Env) (m : Mem) : Nat :=
  E.stackPlace (m.push (arr (aF E m) 257 fun _ => none)) 1024

/-- The memory while the function runs: the caller's `m`, then `ftab` holding `F` and `ftabCopy`
holding `C`. -/
def fs (E : Env) (m : Mem) (F C : Nat → Option Nat) : Mem :=
  (m.push (arr (aF E m) 257 F)).push (arr (aC E m) 256 C)

theorem fs_size (E : Env) (m : Mem) (F C : Nat → Option Nat) :
    (fs E m F C).size = m.size + 2 := by
  simp [fs]

theorem fs_F (E : Env) (m : Mem) (F C : Nat → Option Nat) :
    (fs E m F C)[m.size]? = some (arr (aF E m) 257 F) := by
  rw [fs, Array.getElem?_push, ite_neg (by simp), Array.getElem?_push_size]

theorem fs_C (E : Env) (m : Mem) (F C : Nat → Option Nat) :
    (fs E m F C)[m.size + 1]? = some (arr (aC E m) 256 C) := by
  rw [fs, show m.size + 1 = (m.push (arr (aF E m) 257 F)).size by simp,
    Array.getElem?_push_size]

/-- The caller's objects are as they were. -/
theorem fs_old (E : Env) (m : Mem) (F C : Nat → Option Nat) (k : Nat) (hk : k < m.size) :
    (fs E m F C)[k]? = m[k]? := by
  rw [fs, Array.getElem?_push, ite_neg (by simp; omega), Array.getElem?_push,
    ite_neg (by omega)]

theorem fs_set_F (E : Env) (m : Mem) (F F' C : Nat → Option Nat) :
    (fs E m F C).set! m.size (arr (aF E m) 257 F') = fs E m F' C := by
  apply Array.ext_getElem?
  intro i
  simp only [fs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_push,
    Array.size_push]
  by_cases e : m.size = i
  · subst e; simp
  · have e' : i ≠ m.size := fun h => e h.symm
    simp only [↓reduceIte, e', e]

theorem fs_set_C (E : Env) (m : Mem) (F C C' : Nat → Option Nat) :
    (fs E m F C).set! (m.size + 1) (arr (aC E m) 256 C') = fs E m F C' := by
  apply Array.ext_getElem?
  intro i
  simp only [fs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_push,
    Array.size_push]
  by_cases e : m.size + 1 = i
  · subst e; simp
  · have e' : i ≠ m.size + 1 := fun h => e h.symm
    simp only [↓reduceIte, e', e]

/-- An array only holds its first `n` words. -/
theorem arr_congr (a n : Nat) (f g : Nat → Option Nat) (h : ∀ j < n, f j = g j) :
    arr a n f = arr a n g := by
  unfold arr
  congr 2
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_ofFn]
  exact h i (by simpa using h1)

theorem arr_congr_fs {E : Env} {m : Mem} (F F' C : Nat → Option Nat) (h : ∀ j < 257, F j = F' j) :
    fs E m F C = fs E m F' C := by
  unfold fs; rw [arr_congr _ _ F F' h]

theorem arr_congr_fs_C {E : Env} {m : Mem} (F C C' : Nat → Option Nat) (h : ∀ j < 256, C j = C' j) :
    fs E m F C = fs E m F C' := by
  unfold fs; rw [arr_congr _ _ C C' h]

/-- **The entry block** (`blocksort.c:211-229`) with `verb < 4`: the two `alloca`s of `ftab` and
`ftabCopy`, no progress message (`blocksort.c:228-229`), and the jump to `bb30`. -/
theorem run_bb (E : Env) (m : Mem) (fp ep hp : Ptr) (nb v : BitVec 32)
    (hs : StackRoom E m 2912) (hv : v.toInt < 4) :
    (bb E fp ep hp nb v).run m =
      .ok (.jump (.bb30 fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep),
        fs E m (fun _ => none) (fun _ => none)) := by
  have h1 : Mem.stackUse m + Mem.reserve 1028 ≤ E.stack := by
    unfold StackRoom at hs; simp [Mem.reserve]; omega
  have h2 : Mem.stackUse (m.push (arr (aF E m) 257 fun _ => none)) + Mem.reserve 1024 ≤
      E.stack := by
    rw [Mem.stackUse_push_stack _ _ rfl rfl, arr_size]
    unfold StackRoom at hs; simp [Mem.reserve]; omega
  have c : BitVec.sle (4 : BitVec 32) v = false := by
    rw [BitVec.sle]; simp only [decide_eq_false_iff_not]
    rw [show (4 : BitVec 32).toInt = 4 from rfl]; omega
  unfold bb
  rw [run_bind, run_alloca E 1028 m h1, show (1028 : Nat) = 4 * 257 from rfl, alloca_arr]
  dsimp only
  rw [run_bind, run_alloca E 1024 _ h2, show (1024 : Nat) = 4 * 256 from rfl, alloca_arr]
  simp only [run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure,
    Array.size_push]
  rfl

end Bzip2.Bridge.Fn.fallbackSort

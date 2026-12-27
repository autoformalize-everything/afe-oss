import fn.fallbackSort.Bits
import fn.fallbackSort.Phase1
import fn.fallbackQSort3.Spec

/-!
# `fallbackSort`: the memory after the radix sort

From `bb94` on (`blocksort.c:243-328`) the run writes the caller's three arrays and `ftabCopy`,
and each call of `fallbackQSort3` leaves two dead stack objects behind. So the memory is described
by what it holds: `St` says that `M` is the caller's `m` with the bytes of `fmap`, `eclass` and
`bhtab` replaced by `fb`, `eb` and `hb`, with `ftab = F` and `ftabCopy = C` live on the stack, no
other object of `m` changed, every object after those two dead, and no more of the stack in use.

`Reach E B l M l' M'`: at most `B` blocks lead from `l` in `M` to `l'` in `M'`.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr upd arr_size run_gep_arr run_load_arr run_store_arr toInt_ofNat32
  toInt_signExtend_ofNat32)
open fallbackSimpleSort (fm Win Out Hyps writeBytes_size readBytes_writeBytes_four
  readBytes_four_ne decode_encode32 lt_size_of_get?)

/-! ## Runs of blocks -/

/-- From label `l` in memory `M`, at most `B` blocks lead to `l'` in `M'`. -/
def Reach (E : Env) (B : Nat) (l : Label) (M : Mem) (l' : Label) (M' : Mem) : Prop :=
  ∃ k ≤ B, ∀ fuel, (Step.run (step E) (fuel + k) l).run M = (Step.run (step E) fuel l').run M'

theorem Reach.refl (E : Env) (l : Label) (M : Mem) : Reach E 0 l M l M :=
  ⟨0, le_refl _, fun _ => rfl⟩

theorem Reach.trans {E : Env} {B B' : Nat} {l l' l'' : Label} {M M' M'' : Mem}
    (h : Reach E B l M l' M') (h' : Reach E B' l' M' l'' M'') : Reach E (B + B') l M l'' M'' := by
  obtain ⟨k, hk, hr⟩ := h
  obtain ⟨k', hk', hr'⟩ := h'
  exact ⟨k' + k, by omega, fun fuel => by rw [← Nat.add_assoc, hr, hr']⟩

theorem Reach.mono {E : Env} {B B' : Nat} {l l' : Label} {M M' : Mem}
    (h : Reach E B l M l' M') (hB : B ≤ B') : Reach E B' l M l' M' := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, by omega, hr⟩

theorem Reach.one {E : Env} {l l' : Label} {M M' : Mem}
    (h : (step E l).run M = .ok (.jump l', M')) : Reach E 1 l M l' M' :=
  ⟨1, le_refl _, fun fuel => by rw [run_step_succ, h]⟩

/-- One block, then the rest. -/
theorem Reach.head {E : Env} {B : Nat} {l l' l'' : Label} {M M' M'' : Mem}
    (h : (step E l).run M = .ok (.jump l', M')) (h' : Reach E B l' M' l'' M'') :
    Reach E (B + 1) l M l'' M'' := by
  have := (Reach.one h).trans h'
  rwa [Nat.add_comm] at this

/-! ## The arguments -/

/-- What `fallbackSort` is called with: `fmap`, `eclass` and `bhtab` are the starts of three
different live, writable objects `of`, `oe`, `oh` of `m`. `fmap` and `eclass` have room for
`N = nblock` words, and `bhtab` for the bits `0 .. nblock + 63` that `blocksort.c:244-257` sets
and clears. -/
structure Args (m : Mem) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) : Prop where
  f_obj : m[bf]? = some of
  f_live : of.live = true
  f_writable : of.writable = true
  f_size : 4 * N ≤ of.bytes.size
  e_obj : m[be]? = some oe
  e_live : oe.live = true
  e_writable : oe.writable = true
  e_size : 4 * N ≤ oe.bytes.size
  h_obj : m[bh]? = some oh
  h_live : oh.live = true
  h_writable : oh.writable = true
  h_size : 4 * ((N + 63) / 32 + 1) ≤ oh.bytes.size
  ne_ef : be ≠ bf
  ne_hf : bh ≠ bf
  ne_he : bh ≠ be
  N_lt : N < 2 ^ 30

/-- The memory `M` of the run from `bb94` on. -/
structure St (E : Env) (m : Mem) (bf be bh : Nat) (of oe oh : Obj) (M : Mem)
    (fb eb hb : Array Byte) (F C : Nat → Option Nat) : Prop where
  size : m.size + 2 ≤ M.size
  f : M[bf]? = some { of with bytes := fb }
  e : M[be]? = some { oe with bytes := eb }
  h : M[bh]? = some { oh with bytes := hb }
  fs : fb.size = of.bytes.size
  es : eb.size = oe.bytes.size
  hs : hb.size = oh.bytes.size
  tab : M[m.size]? = some (arr (aF E m) 257 F)
  copy : M[m.size + 1]? = some (arr (aC E m) 256 C)
  old : ∀ k < m.size, k ≠ bf → k ≠ be → k ≠ bh → M[k]? = m[k]?
  use : Mem.stackUse M = Mem.stackUse m + 2080
  /-- `bhtab` has no byte of a stored pointer where it had none. -/
  clean : ∀ x : Nat, (oh.bytes[x]!).bits ≠ none → (hb[x]!).bits ≠ none
  /-- What is after `ftab` and `ftabCopy`, the stack arrays of the calls that have returned, is
  dead. -/
  dead : ∀ (b : Nat) (o : Obj), m.size + 2 ≤ b → M[b]? = some o → o.live = false

theorem get?_set! {M : Mem} {b : Nat} (o : Obj) (k : Nat) (hb : b < M.size) :
    (M.set! b o)[k]? = if k = b then some o else M[k]? := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : b = k
  · subst e; simp [hb]
  · simp [e, Ne.symm e]

/-- A store to an object below `n` leaves dead what was dead from `n` on. -/
theorem dead_set! {M : Mem} {n i : Nat} {o' : Obj}
    (h : ∀ (b : Nat) (o : Obj), n ≤ b → M[b]? = some o → o.live = false) (hi : i < n) :
    ∀ (b : Nat) (o : Obj), n ≤ b → (M.set! i o')[b]? = some o → o.live = false := by
  intro b o hb e
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (by omega)] at e
  exact h b o hb e

/-- If every object from `n` on is a stack object or dead already, `killStack n` leaves all of them
dead. -/
theorem killStack_dead (n : Nat) (M : Mem)
    (h : ∀ (b : Nat) (o : Obj), n ≤ b → M[b]? = some o → o.kind = .stack ∨ o.live = false) :
    ∀ (b : Nat) (o : Obj), n ≤ b → (killStack n M)[b]? = some o → o.live = false := by
  intro b o hb e
  unfold killStack at e
  rw [Array.getElem?_mapIdx, Option.map_eq_some_iff] at e
  obtain ⟨o0, h0, rfl⟩ := e
  split
  · rfl
  · rename_i hc
    exact (h b o0 hb h0).resolve_left fun hk => hc ⟨hb, hk⟩

/-- New bytes for an object leave the stack as it was. -/
theorem stackUse_set! {M : Mem} {b : Nat} {o o' : Obj} (h : M[b]? = some o)
    (hl : o'.live = o.live) (hk : o'.kind = o.kind) (hs : o'.bytes.size = o.bytes.size) :
    Mem.stackUse (M.set! b o') = Mem.stackUse M := by
  apply Mem.stackUse_congr
  intro k
  unfold Mem.stackSize
  rw [get?_set! o' k (lt_size_of_get? h)]
  by_cases e : k = b
  · subst e; simp [h, hl, hk, hs]
  · simp [e]

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {M : Mem} {N : Nat}
  {fb eb hb : Array Byte} {F C : Nat → Option Nat}

theorem Args.lt_f (A : Args m bf be bh of oe oh N) : bf < m.size := lt_size_of_get? A.f_obj
theorem Args.lt_e (A : Args m bf be bh of oe oh N) : be < m.size := lt_size_of_get? A.e_obj
theorem Args.lt_h (A : Args m bf be bh of oe oh N) : bh < m.size := lt_size_of_get? A.h_obj

/-- A store to `fmap`. -/
theorem St.set_f (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {fb' : Array Byte} (hs : fb'.size = fb.size) :
    St E m bf be bh of oe oh (M.set! bf { of with bytes := fb' }) fb' eb hb F C := by
  have hlt : bf < M.size := lt_size_of_get? S.f
  have := A.lt_f; have := A.lt_e; have := A.lt_h; have := A.ne_ef; have := A.ne_hf
  refine ⟨by simpa using S.size, ?_, ?_, ?_, hs.trans S.fs, S.es, S.hs, ?_, ?_, ?_, ?_, S.clean,
    dead_set! S.dead (by omega)⟩
  · rw [get?_set! _ _ hlt, ite_pos rfl]
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.e
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.h
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.tab
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.copy
  · intro k hk h1 h2 h3
    rw [get?_set! _ _ hlt, ite_neg h1]; exact S.old k hk h1 h2 h3
  · exact (stackUse_set! (o' := { of with bytes := fb' }) S.f rfl rfl hs).trans S.use

/-- A store to `eclass`. -/
theorem St.set_e (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {eb' : Array Byte} (hs : eb'.size = eb.size) :
    St E m bf be bh of oe oh (M.set! be { oe with bytes := eb' }) fb eb' hb F C := by
  have hlt : be < M.size := lt_size_of_get? S.e
  have := A.lt_f; have := A.lt_e; have := A.lt_h; have := A.ne_ef; have := A.ne_he
  refine ⟨by simpa using S.size, ?_, ?_, ?_, S.fs, hs.trans S.es, S.hs, ?_, ?_, ?_, ?_, S.clean,
    dead_set! S.dead (by omega)⟩
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.f
  · rw [get?_set! _ _ hlt, ite_pos rfl]
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.h
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.tab
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.copy
  · intro k hk h1 h2 h3
    rw [get?_set! _ _ hlt, ite_neg h2]; exact S.old k hk h1 h2 h3
  · exact (stackUse_set! (o' := { oe with bytes := eb' }) S.e rfl rfl hs).trans S.use

/-- A stored integer leaves no byte of a pointer. -/
theorem writeBytes_clean (hb : Array Byte) (o : Nat) (a : Bits 32) (ht : a.tag = .none) (x : Nat)
    (hx : (hb[x]!).bits ≠ none) : ((writeBytes hb o a.bytes)[x]!).bits ≠ none := by
  by_cases h : x < hb.size
  · rw [fallbackSimpleSort.writeBytes_get! _ _ _ _ h, bytes_length]
    split
    · rename_i hr
      have hk : x - o < 4 := by omega
      rw [bytes_none a ht]
      generalize x - o = k at hk
      interval_cases k <;> simp [Byte.of_bits]
    · exact hx
  · rw [getElem!_neg (writeBytes hb o a.bytes) x (by rw [writeBytes_size]; exact h)]
    rw [getElem!_neg hb x h] at hx
    exact hx

/-- A store to `bhtab`. -/
theorem St.set_h (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {hb' : Array Byte} (hs : hb'.size = hb.size)
    (hc : ∀ x : Nat, (hb[x]!).bits ≠ none → (hb'[x]!).bits ≠ none) :
    St E m bf be bh of oe oh (M.set! bh { oh with bytes := hb' }) fb eb hb' F C := by
  have hlt : bh < M.size := lt_size_of_get? S.h
  have := A.lt_f; have := A.lt_e; have := A.lt_h; have := A.ne_hf; have := A.ne_he
  refine ⟨by simpa using S.size, ?_, ?_, ?_, S.fs, S.es, hs.trans S.hs, ?_, ?_, ?_, ?_,
    fun x hx => hc x (S.clean x hx), dead_set! S.dead (by omega)⟩
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.f
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.e
  · rw [get?_set! _ _ hlt, ite_pos rfl]
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.tab
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.copy
  · intro k hk h1 h2 h3
    rw [get?_set! _ _ hlt, ite_neg h3]; exact S.old k hk h1 h2 h3
  · exact (stackUse_set! (o' := { oh with bytes := hb' }) S.h rfl rfl hs).trans S.use

/-- A store to `ftabCopy`. -/
theorem St.set_C (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (C' : Nat → Option Nat) :
    St E m bf be bh of oe oh (M.set! (m.size + 1) (arr (aC E m) 256 C')) fb eb hb F C' := by
  have hlt : m.size + 1 < M.size := lt_size_of_get? S.copy
  have := A.lt_f; have := A.lt_e; have := A.lt_h
  refine ⟨by simpa using S.size, ?_, ?_, ?_, S.fs, S.es, S.hs, ?_, ?_, ?_, ?_, S.clean,
    dead_set! S.dead (by omega)⟩
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.f
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.e
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.h
  · rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.tab
  · rw [get?_set! _ _ hlt, ite_pos rfl]
  · intro k hk h1 h2 h3
    rw [get?_set! _ _ hlt, ite_neg (by omega)]; exact S.old k hk h1 h2 h3
  · exact (stackUse_set! (o' := arr (aC E m) 256 C') S.copy rfl rfl
      ((arr_size _ _ _).trans (arr_size _ _ _).symm)).trans S.use

/-! ## The operations -/

/-- The words `0 .. N - 1` of `bs` are the defined values `g`. -/
def Words (bs : Array Byte) (N : Nat) (g : Nat → Nat) : Prop :=
  ∀ j < N, readBytes bs (4 * j) 4 = encode 32 (BitVec.ofNat 32 (g j))

theorem Words.store {bs : Array Byte} {g : Nat → Nat} (h : Words bs N g) (hs : 4 * N ≤ bs.size)
    (j v : Nat) : Words (writeBytes bs (4 * j) (encode 32 (BitVec.ofNat 32 v))) N
      (fun x => if x = j then v else g x) := by
  intro x hx
  show _ = encode 32 (BitVec.ofNat 32 (if x = j then v else g x))
  by_cases e : x = j
  · subst e
    rw [readBytes_writeBytes_four _ _ _ (by omega), ite_pos rfl]
  · rw [readBytes_four_ne _ _ _ _ (by omega) (by omega), ite_neg e]; exact h x hx

/-- `&fmap[j]`. -/
theorem St.gep_f (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (j : Nat) (hj : j < N) :
    (gep (.mem bf 0) [(j : Int) * 4]).run M = .ok (.mem bf ((j : Int) * 4), M) := by
  have := A.f_size; have := S.fs
  rw [run_gep S.f A.f_live (by simp [inbounds]; omega)]; simp

/-- `&eclass[j]`. -/
theorem St.gep_e (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (j : Nat) (hj : j < N) :
    (gep (.mem be 0) [(j : Int) * 4]).run M = .ok (.mem be ((j : Int) * 4), M) := by
  have := A.e_size; have := S.es
  rw [run_gep S.e A.e_live (by simp [inbounds]; omega)]; simp

/-- `fmap[j]`. -/
theorem St.load_f (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {j : Nat} (hj : j < N) {v : BitVec 32} (hv : readBytes fb (4 * j) 4 = encode 32 v) :
    (load 32 (.mem bf ((j : Int) * 4)) 4).run M = .ok (Bits.ofBitVec v, M) := by
  have := A.f_size; have := S.fs
  apply run_load S.f A.f_live (by omega) (by simp; omega) (by omega)
  rw [show ((j : Int) * 4).toNat = 4 * j by omega, show 32 / 8 = 4 by rfl, hv, decode_encode32]

/-- `eclass[j]`. -/
theorem St.load_e (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {j : Nat} (hj : j < N) {v : BitVec 32} (hv : readBytes eb (4 * j) 4 = encode 32 v) :
    (load 32 (.mem be ((j : Int) * 4)) 4).run M = .ok (Bits.ofBitVec v, M) := by
  have := A.e_size; have := S.es
  apply run_load S.e A.e_live (by omega) (by simp; omega) (by omega)
  rw [show ((j : Int) * 4).toNat = 4 * j by omega, show 32 / 8 = 4 by rfl, hv, decode_encode32]

/-- `eclass[j] = v`. -/
theorem St.store_e (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {j : Nat} (hj : j < N) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem be ((j : Int) * 4)) 4).run M =
      .ok ((), M.set! be { oe with bytes := writeBytes eb (4 * j) (encode 32 v) }) := by
  have := A.e_size; have := S.es
  rw [run_store S.e A.e_live A.e_writable (by omega) (by simp; omega) (by omega)]
  rw [show ((j : Int) * 4).toNat = 4 * j by omega]

/-- `&bhtab[w]`. -/
theorem St.gep_h (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (w : Nat) (hw : w < (N + 63) / 32 + 1) :
    (gep (.mem bh 0) [(w : Int) * 4]).run M = .ok (.mem bh ((w : Int) * 4), M) := by
  have := A.h_size; have := S.hs
  rw [run_gep S.h A.h_live (by simp [inbounds]; omega)]; simp

/-- `bhtab[w]`: a word whose bits are `T`'s. -/
theorem St.load_h (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {T : Nat → Option Bool} (hT : Marks hb ((N + 63) / 32 + 1) T)
    (w : Nat) (hw : w < (N + 63) / 32 + 1) :
    ∃ a : Bits 32, (load 32 (.mem bh ((w : Int) * 4)) 4).run M = .ok (a, M) ∧
      ∀ j < 32, tb a j = T (32 * w + j) := by
  have := A.h_size; have := S.hs
  obtain ⟨a, ha, hb'⟩ := hT w hw
  refine ⟨a, run_load_bits (o := 4 * w) (b := bh) (obj := { oh with bytes := hb }) ?_ ha, hb'⟩
  rw [run_access S.h A.h_live (by omega) (by simp; omega) (by omega)]
  rw [show ((w : Int) * 4).toNat = 4 * w by omega]

/-- `bhtab[w] = a`, with `a`'s mask. -/
theorem St.store_h (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (w : Nat) (hw : w < (N + 63) / 32 + 1) (a : Bits 32) :
    (store a (.mem bh ((w : Int) * 4)) 4).run M =
      .ok ((), M.set! bh { oh with bytes := writeBytes hb (4 * w) a.bytes }) := by
  have := A.h_size; have := S.hs
  rw [run_store_bits, run_storeBytes S.h A.h_live A.h_writable (by omega)
    (by rw [bytes_length]; simp; omega) (by omega)]
  rw [show ((w : Int) * 4).toNat = 4 * w by omega]

/-- **`ISSET_BH(k)`** for a defined bit: the word, and the test of its bit. -/
theorem St.isset (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {T : Nat → Option Bool} (hT : Marks hb ((N + 63) / 32 + 1) T) {k : Nat} (hk : k < N + 64)
    {v : Bool} (hv : T k = some v) :
    ∃ a : Bits 32, (load 32 (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M = .ok (a, M) ∧
      Bits.ne (a &&& Bits.ofBitVec (bitw (k % 32))) (Bits.ofBitVec 0) = Bits.ofBool v := by
  obtain ⟨a, h1, h2⟩ := S.load_h A hT (k / 32) (by omega)
  refine ⟨a, h1, bit_test a _ (by omega) v ?_⟩
  rw [h2 _ (by omega), show 32 * (k / 32) + k % 32 = k by omega, hv]

/-- **`SET_BH(k)`**: the store of the word with bit `k` set. -/
theorem St.setbh (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {T : Nat → Option Bool} (hT : Marks hb ((N + 63) / 32 + 1) T) {k : Nat} (hk : k < N + 64) :
    ∃ (a : Bits 32) (M' : Mem) (hb' : Array Byte),
      (load 32 (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M = .ok (a, M) ∧
      (store (a ||| Bits.ofBitVec (bitw (k % 32))) (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M =
        .ok ((), M') ∧
      St E m bf be bh of oe oh M' fb eb hb' F C ∧
      Marks hb' ((N + 63) / 32 + 1) (mark T k true) := by
  obtain ⟨a, h1, h2⟩ := S.load_h A hT (k / 32) (by omega)
  have := A.h_size; have := S.hs
  refine ⟨a, _, _, h1, S.store_h A _ (by omega) _, S.set_h A (writeBytes_size _ _ _)
    (writeBytes_clean _ _ _ rfl),
    hT.store (by omega) (by omega) _ rfl (fun j hj => ?_) (fun i hi => ?_)⟩
  · rw [tb_or a _ j hj, h2 j hj]
    unfold mark
    by_cases e : j = k % 32
    · rw [ite_pos e, ite_pos (by omega)]
    · rw [ite_neg e, ite_neg (by omega)]
  · unfold mark
    rw [ite_neg (by rintro rfl; exact hi rfl)]

/-- **`CLEAR_BH(k)`**: the store of the word with bit `k` cleared. -/
theorem St.clearbh (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    {T : Nat → Option Bool} (hT : Marks hb ((N + 63) / 32 + 1) T) {k : Nat} (hk : k < N + 64) :
    ∃ (a : Bits 32) (M' : Mem) (hb' : Array Byte),
      (load 32 (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M = .ok (a, M) ∧
      (store (a &&& Bits.ofBitVec (bitw (k % 32) ^^^ BitVec.ofInt 32 (-1)))
        (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M = .ok ((), M') ∧
      St E m bf be bh of oe oh M' fb eb hb' F C ∧
      Marks hb' ((N + 63) / 32 + 1) (mark T k false) := by
  obtain ⟨a, h1, h2⟩ := S.load_h A hT (k / 32) (by omega)
  have := A.h_size; have := S.hs
  refine ⟨a, _, _, h1, S.store_h A _ (by omega) _, S.set_h A (writeBytes_size _ _ _)
    (writeBytes_clean _ _ _ rfl),
    hT.store (by omega) (by omega) _ rfl (fun j hj => ?_) (fun i hi => ?_)⟩
  · rw [tb_clear a _ j hj, h2 j hj]
    unfold mark
    by_cases e : j = k % 32
    · rw [ite_pos e, ite_pos (by omega)]
    · rw [ite_neg e, ite_neg (by omega)]
  · unfold mark
    rw [ite_neg (by rintro rfl; exact hi rfl)]

end

end Bzip2.Bridge.Fn.fallbackSort

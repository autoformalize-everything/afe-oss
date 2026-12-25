import fn.BZ2_decompress.StateEntry

/-!
# The state `BZ2_bzDecompressInit` leaves

`between_initialized`: the memory `initialized` of `fn/BZ2_bzDecompressInit/Spec.lean`, after the
caller has set `next_in` and `avail_in` (the first 12 bytes of the stream), is `Between` at
`magic1` for `State.init small` over that input, and the state meets `Inv`.

The `Ghost` there has `total_in = 0 - pos`, so that `total_in` is zero with `pos` bytes of the
input already behind `next_in`.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (initialized initialState initialLabel write modeBits
  Address Region)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)

theorem enc8_length (v : BitVec 8) : (encode 8 v).length = 1 := by simp [encode]

theorem write_eq_putBytes (m : Mem) (a : Address) (f : Nat) (bs : List Byte) :
    write m a f bs = putBytes m a.block (a.offset + f) bs := by
  refine Array.ext_getElem? fun i => ?_
  unfold write
  rw [putBytes_get?, Array.getElem?_modify]
  by_cases h : a.block = i
  · subst h
    cases m[a.block]? <;> simp
  · rw [ite_eq_right h]
    cases m[i]? <;> simp [Ne.symm h]

/-- Writes `(object, offset, bytes)`. -/
def putList (l : List (Nat × Nat × List Byte)) (m : Mem) : Mem :=
  l.foldl (fun m p => putBytes m p.1 p.2.1 p.2.2) m

/-- Two writes to different bytes. -/
def Apart (p q : Nat × Nat × List Byte) : Prop :=
  Disj p.1 p.2.1 p.2.2.length q.1 q.2.1 q.2.2.length

theorem putList_reg (l : List (Nat × Nat × List Byte)) : ∀ {m b o n}, Reg m b o n →
    Reg (putList l m) b o n := by
  induction l with
  | nil => exact fun h => h
  | cons p l ih => exact fun h => ih h.put

theorem putList_keep {b o : Nat} {bs : List Byte} (l : List (Nat × Nat × List Byte)) : ∀ {m},
    At m b o bs → (∀ q ∈ l, Disj b o bs.length q.1 q.2.1 q.2.2.length) →
    At (putList l m) b o bs := by
  induction l with
  | nil => exact fun h _ => h
  | cons p l ih =>
    exact fun h hq => ih (h.put (hq p (List.mem_cons_self ..)))
      fun q c => hq q (List.mem_cons_of_mem _ c)

theorem putList_at (l : List (Nat × Nat × List Byte)) : ∀ {m},
    (∀ p ∈ l, ∃ o n, Reg m p.1 o n ∧ o ≤ p.2.1 ∧ p.2.1 + p.2.2.length ≤ o + n) →
    l.Pairwise Apart → ∀ p ∈ l, At (putList l m) p.1 p.2.1 p.2.2 := by
  induction l with
  | nil => exact fun _ _ p hp => by cases hp
  | cons q l ih =>
    intro m hr hs p hp
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨o, n, h, h1, h2⟩ := hr p (List.mem_cons_self ..)
      exact putList_keep l (at_put (h.sub (o' := p.2.1) (n' := p.2.2.length) h1 h2) (le_refl _))
        hs.1
    · refine ih (fun r c => ?_) hs.2 p hp'
      obtain ⟨o, n, h, h1, h2⟩ := hr r (List.mem_cons_of_mem _ c)
      exact ⟨o, n, h.put, h1, h2⟩

/-- The writes of `initialized` for a new stream, on the `DState` at `d` and the stream at `s`. -/
def initWrites (s d : Address) (v : BitVec 32) (small : Bool) : List (Nat × Nat × List Byte) :=
  [(d.block, d.offset + 0, encodePtr s.ptr), (s.block, s.offset + 48, encodePtr d.ptr),
   (d.block, d.offset + 8, encode 32 10), (d.block, d.offset + 36, encode 32 0),
   (d.block, d.offset + 32, encode 32 0), (d.block, d.offset + 3188, encode 32 0),
   (s.block, s.offset + 12, encode 32 0), (s.block, s.offset + 16, encode 32 0),
   (s.block, s.offset + 36, encode 32 0), (s.block, s.offset + 40, encode 32 0),
   (d.block, d.offset + 44, encode 8 (modeBits 8 small)),
   (d.block, d.offset + 3168, encodePtr .null), (d.block, d.offset + 3160, encodePtr .null),
   (d.block, d.offset + 3152, encodePtr .null), (d.block, d.offset + 48, encode 32 0),
   (d.block, d.offset + 52, encode 32 v)]

theorem initialized_eq (m : Mem) (s d : Address) (v : BitVec 32) (small : Bool) :
    initialized m s d v (initialState small) = putList (initWrites s d v small) m := by
  simp only [initialized, write_eq_putBytes, initialState, Machine.State.init, initialLabel,
    Bool.false_eq_true, ↓reduceIte, putList, initWrites, List.foldl_cons, List.foldl_nil]
  rfl

/-- The `Oracle`'s state at the first call: new, over the input `inp[pos, inEnd)`. -/
def startState (small : Bool) (inp : ByteArray) (pos inEnd : Nat) : PState :=
  { Machine.State.init small with inp, pos, inEnd }

theorem inv_startState (small : Bool) (inp : ByteArray) (pos inEnd : Nat) (h1 : pos ≤ inEnd)
    (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32) :
    Inv .magic1 (startState small inp pos inEnd) := by
  refine
    { pos_le := h1, inEnd_le := h2, avail := h3, bsLive := by exact (by decide : 0 < 32),
      level := fun a => ?_, noArrays := fun _ => ⟨rfl, rfl, rfl⟩, arrays := fun a => ?_,
      origPtrRead := fun a => ?_, origPtr := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, used := fun a => ?_, nGroups := fun a => ?_,
      nSelectorsRead := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
      selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
      run := fun a => ?_, first := fun a => ?_, finish := fun h => (by cases h),
      further := fun a => ?_ }
  all_goals exact absurd a (by decide)

/-- **The state `BZ2_bzDecompressInit` leaves** (`bzlib.c:508-525`), once the caller has set
`next_in` and `avail_in`: `Between` at `magic1` and `Inv`. `m0` is the allocator's memory, with the
regions of `Allocation.Room`. -/
theorem between_initialized (m0 m : Mem) (s d : Address) (v : BitVec 32) (small : Bool)
    (hs : Region m0 s 80) (hd : Region m0 d 64144)
    (hsd : s.block ≠ d.block ∨ s.offset + 80 ≤ d.offset ∨ d.offset + 64144 ≤ s.offset)
    (hm : Frame (Bytes s.block s.offset 12) (initialized m0 s d v (initialState small)) m)
    (inp : ByteArray) (ib io pos inEnd : Nat) (x : Locals)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32)
    (availIn : At m s.block (s.offset + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (L : Layout) (hL : L = { db := d.block, d := d.offset, sb := s.block, s := s.offset, ib, io,
                             pb := m.size, tb := 0, t := 0, lb := 0, l := 0 })
    (nextIn : pos < inEnd → At m s.block s.offset (encodePtr (.mem ib (io + pos : Nat))))
    (input : pos < inEnd → Input L (startState small inp pos inEnd) m) :
    Between L { currBlockNo := 0, verbosity := v, totalIn := 0 - BitVec.ofNat 64 pos } .magic1 x
        (startState small inp pos inEnd) m ∧
      Inv .magic1 (startState small inp pos inEnd) := by
  refine ⟨?_, inv_startState small inp pos inEnd h1 h2 h3⟩
  have rs : Reg m0 s.block s.offset 80 := by
    obtain ⟨_, o, ho, hl, hw, hz⟩ := hs
    exact ⟨o, ho, hl, hw, hz⟩
  have rd : Reg m0 d.block d.offset 64144 := by
    obtain ⟨_, o, ho, hl, hw, hz⟩ := hd
    exact ⟨o, ho, hl, hw, hz⟩
  rw [initialized_eq] at hm
  have hin : ∀ p ∈ initWrites s d v small,
      ∃ o n, Reg m0 p.1 o n ∧ o ≤ p.2.1 ∧ p.2.1 + p.2.2.length ≤ o + n := by
    intro p hp
    simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals
      first
        | exact ⟨_, _, rd, by dsimp only; omega,
            by dsimp only; simp only [encodePtr_length, enc32_length, enc8_length]; omega⟩
        | exact ⟨_, _, rs, by dsimp only; omega,
            by dsimp only; simp only [encodePtr_length, enc32_length, enc8_length]; omega⟩
  have hap : (initWrites s d v small).Pairwise Apart := by
    simp only [initWrites, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, Disj, encodePtr_length, enc32_length, enc8_length,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    omega
  have a := putList_at _ hin hap
  have keep : ∀ b o bs, (b, o, bs) ∈ initWrites s d v small →
      Disj b o bs.length s.block s.offset 12 → At m b o bs := by
    intro b o bs h hd'
    have h0 : At (putList (initWrites s d v small) m0) b o bs := a (b, o, bs) h
    refine hm.at_ h0 fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := c
    unfold Disj at hd'
    omega
  have kd : ∀ o bs, (d.block, d.offset + o, bs) ∈ initWrites s d v small →
      o + bs.length ≤ 64144 → At m d.block (d.offset + o) bs := by
    intro o bs h hl
    refine keep _ _ _ h ?_
    unfold Disj
    omega
  have ks : ∀ o bs, (s.block, s.offset + o, bs) ∈ initWrites s d v small →
      12 ≤ o → At m s.block (s.offset + o) bs := by
    intro o bs h hl
    refine keep _ _ _ h ?_
    unfold Disj
    omega
  have rm : ∀ b o n, Reg m0 b o n → Reg m b o n := fun b o n h =>
    hm.reg (putList_reg _ h)
  have hdm := rm _ _ _ rd
  have hsm := rm _ _ _ rs
  have hdb : d.block < m.size := by
    obtain ⟨o, ho, _⟩ := hdm
    exact (Array.getElem?_eq_some_iff.mp ho).1
  have hsb : s.block < m.size := by
    obtain ⟨o, ho, _⟩ := hsm
    exact (Array.getElem?_eq_some_iff.mp ho).1
  have pushReg : ∀ b o n, b < m.size → Reg m b o n → Reg (m.push posObj) b o n := by
    intro b o n hb ⟨x, hx, h⟩
    exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hx], h⟩
  have total : (0 - BitVec.ofNat 64 pos) + BitVec.ofNat 64 pos = 0 := BitVec.sub_add_cancel _ _
  subst hL
  refine ⟨rfl, ?_, fun c => absurd rfl c,
    kd 8 (encode 32 10) (by simp [initWrites]) (by rw [enc32_length]; omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine
      { dreg := pushReg _ _ _ hdb hdm, sreg := pushReg _ _ _ hsb hsm,
        preg := ⟨posObj, Array.getElem?_push_size, rfl, rfl, by simp [posObj]⟩,
        dalign := hd.1, salign := hs.1, talign := rfl,
        ds := by unfold Disj; dsimp only; omega,
        pd := Or.inl (by dsimp only; omega), ps := Or.inl (by dsimp only; omega),
        ttReg := fun c => (Bool.false_ne_true c).elim,
        llReg := fun c => (Bool.false_ne_true c).elim,
        ll4Reg := fun c => (Bool.false_ne_true c).elim,
        strm := At.push ?_ _, currBlockNo := At.push ?_ _, verbosity := At.push ?_ _,
        small := At.push ?_ _, tt := At.push ?_ _, ll16 := At.push ?_ _, ll4 := At.push ?_ _ }
    · exact kd 0 (encodePtr s.ptr) (by simp [initWrites]) (by rw [encodePtr_length]; omega)
    · exact kd 48 (encode 32 0) (by simp [initWrites]) (by rw [enc32_length]; omega)
    · exact kd 52 (encode 32 v) (by simp [initWrites]) (by rw [enc32_length]; omega)
    · have e : encode 8 (modeBits 8 small) = [boolByte small] := by cases small <;> rfl
      rw [show [boolByte (startState small inp pos inEnd).small] = [boolByte small] from rfl, ← e]
      exact kd 44 _ (by simp [initWrites]) (by rw [enc8_length]; omega)
    · exact kd 3152 (encodePtr .null) (by simp [initWrites]) (by rw [encodePtr_length]; omega)
    · exact kd 3160 (encodePtr .null) (by simp [initWrites]) (by rw [encodePtr_length]; omega)
    · exact kd 3168 (encodePtr .null) (by simp [initWrites]) (by rw [encodePtr_length]; omega)
  · refine
      { buff := At.push (kd 32 (encode 32 0) (by simp [initWrites])
          (by rw [enc32_length]; omega)) _,
        live := At.push (kd 36 (encode 32 0) (by simp [initWrites])
          (by rw [enc32_length]; omega)) _,
        availIn := At.push availIn _, totalLo := At.push ?_ _, totalHi := At.push ?_ _,
        nextIn := fun c => At.push (nextIn c) _, input := fun c => ?_ }
    · dsimp only [startState]
      rw [total]
      exact ks 12 (encode 32 0) (by simp [initWrites]) (le_refl _)
    · dsimp only [startState]
      rw [total]
      exact ks 16 (encode 32 0) (by simp [initWrites]) (by omega)
    · have hi := input c
      obtain ⟨o, ho, hl, hz⟩ := hi.obj
      have hib : ib < m.size := (Array.getElem?_eq_some_iff.mp ho).1
      refine ⟨⟨o, ?_, hl, hz⟩, fun k k1 k2 => (hi.bytes k k1 k2).push _, hi.d, hi.s_⟩
      dsimp only
      rw [Array.getElem?_push, ite_eq_right (by omega), ho]
  · refine
      { level := fun a => ?_, blockCrc := fun a => ?_, randomised := fun a => ?_,
        origPtr := fun a => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
        map2 := fun a => ?_, seqToUnseq := fun a => ?_, nInUse := fun a => ?_,
        nGroups := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
        selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
        run := fun a => ?_, zvec := fun a => ?_ }
    all_goals exact absurd a (by decide)

end Bzip2.Bridge.Fn.BZ2_decompress

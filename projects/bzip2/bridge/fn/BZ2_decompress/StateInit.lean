import fn.BZ2_decompress.StateEntry

set_option maxHeartbeats 1000000

/-!
# The state `BZ2_bzDecompressInit` leaves

`between_initialized`: the memory `initialized` of `fn/BZ2_bzDecompressInit/Spec.lean`, after the
caller has set the stream's input and output fields and possibly allocated more objects, is
`Between` at `magic1` for `State.init small` over that input, and the state meets `Inv`.

`InitChanges` protects the `DState`, `total_in`, and the allocator slots. The allocator may have
carved the `DState` from an arena and changed its own state: `allocatorFields_installed` asks
only that it left its slots in the stream alone and `opaque` usable. `heap` in the layout is
free here; `HeapApart` constrains it where `ArmEnv` needs it.

The `Ghost` there has `total_in = 0 - pos`, so that `total_in` is zero with `pos` bytes of the
input already behind `next_in`.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (initialized initialState initialLabel write modeBits
  Address Region Callbacks StreamPre readPtr readPtr_write_other readPtr_write_ptr callbackPtr
  usable_write)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)

/-- The caller may change bytes outside the `DState`, the stream's input counters, and its
allocator fields. In particular it may set `next_in`, `avail_in`, `next_out`, and `avail_out`. -/
def InitChanges (s d : Address) : Nat → Nat → Prop := fun b k =>
  ¬ (Bytes d.block d.offset 64144 b k ∨
     Bytes s.block (s.offset + 12) 12 b k ∨
     Bytes s.block (s.offset + 56) 24 b k)

private theorem init_d_protected (d : Address) (o n k : Nat)
    (h1 : d.offset + o ≤ k) (h2 : k < d.offset + o + n) (h3 : o + n ≤ 64144) :
    Bytes d.block d.offset 64144 d.block k := by
  unfold Bytes
  omega

private theorem init_s_protected (s : Address) (lo size o n k : Nat)
    (h1 : s.offset + o ≤ k) (h2 : k < s.offset + o + n)
    (h3 : lo ≤ o) (h4 : o + n ≤ lo + size) :
    Bytes s.block (s.offset + lo) size s.block k := by
  unfold Bytes
  omega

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
def startState (small : Bool) (inp : ByteArray) (pos inEnd : Nat) (a : Alloc := {}) : PState :=
  { Machine.State.init small with inp, pos, inEnd, alloc := a }

theorem inv_startState (small : Bool) (inp : ByteArray) (pos inEnd : Nat) (h1 : pos ≤ inEnd)
    (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32) (a : Alloc := {}) :
    Inv .magic1 (startState small inp pos inEnd a) := by
  refine
    { pos_le := h1, inEnd_le := h2, avail := h3, bsLive := by exact (by decide : 0 < 32),
      inUse16_size := by simp [startState, Machine.State.init],
      level := fun a => ?_, noArrays := fun _ => ⟨rfl, rfl, rfl⟩, arrays := fun a => ?_,
      origPtrRead := fun a => ?_, origPtr := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, used := fun a => ?_, nGroups := fun a => ?_,
      nSelectorsRead := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
      selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
      run := fun a => ?_, first := fun a => ?_, finish := fun h => (by cases h),
      further := fun a => ?_ }
  all_goals exact absurd a (by decide)

/-- A decoded callback slot consists of the eight fragments of that pointer. -/
theorem at_readPtr {m s p} {i : Nat} (hr : Region m s 80) (hi : i + 8 ≤ 80)
    (hp : readPtr m s i = some p) : At m s.block (s.offset + i) (encodePtr p) := by
  obtain ⟨_, obj, ho, _, _, hs⟩ := hr
  simp only [readPtr, ho, Option.bind_some] at hp
  have eq : readBytes obj.bytes (s.offset + i) 8 = encodePtr p := by
    unfold decodePtr at hp
    split at hp
    · split at hp
      · rename_i he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        cases hp
        rename_i h
        exact h
      · cases hp
    · cases hp
  refine ⟨obj, ho, by rw [encodePtr_length]; omega, fun k hk => ?_⟩
  rw [encodePtr_length] at hk
  rw [← eq]
  simp only [readBytes, Array.getElem?_toList, Array.getElem?_extract]
  rw [ite_eq_left (by omega)]

/-- The installed callback is the supplied name or the default (`bzlib.c:505-508`).
The initial allocation, to the memory `m₀`, must leave bytes 56-63 and 72-79 of the stream as
they were and `opaque` usable; it may change anything else, such as the allocator's own
state. -/
theorem allocatorFields_installed {L : Layout} {m m₀ : Mem} {c : Callbacks}
    (h : StreamPre m ⟨L.sb, L.s⟩ c) (hn : L.allocName = c.allocName) (hc : L.context = c.context)
    (keep : ∀ k, 56 ≤ k ∧ k < 64 ∨ 72 ≤ k ∧ k < 80 →
      m₀[L.sb]?.bind (·.bytes[L.s + k]?) =
        (c.installed m ⟨L.sb, L.s⟩)[L.sb]?.bind (·.bytes[L.s + k]?))
    (usable : Usable m₀ c.context) : AllocatorFields L m₀ := by
  let s : Address := ⟨L.sb, L.s⟩
  have ha : readPtr (c.withAlloc m s) s 56 = some (.fn c.allocName) := by
    cases e : c.alloc with
    | none =>
      simpa [Callbacks.withAlloc, Callbacks.allocName, e] using
        readPtr_write_ptr h.region (i := 56) (by decide) (.fn "default_bzalloc")
    | some name => simpa [Callbacks.withAlloc, Callbacks.allocName, e, callbackPtr, s] using h.alloc
  have hu : Usable (c.withAlloc m s) c.context := by
    unfold Callbacks.withAlloc
    split
    · exact usable_write h.contextUsable _ _ _
    · exact h.contextUsable
  have hr : Region (c.withAlloc m s) s 80 := by
    unfold Callbacks.withAlloc
    split
    · exact h.region.after_write _ _ _
    · exact h.region
  have ho : readPtr (c.withAlloc m s) s 72 = some c.context := by
    unfold Callbacks.withAlloc
    split
    · rw [readPtr_write_other h.region (by decide) (by decide), h.context]
    · exact h.context
  have fields : AllocatorFields L (c.installed m s) := by
    unfold Callbacks.installed
    split
    · have hr' := hr.after_write s 64 (encodePtr (.fn "default_bzfree"))
      rw [← readPtr_write_other hr (j := 64) (bytes := encodePtr (.fn "default_bzfree"))
          (by decide) (by decide)] at ha ho
      exact ⟨at_readPtr hr' (by decide) (hn.symm ▸ ha),
        at_readPtr hr' (by decide) (hc.symm ▸ ho), hc.symm ▸ usable_write hu _ _ _⟩
    · exact ⟨at_readPtr hr (by decide) (hn.symm ▸ ha),
        at_readPtr hr (by decide) (hc.symm ▸ ho), hc.symm ▸ hu⟩
  have transfer : ∀ {i p}, i = 56 ∨ i = 72 → At (c.installed m s) L.sb (L.s + i) (encodePtr p) →
      At m₀ L.sb (L.s + i) (encodePtr p) := by
    intro i p hi h'
    obtain ⟨obj, hb, hz, he⟩ := h'
    rw [encodePtr_length] at hz he
    have byte : ∀ k < 8, m₀[L.sb]?.bind (·.bytes[L.s + i + k]?) = (encodePtr p)[k]? := by
      intro k hk
      have e := keep (i + k) (by omega)
      rw [← Nat.add_assoc] at e
      rw [e, show (c.installed m ⟨L.sb, L.s⟩)[L.sb]? = some obj from hb, Option.bind_some]
      exact he k hk
    have last := byte 7 (by decide)
    rw [List.getElem?_eq_getElem (by rw [encodePtr_length]; decide)] at last
    obtain ⟨obj₀, hb₀, hl₀⟩ := Option.bind_eq_some_iff.mp last
    have hz₀ := (Array.getElem?_eq_some_iff.mp hl₀).1
    refine ⟨obj₀, hb₀, by rw [encodePtr_length]; omega, fun k hk => ?_⟩
    rw [encodePtr_length] at hk
    simpa only [hb₀, Option.bind_some] using byte k hk
  exact ⟨transfer (Or.inl rfl) fields.alloc, transfer (Or.inr rfl) fields.context,
    hc.symm ▸ usable⟩

theorem putList_usable (l : List (Nat × Nat × List Byte)) : ∀ {m p}, Usable m p →
    Usable (putList l m) p := by
  induction l with
  | nil => exact fun h => h
  | cons q l ih => exact fun h => ih ((frame_put _ _ _ _).usable h)

theorem usable_push {m p} (h : Usable m p) (obj : Obj) : Usable (m.push obj) p := by
  cases p with
  | mem b o =>
    obtain ⟨x, hb, hl⟩ := h
    have := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hb], hl⟩
  | _ => exact h

/-- **The state `BZ2_bzDecompressInit` leaves** (`bzlib.c:508-525`), once the caller has set
`next_in` and `avail_in`: `Between` at `magic1`, the zeroed calculated combined CRC, and `Inv`.
`m0` is the allocator's memory, with the
regions of `Allocation.Room` and the installed allocator fields (`allocatorFields_installed`).
The caller supplies its current logical allocator `a` along with the input. -/
theorem between_initialized (m0 m : Mem) (s d : Address) (v : BitVec 32) (small : Bool)
    (hs : Region m0 s 80) (hd : Region m0 d 64144)
    (hsd : s.block ≠ d.block ∨ s.offset + 80 ≤ d.offset ∨ d.offset + 64144 ≤ s.offset)
    (hm : GrowingFrame (InitChanges s d) (initialized m0 s d v (initialState small)) m)
    (inp : ByteArray) (ib io pos inEnd : Nat) (x : Locals)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32)
    (availIn : At m s.block (s.offset + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (a : Alloc) (c : Callbacks) (heap : Nat → Nat → Prop)
    (owns : Nat → Nat → Kind → Nat → Option Nat → Prop) (L : Layout) (hL : L =
      { db := d.block, d := d.offset, sb := s.block, s := s.offset, ib, io,
        inputStart := pos, initialNext := slotBytes m s.block s.offset,
        pb := m.size, tb := 0, t := 0, lb := 0, l := 0,
        allocName := c.allocName, context := c.context, heap, owns })
    (allocator : AllocatorFields L m0)
    (nextIn : pos < inEnd → At m s.block s.offset (encodePtr (.mem ib (io + pos : Nat))))
    (input : pos < inEnd → Input L (startState small inp pos inEnd a) m) :
    (Between L { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 - BitVec.ofNat 64 pos } .magic1 x
        (startState small inp pos inEnd a) m ∧
      At m d.block (d.offset + 3188) (encode 32 (0 : BitVec 32))) ∧
      Inv .magic1 (startState small inp pos inEnd a) := by
  refine ⟨?_, inv_startState small inp pos inEnd h1 h2 h3 a⟩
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
  have written := putList_at _ hin hap
  have kd : ∀ o bs, (d.block, d.offset + o, bs) ∈ initWrites s d v small →
      o + bs.length ≤ 64144 → At m d.block (d.offset + o) bs := by
    intro o bs h hl
    have hw : At (putList (initWrites s d v small) m0) d.block (d.offset + o) bs :=
      written (d.block, d.offset + o, bs) h
    exact hm.at_ hw (fun k k1 k2 c =>
      c (Or.inl (init_d_protected d o bs.length k k1 k2 hl)))
  have ks : ∀ o bs, (s.block, s.offset + o, bs) ∈ initWrites s d v small →
      12 ≤ o → o + bs.length ≤ 24 → At m s.block (s.offset + o) bs := by
    intro o bs h hl hu
    have hw : At (putList (initWrites s d v small) m0) s.block (s.offset + o) bs :=
      written (s.block, s.offset + o, bs) h
    exact hm.at_ hw (fun k k1 k2 c =>
      c (Or.inr (Or.inl (init_s_protected s 12 12 o bs.length k k1 k2 hl (by omega)))))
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
  have cursor : Cursor L pos inEnd m := by
    subst hL
    exact Cursor.initial rfl rfl hsm nextIn
  subst hL
  have hcrc : At m d.block (d.offset + 3188) (encode 32 (0 : BitVec 32)) :=
    kd 3188 (encode 32 (0 : BitVec 32)) (by simp [initWrites])
      (by rw [enc32_length]; omega)
  refine ⟨?_, hcrc⟩
  refine ⟨rfl, ?_, fun c => absurd rfl c,
    kd 8 (encode 32 10) (by simp [initWrites]) (by rw [enc32_length]; omega)⟩
  intro addr
  have pushReg : ∀ b o n, b < m.size → Reg m b o n → Reg (m.push (posObj addr)) b o n := by
    intro b o n hb ⟨x, hx, h⟩
    exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hx], h⟩
  have total : (0 - BitVec.ofNat 64 pos) + BitVec.ofNat 64 pos = 0 := BitVec.sub_add_cancel _ _
  have keepPtr : ∀ i p, 56 ≤ i → i + 8 ≤ 80 → At m0 s.block (s.offset + i) (encodePtr p) →
      At (m.push (posObj addr)) s.block (s.offset + i) (encodePtr p) := by
    intro i p hlow hhigh hat
    apply At.push
    refine hm.at_ (putList_keep _ hat ?_) ?_
    · intro q hq
      simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals simp only [Disj, encodePtr_length, enc32_length, enc8_length]; omega
    · intro k h₁ h₂ h
      exact h (Or.inr (Or.inr (init_s_protected s 56 24 i 8 k h₁
        (by simpa only [encodePtr_length] using h₂) hlow (by omega))))
  refine ⟨?_, ?_, ?_⟩
  · refine
      { dreg := pushReg _ _ _ hdb hdm, sreg := pushReg _ _ _ hsb hsm,
        preg := ⟨posObj addr, Array.getElem?_push_size, rfl, rfl, by simp [posObj]⟩,
        dalign := hd.1, salign := hs.1, talign := rfl,
        ds := by unfold Disj; dsimp only; omega,
        pd := Or.inl (by dsimp only; omega), ps := Or.inl (by dsimp only; omega),
        ttReg := fun c => (Bool.false_ne_true c).elim,
        llReg := fun c => (Bool.false_ne_true c).elim,
        ll4Reg := fun c => (Bool.false_ne_true c).elim,
        ll4Bits := fun c => (Bool.false_ne_true c).elim,
        strm := At.push ?_ _, currBlockNo := At.push ?_ _, verbosity := At.push ?_ _,
        combinedCRC := At.push ?_ _,
        small := At.push ?_ _, tt := At.push ?_ _, ll16 := At.push ?_ _, ll4 := At.push ?_ _ }
    · exact kd 0 (encodePtr s.ptr) (by simp [initWrites]) (by rw [encodePtr_length]; omega)
    · exact kd 48 (encode 32 0) (by simp [initWrites]) (by rw [enc32_length]; omega)
    · exact kd 52 (encode 32 v) (by simp [initWrites]) (by rw [enc32_length]; omega)
    · exact kd 3188 (encode 32 0) (by simp [initWrites]) (by rw [enc32_length]; omega)
    · have e : encode 8 (modeBits 8 small) = [boolByte small] := by cases small <;> rfl
      rw [show [boolByte (startState small inp pos inEnd a).small] = [boolByte small] from rfl, ← e]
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
        cursor := cursor.keep (fun _ _ h _ _ => h.push _),
        input := fun c => ?_ }
    · dsimp only [startState]
      rw [total]
      exact ks 12 (encode 32 0) (by simp [initWrites]) (le_refl _)
        (by rw [enc32_length]; omega)
    · dsimp only [startState]
      rw [total]
      exact ks 16 (encode 32 0) (by simp [initWrites]) (by omega)
        (by rw [enc32_length]; omega)
    · have hi := input c
      obtain ⟨o, ho, hl, hz⟩ := hi.obj
      have hib : ib < m.size := (Array.getElem?_eq_some_iff.mp ho).1
      refine ⟨⟨o, ?_, hl, hz⟩, fun k k1 k2 => (hi.bytes k k1 k2).push _, hi.d, hi.s_, hi.work⟩
      dsimp only
      rw [Array.getElem?_push, ite_eq_right (by omega), ho]
  · refine
      { allocator := fun _ => ⟨keepPtr 56 _ (by decide) (by decide) allocator.alloc,
          keepPtr 72 _ (by decide) (by decide) allocator.context,
          usable_push (hm.usable (putList_usable _ allocator.usable)) _⟩,
        level := fun a => ?_, blockCrc := fun a => ?_, randomised := fun a => ?_,
        origPtr := fun a => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
        map2 := fun a => ?_, seqToUnseq := fun a => ?_, nInUse := fun a => ?_,
        nGroups := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
        selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
        run := fun a => ?_, zvec := fun a => ?_ }
    all_goals exact absurd a (by decide)

/-- The first parser call starts with the calculated combined CRC set to zero by
`BZ2_bzDecompressInit` (`bzlib.c:515`), even after the caller installs an input window. -/
theorem between_initialized_combinedCRC (m0 m : Mem) (s d : Address) (v : BitVec 32)
    (small : Bool) (hs : Region m0 s 80) (hd : Region m0 d 64144)
    (hsd : s.block ≠ d.block ∨ s.offset + 80 ≤ d.offset ∨ d.offset + 64144 ≤ s.offset)
    (hm : GrowingFrame (InitChanges s d) (initialized m0 s d v (initialState small)) m)
    (inp : ByteArray) (ib io pos inEnd : Nat) (x : Locals)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32)
    (availIn : At m s.block (s.offset + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (a : Alloc) (c : Callbacks) (heap : Nat → Nat → Prop)
    (owns : Nat → Nat → Kind → Nat → Option Nat → Prop) (L : Layout) (hL : L =
      { db := d.block, d := d.offset, sb := s.block, s := s.offset, ib, io,
        inputStart := pos, initialNext := slotBytes m s.block s.offset,
        pb := m.size, tb := 0, t := 0, lb := 0, l := 0,
        allocName := c.allocName, context := c.context, heap, owns })
    (allocator : AllocatorFields L m0)
    (nextIn : pos < inEnd → At m s.block s.offset (encodePtr (.mem ib (io + pos : Nat))))
    (input : pos < inEnd → Input L (startState small inp pos inEnd a) m) :
    At m d.block (d.offset + 3188) (encode 32 (0 : BitVec 32)) := by
  exact (between_initialized m0 m s d v small hs hd hsd hm inp ib io pos inEnd x
    h1 h2 h3 availIn a c heap owns L hL allocator nextIn input).1.2

end Bzip2.Bridge.Fn.BZ2_decompress

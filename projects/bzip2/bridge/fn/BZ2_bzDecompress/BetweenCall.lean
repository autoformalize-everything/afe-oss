import fn.BZ2_bzDecompress.BetweenState
import fn.BZ2_decompress.StateInit

/-!
# `BZ2_bzDecompress`: the relation at a new call

* `Handle.between`: from the parsing stage, with the caller's input window in the stream, the
  memory is what `BZ2_decompress` needs (`Between`), at the label where the Oracle's parser
  resumes and for the Oracle's state with the new input.
* `between_initialized_handle`: the relation holds in the memory `BZ2_bzDecompressInit` leaves
  (`bzlib.c:508-525`), for the Oracle's new state. `Handle.frame` carries it to the memory of the
  first call, after the caller has set the windows.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv At Reg Bytes Disj cap idx
  pcCode Between Rep Core Reader Cursor Input posObj startState inv_startState initWrites
  initialized_eq putList_at putList_reg putList_usable Apart enc8_length enc32_length
  encodePtr_length boolByte AllocatorFields)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (initialized initialState Address Region modeBits)

/-! ## The next parser call -/

theorem lt_of_reg {m : Mem} {b o n : Nat} (h : Reg m b o n) : b < m.size := by
  obtain ⟨x, hx, _⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hx).1

theorem lt_of_at {m : Mem} {b o : Nat} {bs : List Byte} (h : At m b o bs) : b < m.size := by
  obtain ⟨x, hx, _⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hx).1

/-- **A new call in the parsing stage** (`bzlib.c:841-842`): the caller's `next_in` and
`avail_in` give the window `inp[pos, inEnd)`. Then `Between` holds for the layout with this
window and a new `pos`, at the label `s.parser.pc`, for the Oracle's state with the new input
(as `stepAt` sets it, `Decompress.lean:143-146`), and `Inv` holds. `t` is what makes `total_in`
be the value it has: `t + pos`. -/
theorem Handle.between {L : Layout} {g : Ghost} {s : OState} {m : Mem}
    (h : Handle L g s m) (stage : s.stage = .parsing)
    (ib io st : Nat) (nx : List Byte) (inp : ByteArray) (pos inEnd : Nat)
    (a : Bzip2.Oracle.Stream.Alloc)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32)
    (availIn : At m L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (cursor : Cursor (renewLayout L m.size ib io st nx) pos inEnd m)
    (input : pos < inEnd →
      Input (renewLayout L m.size ib io st nx) (renewState s.parser inp pos inEnd a) m) :
    Inv s.parser.pc (renewState s.parser inp pos inEnd a) ∧
    ∃ (x : Locals) (t : BitVec 64),
      (∀ lo hi : BitVec 32, At m L.sb (L.s + 12) (encode 32 lo) →
        At m L.sb (L.s + 16) (encode 32 hi) → t + BitVec.ofNat 64 pos = hi ++ lo) ∧
      Between (renewLayout L m.size ib io st nx) { g with totalIn := t } s.parser.pc x
        (renewState s.parser inp pos inEnd a) m := by
  have P := h.parsing stage
  have b := P.base
  have hi : Inv s.parser.pc (renewState s.parser inp pos inEnd a) :=
    Inv.renew P.inv inp pos inEnd a h1 h2 h3
  obtain ⟨x, r⟩ := P.resume
  obtain ⟨lo, hh, hlo, hhi⟩ := b.totalIn
  refine ⟨hi, x, (hh ++ lo) - BitVec.ofNat 64 pos, fun lo' hi' h4 h5 => ?_, ?_⟩
  · rw [BitVec.sub_add_cancel]
    rw [BZ2_bzDecompress.at_enc32_inj' h4 hlo, BZ2_bzDecompress.at_enc32_inj' h5 hhi]
  have total : (hh ++ lo) - BitVec.ofNat 64 pos + BitVec.ofNat 64 pos = hh ++ lo :=
    BitVec.sub_add_cancel _ _
  have hd : L.db < m.size := lt_of_reg b.dreg
  have hs : L.sb < m.size := lt_of_reg b.sreg
  refine ⟨rfl, fun addr => ?_, fun c => { (r.saved c) with }, P.state⟩
  have pushReg : ∀ b o n, Reg m b o n → Reg (m.push (posObj addr)) b o n := by
    intro b o n ⟨y, hy, z⟩
    have := (Array.getElem?_eq_some_iff.mp hy).1
    exact ⟨y, by rw [Array.getElem?_push, ite_eq_right (by omega), hy], z⟩
  have apartPos : ∀ b' o n, b' < m.size → Disj m.size 0 6 b' o n := by
    intro b' o n c
    unfold Disj
    omega
  have arr : ∀ b o n, WorkArray L m b o n → Reg (m.push (posObj addr)) b o n ∧
      Disj b o n L.db L.d 64144 ∧ Disj b o n L.sb L.s 80 ∧ Disj b o n m.size 0 6 := by
    intro b o n w
    have := lt_of_reg w.reg
    refine ⟨pushReg _ _ _ w.reg, w.d, w.s, ?_⟩
    unfold Disj
    omega
  refine
    { core := ?_, reader := ?_, body := ?_ }
  · exact
      { dreg := pushReg _ _ _ b.dreg
        sreg := pushReg _ _ _ b.sreg
        preg := ⟨posObj addr, by simp [renewLayout], rfl, rfl, by simp [posObj]⟩
        dalign := b.dalign
        salign := b.salign
        talign := b.talign
        ds := b.ds
        pd := apartPos _ _ _ hd
        ps := apartPos _ _ _ hs
        ttReg := fun e => arr _ _ _ (b.ttArr e)
        llReg := fun e => arr _ _ _ (b.llArr e)
        ll4Reg := fun e => by
          obtain ⟨c1, c2, c3, c4⟩ := arr _ _ _ (b.ll4Arr e)
          exact ⟨c1, c2, c3, c4, b.llApart e⟩
        ll4Bits := fun e i c => by
          obtain ⟨v, hv, ok⟩ := r.ll4Bits e i c
          exact ⟨v, hv.push _, ok⟩
        strm := b.strm.push _
        currBlockNo := r.currBlockNo.push _
        verbosity := b.verbosity.push _
        combinedCRC := r.combinedCRC.push _
        small := b.small.push _
        tt := b.tt.push _
        ll16 := b.ll16.push _
        ll4 := b.ll4.push _ }
  · refine
      { buff := r.buff.push _, live := r.live.push _, availIn := availIn.push _,
        totalLo := ?_, totalHi := ?_,
        cursor := cursor.keep (fun _ _ h _ _ => h.push _),
        input := fun c => ?_ }
    · have e : ((hh ++ lo - BitVec.ofNat 64 pos) + BitVec.ofNat 64 pos).extractLsb' 0 32 = lo := by
        rw [total]
        exact BitVec.extractLsb'_append_eq_right
      show At (m.push (posObj addr)) L.sb (L.s + 12) (encode 32 _)
      rw [show (renewState s.parser inp pos inEnd a).pos = pos from rfl, e]
      exact hlo.push _
    · have e : ((hh ++ lo - BitVec.ofNat 64 pos) + BitVec.ofNat 64 pos).extractLsb' 32 32 = hh := by
        rw [total]
        exact BitVec.extractLsb'_append_eq_left
      show At (m.push (posObj addr)) L.sb (L.s + 16) (encode 32 _)
      rw [show (renewState s.parser inp pos inEnd a).pos = pos from rfl, e]
      exact hhi.push _
    · have hi := input c
      obtain ⟨o, ho, hl, hz⟩ := hi.obj
      have hib := (Array.getElem?_eq_some_iff.mp ho).1
      refine ⟨⟨o, ?_, hl, hz⟩, fun k k1 k2 => (hi.bytes k k1 k2).push _, hi.d, hi.s_, hi.work⟩
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hib), ho]
  · have body := Body.renew r.body m.size ib io st nx ((hh ++ lo) - BitVec.ofNat 64 pos) inp pos
      inEnd a
    exact Body.keeps body hi.toInvCommon (Keeps.push _ _ _ _)
      fun c => BZ2_decompress.usable_push (body.allocator c).usable _

/-! ## The first state -/

/-- **The relation in the memory `BZ2_bzDecompressInit` leaves** (`bzlib.c:508-525`), for the
Oracle's new state (`Decompress.lean:82-89`). `m0` is the allocator's memory, with the regions of
`Allocation.Room` and the installed allocator fields (`allocatorFields_installed`), as
`BZ2_decompress.between_initialized` takes them; `heapD` and `heapS` say that the allocator's
own bytes are apart from the two objects. -/
theorem handle_initialized (m0 : Mem) (s d : Address) (v : BitVec 32) (small : Bool)
    (hs : Region m0 s 80) (hd : Region m0 d 64144)
    (hsd : s.block ≠ d.block ∨ s.offset + 80 ≤ d.offset ∨ d.offset + 64144 ≤ s.offset)
    (L : Layout) (db : L.db = d.block) (d_ : L.d = d.offset) (sb : L.sb = s.block)
    (s_ : L.s = s.offset) (t : L.t = 0) (allocator : AllocatorFields L m0)
    (heapD : ∀ k, L.heap L.db k → ¬ (L.d ≤ k ∧ k < L.d + 64144))
    (heapS : ∀ k, L.heap L.sb k → ¬ (L.s ≤ k ∧ k < L.s + 80)) :
    Handle L { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 }
      (initialState small) (initialized m0 s d v (initialState small)) := by
  have rs : Reg m0 s.block s.offset 80 := by
    obtain ⟨_, o, ho, hl, hw, hz⟩ := hs
    exact ⟨o, ho, hl, hw, hz⟩
  have rd : Reg m0 d.block d.offset 64144 := by
    obtain ⟨_, o, ho, hl, hw, hz⟩ := hd
    exact ⟨o, ho, hl, hw, hz⟩
  rw [initialized_eq]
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
            by dsimp only; simp only [encodePtr_length, enc32_length]; omega⟩
  have hap : (initWrites s d v small).Pairwise Apart := by
    simp only [initWrites, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, BZ2_decompress.Disj, encodePtr_length, enc32_length,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    have := enc8_length (modeBits 8 small)
    omega
  have written := putList_at _ hin hap
  have kd : ∀ o bs, (d.block, d.offset + o, bs) ∈ initWrites s d v small →
      At (BZ2_decompress.putList (initWrites s d v small) m0) L.db (L.d + o) bs := by
    intro o bs h
    rw [db, d_]
    exact written (d.block, d.offset + o, bs) h
  have ks : ∀ o bs, (s.block, s.offset + o, bs) ∈ initWrites s d v small →
      At (BZ2_decompress.putList (initWrites s d v small) m0) L.sb (L.s + o) bs := by
    intro o bs h
    rw [sb, s_]
    exact written (s.block, s.offset + o, bs) h
  -- the callback slots, which `BZ2_bzDecompressInit` has filled before these writes
  have callback : ∀ o p, (o = 56 ∨ o = 72) → At m0 L.sb (L.s + o) (encodePtr p) →
      At (BZ2_decompress.putList (initWrites s d v small) m0) L.sb (L.s + o) (encodePtr p) := by
    intro o p ho hat
    refine BZ2_decompress.putList_keep _ hat fun q c => ?_
    simp only [initWrites, List.mem_cons, List.not_mem_nil, or_false] at c
    rw [sb, s_]
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals
      unfold BZ2_decompress.Disj
      simp only [encodePtr_length, enc32_length, enc8_length]
      omega
  have dal : L.d % 8 = 0 := d_ ▸ hd.1
  have sal : L.s % 8 = 0 := s_ ▸ hs.1
  have ds : Disj L.db L.d 64144 L.sb L.s 80 := by
    unfold Disj
    rw [db, d_, sb, s_]
    omega
  have usable := putList_usable (initWrites s d v small) allocator.usable
  have base : Base L { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 }
      (Machine.State.init small) (BZ2_decompress.putList (initWrites s d v small) m0) :=
    { dreg := by rw [db, d_]; exact putList_reg _ rd
      sreg := by rw [sb, s_]; exact putList_reg _ rs
      dalign := dal
      salign := sal
      ds := ds
      strm := by
        have e : L.sp = s.ptr := congrArg₂ (fun b (o : Nat) => Ptr.mem b o) sb s_
        rw [e]
        exact kd 0 _ (by simp [initWrites])
      slot := by
        have e : L.dp = d.ptr := congrArg₂ (fun b (o : Nat) => Ptr.mem b o) db d_
        rw [e]
        exact ks 48 _ (by simp [initWrites])
      tt := kd 3152 (encodePtr .null) (by simp [initWrites])
      ll16 := kd 3160 (encodePtr .null) (by simp [initWrites])
      ll4 := kd 3168 (encodePtr .null) (by simp [initWrites])
      blocks := .none ⟨rfl, rfl, rfl⟩
      talign := by rw [t]
      verbosity := kd 52 (encode 32 v) (by simp [initWrites])
      small := by
        have e : encode 8 (modeBits 8 small) = [boolByte small] := by cases small <;> rfl
        show At _ L.db (L.d + 44) [boolByte small]
        rw [← e]
        exact kd 44 _ (by simp [initWrites])
      totalIn := ⟨0, 0, ks 12 (encode 32 0) (by simp [initWrites]),
        ks 16 (encode 32 0) (by simp [initWrites])⟩
      totalOut := ⟨0, 0, ks 36 (encode 32 0) (by simp [initWrites]),
        ks 40 (encode 32 0) (by simp [initWrites])⟩
      ttArr := fun e => by cases e
      llArr := fun e => by cases e
      ll4Arr := fun e => by cases e
      llApart := fun e => by cases e
      heapD := heapD
      heapS := heapS
      context := usable }
  refine Handle.of_parsing ?_ rfl
  refine
    { base := base
      state := kd 8 (encode 32 10) (by simp [initWrites])
      combined := rfl
      inv := inv_startState small ByteArray.empty 0 0 (Nat.le_refl _) (Nat.zero_le _) (by omega) {}
      resume := ⟨default, ?_⟩ }
  refine
    { currBlockNo := kd 48 (encode 32 0) (by simp [initWrites])
      combinedCRC := kd 3188 (encode 32 0) (by simp [initWrites])
      buff := kd 32 (encode 32 0) (by simp [initWrites])
      live := kd 36 (encode 32 0) (by simp [initWrites])
      ll4Bits := fun e => by cases e
      body := ?_
      saved := fun c => absurd rfl c }
  refine
    { allocator := fun _ => ⟨callback 56 _ (Or.inl rfl) allocator.alloc,
        callback 72 _ (Or.inr rfl) allocator.context, usable⟩
      level := fun c => ?_, blockCrc := fun c => ?_, randomised := fun c => ?_,
        origPtr := fun c => ?_, combinedCrc := fun c => ?_, map1 := fun c => ?_,
        map2 := fun c => ?_, seqToUnseq := fun c => ?_, nInUse := fun c => ?_,
        nGroups := fun c => ?_, nSelectors := fun c => ?_, selectorMtf := fun c => ?_,
        selector := fun c => ?_, coding := fun c => ?_, row := fun c => ?_,
        symbols := fun c => ?_, run := fun c => ?_, zvec := fun c => ?_ }
  all_goals
    dsimp only [initialState, Machine.State.init] at c
    exact absurd c (by decide)

end Bzip2.Bridge.Fn.BZ2_bzDecompress

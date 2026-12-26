import fn.BZ2_decompress.StateArm

/-!
# The entry and the common exit

A call starts in `bb` (`decompress.c:141-193`): the `alloca` of `pos`, the initialisation of the
save area at `magic1` (`bb374`), the restore of the locals and the `switch` (`bb399`).
`entry_run` takes it from there to the block of the label. Every `RETURN` goes to `bb4782`,
`save_state_and_return` (`decompress.c:619-646`): `exit_run`. `lifted_run` puts the two around
what an arm proves.

A local is restored by loading the bytes `save_*` holds, which gives it back when it is fully
defined (`Locals.reload`); `Rep` speaks only of such locals (`Rep.reload`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)

/-! ## Restoring a local -/

theorem decodeNat2_isSome : ∀ bs : List Byte, (∀ b ∈ bs, b.bits.isSome) → (decodeNat2 bs).isSome
  | [], _ => rfl
  | b :: rest, h => by
    have h1 := h b (List.mem_cons_self ..)
    have h2 := decodeNat2_isSome rest fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h2
    simp [decodeNat2, hp, hq]

theorem byteOf_bits (v d : BitVec 8) : (Byte.of v d).bits.isSome := by
  unfold Byte.of
  split
  · rfl
  · split <;> rfl

theorem decode_bytes_isSome (v : Bits 32) : (Bits.decode 32 v.bytes).isSome := by
  rw [Bits.decode, Option.isSome_map]
  refine decodeNat2_isSome _ fun b hb => ?_
  simp only [Bits.bytes, List.mem_map] at hb
  obtain ⟨i, _, rfl⟩ := hb
  split
  · exact byteOf_bits _ _
  · split
    · rfl
    · exact byteOf_bits _ _

theorem bytes_length32 (v : Bits 32) : v.bytes.length = 4 := by simp [Bits.bytes]

/-- A local as `save_*` gives it back. -/
def reloadBits (v : Bits 32) : Bits 32 := (Bits.decode 32 v.bytes).getD v

theorem decode_reload (v : Bits 32) : Bits.decode 32 v.bytes = some (reloadBits v) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (decode_bytes_isSome v)
  rw [reloadBits, hw]
  rfl

theorem reloadBits_ofBitVec (v : BitVec 32) : reloadBits (Bits.ofBitVec v) = Bits.ofBitVec v := by
  have h : Bits.decode 32 (Bits.ofBitVec v).bytes = some (Bits.ofBitVec v) := by
    rw [bytes_ofBitVec]
    exact decode_bits (Fn.BZ2_hbCreateDecodeTables.decode_encode32 v) (enc32_length v) (by decide)
  rw [reloadBits, h]
  rfl

/-- The locals after a `RETURN` and the restore of the next call. -/
def Locals.reload (x : Locals) : Locals where
  i := reloadBits x.i
  j := reloadBits x.j
  t := reloadBits x.t
  alphaSize := reloadBits x.alphaSize
  nGroups := reloadBits x.nGroups
  nSelectors := reloadBits x.nSelectors
  EOB := reloadBits x.EOB
  groupNo := reloadBits x.groupNo
  groupPos := reloadBits x.groupPos
  nextSym := reloadBits x.nextSym
  nblockMAX := reloadBits x.nblockMAX
  nblock := reloadBits x.nblock
  es := reloadBits x.es
  N := reloadBits x.N
  curr := reloadBits x.curr
  zt := reloadBits x.zt
  zn := reloadBits x.zn
  zvec := reloadBits x.zvec
  zj := reloadBits x.zj
  gSel := reloadBits x.gSel
  gMinlen := reloadBits x.gMinlen
  gLimit := x.gLimit
  gBase := x.gBase
  gPerm := x.gPerm

/-- `Rep` speaks only of locals that are fully defined, and those come back as they were. -/
theorem Rep.reload {L g pc x s m} (h : Rep L g pc x s m) : Rep L g pc x.reload s m := by
  have r : ∀ (a b : Bits 32) (v : BitVec 32), a = reloadBits b → b = Bits.ofBitVec v →
      a = Bits.ofBitVec v := fun a b v e1 e2 => by rw [e1, e2, reloadBits_ofBitVec]
  have b := h.body
  refine ⟨h.core, h.reader,
    { allocator := b.allocator,
      level := b.level, blockCrc := b.blockCrc, randomised := b.randomised, origPtr := b.origPtr,
      combinedCrc := b.combinedCrc,
      map1 := fun a => ⟨r _ _ _ rfl (b.map1 a).1, (b.map1 a).2⟩,
      map2 := fun a => ⟨r _ _ _ rfl (b.map2 a).1, r _ _ _ rfl (b.map2 a).2.1, (b.map2 a).2.2⟩,
      seqToUnseq := b.seqToUnseq,
      nInUse := fun a c => ⟨(b.nInUse a c).1, r _ _ _ rfl (b.nInUse a c).2⟩,
      nGroups := fun a c => r _ _ _ rfl (b.nGroups a c),
      nSelectors := fun a c => r _ _ _ rfl (b.nSelectors a c),
      selectorMtf := fun a =>
        ⟨r _ _ _ rfl (b.selectorMtf a).1, r _ _ _ rfl (b.selectorMtf a).2.1, (b.selectorMtf a).2.2⟩,
      selector := b.selector,
      coding := fun a c => ⟨r _ _ _ rfl (b.coding a c).1, (b.coding a c).2⟩,
      row := fun a c => ⟨r _ _ _ rfl (b.row a c).1, r _ _ _ rfl (b.row a c).2.1, (b.row a c).2.2⟩,
      symbols := fun a c => ?_,
      run := fun a => ⟨r _ _ _ rfl (b.run a).1, r _ _ _ rfl (b.run a).2⟩,
      zvec := fun a => r _ _ _ rfl (b.zvec a) }⟩
  have y := b.symbols a c
  exact
    { eob := r _ _ _ rfl y.eob, nblockMAX := r _ _ _ rfl y.nblockMAX,
      nblock := r _ _ _ rfl y.nblock, groupNo := r _ _ _ rfl y.groupNo,
      groupPos := r _ _ _ rfl y.groupPos, gSel := r _ _ _ rfl y.gSel,
      gMinlen := r _ _ _ rfl y.gMinlen, gLimit := y.gLimit, gBase := y.gBase, gPerm := y.gPerm,
      zn := r _ _ _ rfl y.zn, tables := y.tables, unzftab := y.unzftab, mtf := y.mtf, tt := y.tt,
      ll16 := y.ll16 }

/-! ## The save area -/

/-- The bytes of the save area. -/
def SaveW (L : Layout) : Nat → Nat → Prop := Bytes L.db (L.d + 64036) 108

/-- The fields of the save area with what `save_state_and_return` writes in them. -/
def saveList (x : Locals) : List (Nat × List Byte) :=
  [(64036, x.i.bytes),
   (64040, x.j.bytes),
   (64044, x.t.bytes),
   (64048, x.alphaSize.bytes),
   (64052, x.nGroups.bytes),
   (64056, x.nSelectors.bytes),
   (64060, x.EOB.bytes),
   (64064, x.groupNo.bytes),
   (64068, x.groupPos.bytes),
   (64072, x.nextSym.bytes),
   (64076, x.nblockMAX.bytes),
   (64080, x.nblock.bytes),
   (64084, x.es.bytes),
   (64088, x.N.bytes),
   (64092, x.curr.bytes),
   (64096, x.zt.bytes),
   (64100, x.zn.bytes),
   (64104, x.zvec.bytes),
   (64108, x.zj.bytes),
   (64112, x.gSel.bytes),
   (64116, x.gMinlen.bytes),
   (64120, encodePtr x.gLimit),
   (64128, encodePtr x.gBase),
   (64136, encodePtr x.gPerm)]

/-- Writes at offsets from `d`. -/
def putAll (b d : Nat) (l : List (Nat × List Byte)) (m : Mem) : Mem :=
  l.foldl (fun m p => putBytes m b (d + p.1) p.2) m

theorem reg_put (m : Mem) (b' o' : Nat) (bs : List Byte) (b o n : Nat) :
    Reg (putBytes m b' o' bs) b o n ↔ Reg m b o n := by
  refine ⟨fun ⟨obj, h, hl, hw, hs⟩ => ?_, Reg.put⟩
  rw [putBytes_get?, Option.map_eq_some_iff] at h
  obtain ⟨obj0, h0, rfl⟩ := h
  by_cases e : b = b'
  · simp only [e, ↓reduceIte, writeBytes_size] at hl hw hs
    exact ⟨obj0, e ▸ h0, hl, hw, hs⟩
  · rw [ite_eq_right e] at hl hw hs
    exact ⟨obj0, h0, hl, hw, hs⟩

theorem putAll_frame (b d lo n : Nat) : ∀ (l : List (Nat × List Byte)) (m : Mem),
    (∀ p ∈ l, lo ≤ p.1 ∧ p.1 + p.2.length ≤ lo + n) →
    Frame (Bytes b (d + lo) n) m (putAll b d l m)
  | [], m, _ => Frame.refl _ _
  | p :: l, m, h => by
    have hp := h p (List.mem_cons_self ..)
    have h1 : Frame (Bytes b (d + lo) n) m (putBytes m b (d + p.1) p.2) :=
      (Frame.refl _ _).put fun k k1 k2 => ⟨rfl, by omega, by omega⟩
    exact h1.trans (putAll_frame b d lo n l _ fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem putAll_keep (b d o : Nat) (bs : List Byte) : ∀ (l : List (Nat × List Byte)) (m : Mem),
    At m b (d + o) bs → (∀ q ∈ l, o + bs.length ≤ q.1) → At (putAll b d l m) b (d + o) bs
  | [], _, h, _ => h
  | q :: l, m, h, hq => by
    have h1 := hq q (List.mem_cons_self ..)
    exact putAll_keep b d o bs l _ (h.put (Or.inr (Or.inl (by omega))))
      fun r hr => hq r (List.mem_cons_of_mem _ hr)

theorem putAll_at (b d n : Nat) : ∀ (l : List (Nat × List Byte)) (m : Mem), Reg m b d n →
    (∀ p ∈ l, p.1 + p.2.length ≤ n) → l.Pairwise (fun p q => p.1 + p.2.length ≤ q.1) →
    ∀ p ∈ l, At (putAll b d l m) b (d + p.1) p.2
  | [], _, _, _, _, p, hp => by cases hp
  | q :: l, m, hr, hn, hs, p, hp => by
    rw [List.pairwise_cons] at hs
    have h1 := hn q (List.mem_cons_self ..)
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine putAll_keep b d p.1 p.2 l _ ?_ hs.1
      exact at_put (hr.sub (o' := d + p.1) (n' := p.2.length) (by omega) (by omega)) (le_refl _)
    · exact putAll_at b d n l _ hr.put (fun r hr' => hn r (List.mem_cons_of_mem _ hr')) hs.2 p hp'

/-- The save area after it is written with `x`. -/
theorem saved_putAll {L : Layout} {x : Locals} {m : Mem} (h : Reg m L.db L.d 64144) :
    Saved L x (putAll L.db L.d (saveList x) m) ∧
      Frame (SaveW L) m (putAll L.db L.d (saveList x) m) := by
  have hn : ∀ p ∈ saveList x, 64036 ≤ p.1 ∧ p.1 + p.2.length ≤ 64036 + 108 := by
    simp [saveList, bytes_length32, encodePtr_length]
  have hs : (saveList x).Pairwise (fun p q => p.1 + p.2.length ≤ q.1) := by
    simp [saveList, bytes_length32, encodePtr_length, List.pairwise_cons]
  have a := putAll_at L.db L.d 64144 (saveList x) m h
    (fun p hp => le_trans (hn p hp).2 (by omega)) hs
  refine ⟨?_, putAll_frame L.db L.d 64036 108 _ m hn⟩
  exact
    { i := a (64036, x.i.bytes) (by simp [saveList]),
      j := a (64040, x.j.bytes) (by simp [saveList]),
      t := a (64044, x.t.bytes) (by simp [saveList]),
      alphaSize := a (64048, x.alphaSize.bytes) (by simp [saveList]),
      nGroups := a (64052, x.nGroups.bytes) (by simp [saveList]),
      nSelectors := a (64056, x.nSelectors.bytes) (by simp [saveList]),
      EOB := a (64060, x.EOB.bytes) (by simp [saveList]),
      groupNo := a (64064, x.groupNo.bytes) (by simp [saveList]),
      groupPos := a (64068, x.groupPos.bytes) (by simp [saveList]),
      nextSym := a (64072, x.nextSym.bytes) (by simp [saveList]),
      nblockMAX := a (64076, x.nblockMAX.bytes) (by simp [saveList]),
      nblock := a (64080, x.nblock.bytes) (by simp [saveList]),
      es := a (64084, x.es.bytes) (by simp [saveList]),
      N := a (64088, x.N.bytes) (by simp [saveList]),
      curr := a (64092, x.curr.bytes) (by simp [saveList]),
      zt := a (64096, x.zt.bytes) (by simp [saveList]),
      zn := a (64100, x.zn.bytes) (by simp [saveList]),
      zvec := a (64104, x.zvec.bytes) (by simp [saveList]),
      zj := a (64108, x.zj.bytes) (by simp [saveList]),
      gSel := a (64112, x.gSel.bytes) (by simp [saveList]),
      gMinlen := a (64116, x.gMinlen.bytes) (by simp [saveList]),
      gLimit := a (64120, encodePtr x.gLimit) (by simp [saveList]),
      gBase := a (64128, encodePtr x.gBase) (by simp [saveList]),
      gPerm := a (64136, encodePtr x.gPerm) (by simp [saveList]) }

theorem run_then {α β : Type} {a : M α} {f : α → M β} {m m' : Mem} {v : α} {r : Except Stop (β × Mem)}
    (h : a.run m = .ok (v, m')) (k : (f v).run m' = r) : (a >>= f).run m = r := by
  rw [run_bind, h]
  exact k

theorem run_storeBits {m : Mem} {b o n k a : Nat} {z : Int} (h : Reg m b o n) (v : Bits 32)
    (hz : z = (k : Int)) (h0 : o ≤ k) (h1 : k + 4 ≤ o + n) (ha : k % a = 0) :
    (store v (.mem b z) a).run m = .ok ((), putBytes m b k v.bytes) := by
  rw [run_store_bits]
  exact run_storeBytes' h hz h0 (by rw [bytes_length32]; exact h1) ha

/-! ## The common exit -/

/-- The common exit keeps what the cleanup needs. -/
theorem Failed.save {L s m m'} (h : Failed L s m) (F : Frame (SaveW L) m m') : Failed L s m' :=
  h.frame F fun k ⟨_, _, _⟩ => by omega

/-- **`save_state_and_return`** (`decompress.c:619-646`): two blocks, the locals in `save_*`,
and `retVal`. -/
theorem exit_run (E : Env) (L : Layout) (x : Locals) (ret : BitVec 32) (m : Mem)
    (hD : Reg m L.db L.d 64144) (hal : L.d % 8 = 0) :
    ∃ m', Frame (SaveW L) m m' ∧ Saved L x m' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (exitBlock L x ret)).run m =
        .ok (Bits.ofBitVec ret, m') := by
  obtain ⟨hs, hf⟩ := saved_putAll (x := x) hD
  refine ⟨_, hf, hs, fun fuel => ?_⟩
  have g0 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64036]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64036), m') := fun m' h =>
    run_gep1 h 64036 (by omega) (by omega) (by omega) (by omega)
  have s0 : ∀ m', Reg m' L.db L.d 64144 → (store x.i (.mem L.db ((L.d : Int) + 64036)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64036) (x.i).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64036) h _ (by omega) (by omega) (by omega) (by omega)
  have g1 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64040]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64040), m') := fun m' h =>
    run_gep1 h 64040 (by omega) (by omega) (by omega) (by omega)
  have s1 : ∀ m', Reg m' L.db L.d 64144 → (store x.j (.mem L.db ((L.d : Int) + 64040)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64040) (x.j).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64040) h _ (by omega) (by omega) (by omega) (by omega)
  have g2 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64044]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64044), m') := fun m' h =>
    run_gep1 h 64044 (by omega) (by omega) (by omega) (by omega)
  have s2 : ∀ m', Reg m' L.db L.d 64144 → (store x.t (.mem L.db ((L.d : Int) + 64044)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64044) (x.t).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64044) h _ (by omega) (by omega) (by omega) (by omega)
  have g3 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64048]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64048), m') := fun m' h =>
    run_gep1 h 64048 (by omega) (by omega) (by omega) (by omega)
  have s3 : ∀ m', Reg m' L.db L.d 64144 → (store x.alphaSize (.mem L.db ((L.d : Int) + 64048)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64048) (x.alphaSize).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64048) h _ (by omega) (by omega) (by omega) (by omega)
  have g4 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64052]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64052), m') := fun m' h =>
    run_gep1 h 64052 (by omega) (by omega) (by omega) (by omega)
  have s4 : ∀ m', Reg m' L.db L.d 64144 → (store x.nGroups (.mem L.db ((L.d : Int) + 64052)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64052) (x.nGroups).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64052) h _ (by omega) (by omega) (by omega) (by omega)
  have g5 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64056]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64056), m') := fun m' h =>
    run_gep1 h 64056 (by omega) (by omega) (by omega) (by omega)
  have s5 : ∀ m', Reg m' L.db L.d 64144 → (store x.nSelectors (.mem L.db ((L.d : Int) + 64056)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64056) (x.nSelectors).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64056) h _ (by omega) (by omega) (by omega) (by omega)
  have g6 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64060]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64060), m') := fun m' h =>
    run_gep1 h 64060 (by omega) (by omega) (by omega) (by omega)
  have s6 : ∀ m', Reg m' L.db L.d 64144 → (store x.EOB (.mem L.db ((L.d : Int) + 64060)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64060) (x.EOB).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64060) h _ (by omega) (by omega) (by omega) (by omega)
  have g7 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64064]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64064), m') := fun m' h =>
    run_gep1 h 64064 (by omega) (by omega) (by omega) (by omega)
  have s7 : ∀ m', Reg m' L.db L.d 64144 → (store x.groupNo (.mem L.db ((L.d : Int) + 64064)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64064) (x.groupNo).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64064) h _ (by omega) (by omega) (by omega) (by omega)
  have g8 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64068]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64068), m') := fun m' h =>
    run_gep1 h 64068 (by omega) (by omega) (by omega) (by omega)
  have s8 : ∀ m', Reg m' L.db L.d 64144 → (store x.groupPos (.mem L.db ((L.d : Int) + 64068)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64068) (x.groupPos).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64068) h _ (by omega) (by omega) (by omega) (by omega)
  have g9 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64072]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64072), m') := fun m' h =>
    run_gep1 h 64072 (by omega) (by omega) (by omega) (by omega)
  have s9 : ∀ m', Reg m' L.db L.d 64144 → (store x.nextSym (.mem L.db ((L.d : Int) + 64072)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64072) (x.nextSym).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64072) h _ (by omega) (by omega) (by omega) (by omega)
  have g10 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64076]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64076), m') := fun m' h =>
    run_gep1 h 64076 (by omega) (by omega) (by omega) (by omega)
  have s10 : ∀ m', Reg m' L.db L.d 64144 → (store x.nblockMAX (.mem L.db ((L.d : Int) + 64076)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64076) (x.nblockMAX).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64076) h _ (by omega) (by omega) (by omega) (by omega)
  have g11 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64080]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64080), m') := fun m' h =>
    run_gep1 h 64080 (by omega) (by omega) (by omega) (by omega)
  have s11 : ∀ m', Reg m' L.db L.d 64144 → (store x.nblock (.mem L.db ((L.d : Int) + 64080)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64080) (x.nblock).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64080) h _ (by omega) (by omega) (by omega) (by omega)
  have g12 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64084]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64084), m') := fun m' h =>
    run_gep1 h 64084 (by omega) (by omega) (by omega) (by omega)
  have s12 : ∀ m', Reg m' L.db L.d 64144 → (store x.es (.mem L.db ((L.d : Int) + 64084)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64084) (x.es).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64084) h _ (by omega) (by omega) (by omega) (by omega)
  have g13 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64088]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64088), m') := fun m' h =>
    run_gep1 h 64088 (by omega) (by omega) (by omega) (by omega)
  have s13 : ∀ m', Reg m' L.db L.d 64144 → (store x.N (.mem L.db ((L.d : Int) + 64088)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64088) (x.N).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64088) h _ (by omega) (by omega) (by omega) (by omega)
  have g14 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64092]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64092), m') := fun m' h =>
    run_gep1 h 64092 (by omega) (by omega) (by omega) (by omega)
  have s14 : ∀ m', Reg m' L.db L.d 64144 → (store x.curr (.mem L.db ((L.d : Int) + 64092)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64092) (x.curr).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64092) h _ (by omega) (by omega) (by omega) (by omega)
  have g15 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64096]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64096), m') := fun m' h =>
    run_gep1 h 64096 (by omega) (by omega) (by omega) (by omega)
  have s15 : ∀ m', Reg m' L.db L.d 64144 → (store x.zt (.mem L.db ((L.d : Int) + 64096)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64096) (x.zt).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64096) h _ (by omega) (by omega) (by omega) (by omega)
  have g16 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64100]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64100), m') := fun m' h =>
    run_gep1 h 64100 (by omega) (by omega) (by omega) (by omega)
  have s16 : ∀ m', Reg m' L.db L.d 64144 → (store x.zn (.mem L.db ((L.d : Int) + 64100)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64100) (x.zn).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64100) h _ (by omega) (by omega) (by omega) (by omega)
  have g17 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64104]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64104), m') := fun m' h =>
    run_gep1 h 64104 (by omega) (by omega) (by omega) (by omega)
  have s17 : ∀ m', Reg m' L.db L.d 64144 → (store x.zvec (.mem L.db ((L.d : Int) + 64104)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64104) (x.zvec).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64104) h _ (by omega) (by omega) (by omega) (by omega)
  have g18 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64108]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64108), m') := fun m' h =>
    run_gep1 h 64108 (by omega) (by omega) (by omega) (by omega)
  have s18 : ∀ m', Reg m' L.db L.d 64144 → (store x.zj (.mem L.db ((L.d : Int) + 64108)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64108) (x.zj).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64108) h _ (by omega) (by omega) (by omega) (by omega)
  have g19 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64112]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64112), m') := fun m' h =>
    run_gep1 h 64112 (by omega) (by omega) (by omega) (by omega)
  have s19 : ∀ m', Reg m' L.db L.d 64144 → (store x.gSel (.mem L.db ((L.d : Int) + 64112)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64112) (x.gSel).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64112) h _ (by omega) (by omega) (by omega) (by omega)
  have g20 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64116]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64116), m') := fun m' h =>
    run_gep1 h 64116 (by omega) (by omega) (by omega) (by omega)
  have s20 : ∀ m', Reg m' L.db L.d 64144 → (store x.gMinlen (.mem L.db ((L.d : Int) + 64116)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64116) (x.gMinlen).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64116) h _ (by omega) (by omega) (by omega) (by omega)
  have g21 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64120]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64120), m') := fun m' h =>
    run_gep1 h 64120 (by omega) (by omega) (by omega) (by omega)
  have s21 : ∀ m', Reg m' L.db L.d 64144 → (storePtr x.gLimit (.mem L.db ((L.d : Int) + 64120)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64120) (encodePtr x.gLimit)) := fun m' h =>
    run_storePtr' (k := L.d + 64120) h (by omega) (by omega) (by omega) (by omega)
  have g22 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64128]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64128), m') := fun m' h =>
    run_gep1 h 64128 (by omega) (by omega) (by omega) (by omega)
  have s22 : ∀ m', Reg m' L.db L.d 64144 → (storePtr x.gBase (.mem L.db ((L.d : Int) + 64128)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64128) (encodePtr x.gBase)) := fun m' h =>
    run_storePtr' (k := L.d + 64128) h (by omega) (by omega) (by omega) (by omega)
  have g23 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64136]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64136), m') := fun m' h =>
    run_gep1 h 64136 (by omega) (by omega) (by omega) (by omega)
  have s23 : ∀ m', Reg m' L.db L.d 64144 → (storePtr x.gPerm (.mem L.db ((L.d : Int) + 64136)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64136) (encodePtr x.gPerm)) := fun m' h =>
    run_storePtr' (k := L.d + 64136) h (by omega) (by omega) (by omega) (by omega)
  have h1 : (step E (exitBlock L x ret)).run m =
      .ok (.jump (.g2 (.bb4807 (Bits.ofBitVec ret))), putAll L.db L.d (saveList x) m) := by
    show (bb4782 E x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
      x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i (Bits.ofBitVec ret) L.dp x.zt).run m = _
    simp only [putAll, saveList, List.foldl_cons, List.foldl_nil]
    unfold bb4782
    refine run_then (g0 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s0 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g1 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s1 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g2 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s2 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g3 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s3 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g4 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s4 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g5 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s5 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g6 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s6 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g7 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s7 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g8 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s8 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g9 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s9 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g10 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s10 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g11 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s11 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g12 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s12 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g13 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s13 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g14 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s14 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g15 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s15 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g16 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s16 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g17 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s17 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g18 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s18 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g19 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s19 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g20 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s20 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g21 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s21 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g22 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s22 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (g23 _ (by simpa only [reg_put] using hD)) ?_
    refine run_then (s23 _ (by simpa only [reg_put] using hD)) ?_
    rfl
  rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, h1]
  simp only [ok_bind]
  rw [run_step_succ]
  rfl

/-- The locals of a new stream: `decompress.c:142-165`. -/
def Locals.zero : Locals where
  i := Bits.ofBitVec (0 : BitVec 32)
  j := Bits.ofBitVec (0 : BitVec 32)
  t := Bits.ofBitVec (0 : BitVec 32)
  alphaSize := Bits.ofBitVec (0 : BitVec 32)
  nGroups := Bits.ofBitVec (0 : BitVec 32)
  nSelectors := Bits.ofBitVec (0 : BitVec 32)
  EOB := Bits.ofBitVec (0 : BitVec 32)
  groupNo := Bits.ofBitVec (0 : BitVec 32)
  groupPos := Bits.ofBitVec (0 : BitVec 32)
  nextSym := Bits.ofBitVec (0 : BitVec 32)
  nblockMAX := Bits.ofBitVec (0 : BitVec 32)
  nblock := Bits.ofBitVec (0 : BitVec 32)
  es := Bits.ofBitVec (0 : BitVec 32)
  N := Bits.ofBitVec (0 : BitVec 32)
  curr := Bits.ofBitVec (0 : BitVec 32)
  zt := Bits.ofBitVec (0 : BitVec 32)
  zn := Bits.ofBitVec (0 : BitVec 32)
  zvec := Bits.ofBitVec (0 : BitVec 32)
  zj := Bits.ofBitVec (0 : BitVec 32)
  gSel := Bits.ofBitVec (0 : BitVec 32)
  gMinlen := Bits.ofBitVec (0 : BitVec 32)
  gLimit := .null
  gBase := .null
  gPerm := .null

/-- The initialisation of the save area (`decompress.c:141-166`, `bb374`). -/
theorem init_save (E : Env) (L : Layout) (m : Mem) (hD : Reg m L.db L.d 64144)
    (hal : L.d % 8 = 0) :
    (step E (.g0 (.bb374 L.dp L.pp L.sp))).run m =
      .ok (.jump (.g0 (.bb399 L.dp L.pp L.sp)), putAll L.db L.d (saveList Locals.zero) m) := by
  have g0 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64036]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64036), m') := fun m' h =>
    run_gep1 h 64036 (by omega) (by omega) (by omega) (by omega)
  have s0 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64036)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64036) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64036) h _ (by omega) (by omega) (by omega) (by omega)
  have g1 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64040]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64040), m') := fun m' h =>
    run_gep1 h 64040 (by omega) (by omega) (by omega) (by omega)
  have s1 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64040)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64040) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64040) h _ (by omega) (by omega) (by omega) (by omega)
  have g2 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64044]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64044), m') := fun m' h =>
    run_gep1 h 64044 (by omega) (by omega) (by omega) (by omega)
  have s2 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64044)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64044) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64044) h _ (by omega) (by omega) (by omega) (by omega)
  have g3 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64048]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64048), m') := fun m' h =>
    run_gep1 h 64048 (by omega) (by omega) (by omega) (by omega)
  have s3 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64048)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64048) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64048) h _ (by omega) (by omega) (by omega) (by omega)
  have g4 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64052]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64052), m') := fun m' h =>
    run_gep1 h 64052 (by omega) (by omega) (by omega) (by omega)
  have s4 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64052)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64052) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64052) h _ (by omega) (by omega) (by omega) (by omega)
  have g5 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64056]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64056), m') := fun m' h =>
    run_gep1 h 64056 (by omega) (by omega) (by omega) (by omega)
  have s5 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64056)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64056) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64056) h _ (by omega) (by omega) (by omega) (by omega)
  have g6 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64060]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64060), m') := fun m' h =>
    run_gep1 h 64060 (by omega) (by omega) (by omega) (by omega)
  have s6 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64060)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64060) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64060) h _ (by omega) (by omega) (by omega) (by omega)
  have g7 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64064]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64064), m') := fun m' h =>
    run_gep1 h 64064 (by omega) (by omega) (by omega) (by omega)
  have s7 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64064)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64064) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64064) h _ (by omega) (by omega) (by omega) (by omega)
  have g8 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64068]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64068), m') := fun m' h =>
    run_gep1 h 64068 (by omega) (by omega) (by omega) (by omega)
  have s8 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64068)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64068) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64068) h _ (by omega) (by omega) (by omega) (by omega)
  have g9 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64072]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64072), m') := fun m' h =>
    run_gep1 h 64072 (by omega) (by omega) (by omega) (by omega)
  have s9 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64072)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64072) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64072) h _ (by omega) (by omega) (by omega) (by omega)
  have g10 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64076]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64076), m') := fun m' h =>
    run_gep1 h 64076 (by omega) (by omega) (by omega) (by omega)
  have s10 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64076)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64076) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64076) h _ (by omega) (by omega) (by omega) (by omega)
  have g11 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64080]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64080), m') := fun m' h =>
    run_gep1 h 64080 (by omega) (by omega) (by omega) (by omega)
  have s11 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64080)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64080) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64080) h _ (by omega) (by omega) (by omega) (by omega)
  have g12 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64084]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64084), m') := fun m' h =>
    run_gep1 h 64084 (by omega) (by omega) (by omega) (by omega)
  have s12 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64084)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64084) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64084) h _ (by omega) (by omega) (by omega) (by omega)
  have g13 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64088]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64088), m') := fun m' h =>
    run_gep1 h 64088 (by omega) (by omega) (by omega) (by omega)
  have s13 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64088)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64088) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64088) h _ (by omega) (by omega) (by omega) (by omega)
  have g14 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64092]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64092), m') := fun m' h =>
    run_gep1 h 64092 (by omega) (by omega) (by omega) (by omega)
  have s14 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64092)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64092) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64092) h _ (by omega) (by omega) (by omega) (by omega)
  have g15 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64096]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64096), m') := fun m' h =>
    run_gep1 h 64096 (by omega) (by omega) (by omega) (by omega)
  have s15 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64096)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64096) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64096) h _ (by omega) (by omega) (by omega) (by omega)
  have g16 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64100]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64100), m') := fun m' h =>
    run_gep1 h 64100 (by omega) (by omega) (by omega) (by omega)
  have s16 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64100)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64100) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64100) h _ (by omega) (by omega) (by omega) (by omega)
  have g17 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64104]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64104), m') := fun m' h =>
    run_gep1 h 64104 (by omega) (by omega) (by omega) (by omega)
  have s17 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64104)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64104) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64104) h _ (by omega) (by omega) (by omega) (by omega)
  have g18 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64108]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64108), m') := fun m' h =>
    run_gep1 h 64108 (by omega) (by omega) (by omega) (by omega)
  have s18 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64108)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64108) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64108) h _ (by omega) (by omega) (by omega) (by omega)
  have g19 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64112]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64112), m') := fun m' h =>
    run_gep1 h 64112 (by omega) (by omega) (by omega) (by omega)
  have s19 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64112)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64112) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64112) h _ (by omega) (by omega) (by omega) (by omega)
  have g20 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64116]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64116), m') := fun m' h =>
    run_gep1 h 64116 (by omega) (by omega) (by omega) (by omega)
  have s20 : ∀ m', Reg m' L.db L.d 64144 → (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 64116)) 4).run m' =
      .ok ((), putBytes m' L.db (L.d + 64116) ((Bits.ofBitVec (0 : BitVec 32))).bytes) := fun m' h =>
    run_storeBits (k := L.d + 64116) h _ (by omega) (by omega) (by omega) (by omega)
  have g21 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64120]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64120), m') := fun m' h =>
    run_gep1 h 64120 (by omega) (by omega) (by omega) (by omega)
  have s21 : ∀ m', Reg m' L.db L.d 64144 → (storePtr Ptr.null (.mem L.db ((L.d : Int) + 64120)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64120) (encodePtr Ptr.null)) := fun m' h =>
    run_storePtr' (k := L.d + 64120) h (by omega) (by omega) (by omega) (by omega)
  have g22 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64128]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64128), m') := fun m' h =>
    run_gep1 h 64128 (by omega) (by omega) (by omega) (by omega)
  have s22 : ∀ m', Reg m' L.db L.d 64144 → (storePtr Ptr.null (.mem L.db ((L.d : Int) + 64128)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64128) (encodePtr Ptr.null)) := fun m' h =>
    run_storePtr' (k := L.d + 64128) h (by omega) (by omega) (by omega) (by omega)
  have g23 : ∀ m', Reg m' L.db L.d 64144 → (gep L.dp [64136]).run m' =
      .ok (.mem L.db ((L.d : Int) + 64136), m') := fun m' h =>
    run_gep1 h 64136 (by omega) (by omega) (by omega) (by omega)
  have s23 : ∀ m', Reg m' L.db L.d 64144 → (storePtr Ptr.null (.mem L.db ((L.d : Int) + 64136)) 8).run m' =
      .ok ((), putBytes m' L.db (L.d + 64136) (encodePtr Ptr.null)) := fun m' h =>
    run_storePtr' (k := L.d + 64136) h (by omega) (by omega) (by omega) (by omega)
  show (bb374 E L.dp L.pp L.sp).run m = _
  simp only [putAll, saveList, Locals.zero, List.foldl_cons, List.foldl_nil]
  unfold bb374
  refine run_then (g0 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s0 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g1 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s1 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g2 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s2 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g3 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s3 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g4 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s4 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g5 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s5 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g6 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s6 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g7 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s7 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g8 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s8 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g9 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s9 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g10 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s10 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g11 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s11 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g12 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s12 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g13 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s13 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g14 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s14 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g15 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s15 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g16 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s16 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g17 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s17 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g18 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s18 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g19 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s19 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g20 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s20 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g21 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s21 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g22 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s22 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (g23 _ (by simpa only [reg_put] using hD)) ?_
  refine run_then (s23 _ (by simpa only [reg_put] using hD)) ?_
  rfl

theorem run_load32_bits {m : Mem} {b o n k a : Nat} {z : Int} {bs : List Byte} {v : Bits 32}
    (h : Reg m b o n) (hz : z = (k : Int)) (hat : At m b k bs) (hl : bs.length = 4)
    (hv : Bits.decode 32 bs = some v) (ha : k % a = 0) :
    (load 32 (.mem b z) a).run m = .ok (v, m) := by
  obtain ⟨obj, hb, hlv, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb' hz
  rw [hl] at hs hr
  refine run_load_bits (b := b) (o := k) (obj := obj) ?_ ?_
  · have := run_access (n := 4) (align := a) hb hlv (o := (k : Int)) (Int.natCast_nonneg _)
      (by omega) (by omega)
    simpa using this
  · rw [show (32 / 8 : Nat) = 4 from rfl, hr]
    exact hv

/-- **The restore and the `switch`** (`decompress.c:167-195`, `bb399`). -/
theorem restore_run (E : Env) (L : Layout) (x : Locals) (pc : Pc) (m : Mem)
    (hD : Reg m L.db L.d 64144) (hal : L.d % 8 = 0) (h : Saved L x m)
    (hstate : At m L.db (L.d + 8) (encode 32 (pcCode pc))) :
    (step E (.g0 (.bb399 L.dp L.pp L.sp))).run m =
      .ok (.jump (labelBlock L x.reload pc), m) := by
  have g0 : (gep L.dp [64036]).run m = .ok (.mem L.db ((L.d : Int) + 64036), m) :=
    run_gep1 hD 64036 (by omega) (by omega) (by omega) (by omega)
  have l0 : (load 32 (.mem L.db ((L.d : Int) + 64036)) 4).run m = .ok (reloadBits x.i, m) :=
    run_load32_bits (k := L.d + 64036) hD (by omega) h.i (bytes_length32 _) (decode_reload _) (by omega)
  have g1 : (gep L.dp [64040]).run m = .ok (.mem L.db ((L.d : Int) + 64040), m) :=
    run_gep1 hD 64040 (by omega) (by omega) (by omega) (by omega)
  have l1 : (load 32 (.mem L.db ((L.d : Int) + 64040)) 8).run m = .ok (reloadBits x.j, m) :=
    run_load32_bits (k := L.d + 64040) hD (by omega) h.j (bytes_length32 _) (decode_reload _) (by omega)
  have g2 : (gep L.dp [64044]).run m = .ok (.mem L.db ((L.d : Int) + 64044), m) :=
    run_gep1 hD 64044 (by omega) (by omega) (by omega) (by omega)
  have l2 : (load 32 (.mem L.db ((L.d : Int) + 64044)) 4).run m = .ok (reloadBits x.t, m) :=
    run_load32_bits (k := L.d + 64044) hD (by omega) h.t (bytes_length32 _) (decode_reload _) (by omega)
  have g3 : (gep L.dp [64048]).run m = .ok (.mem L.db ((L.d : Int) + 64048), m) :=
    run_gep1 hD 64048 (by omega) (by omega) (by omega) (by omega)
  have l3 : (load 32 (.mem L.db ((L.d : Int) + 64048)) 8).run m = .ok (reloadBits x.alphaSize, m) :=
    run_load32_bits (k := L.d + 64048) hD (by omega) h.alphaSize (bytes_length32 _) (decode_reload _) (by omega)
  have g4 : (gep L.dp [64052]).run m = .ok (.mem L.db ((L.d : Int) + 64052), m) :=
    run_gep1 hD 64052 (by omega) (by omega) (by omega) (by omega)
  have l4 : (load 32 (.mem L.db ((L.d : Int) + 64052)) 4).run m = .ok (reloadBits x.nGroups, m) :=
    run_load32_bits (k := L.d + 64052) hD (by omega) h.nGroups (bytes_length32 _) (decode_reload _) (by omega)
  have g5 : (gep L.dp [64056]).run m = .ok (.mem L.db ((L.d : Int) + 64056), m) :=
    run_gep1 hD 64056 (by omega) (by omega) (by omega) (by omega)
  have l5 : (load 32 (.mem L.db ((L.d : Int) + 64056)) 8).run m = .ok (reloadBits x.nSelectors, m) :=
    run_load32_bits (k := L.d + 64056) hD (by omega) h.nSelectors (bytes_length32 _) (decode_reload _) (by omega)
  have g6 : (gep L.dp [64060]).run m = .ok (.mem L.db ((L.d : Int) + 64060), m) :=
    run_gep1 hD 64060 (by omega) (by omega) (by omega) (by omega)
  have l6 : (load 32 (.mem L.db ((L.d : Int) + 64060)) 4).run m = .ok (reloadBits x.EOB, m) :=
    run_load32_bits (k := L.d + 64060) hD (by omega) h.EOB (bytes_length32 _) (decode_reload _) (by omega)
  have g7 : (gep L.dp [64064]).run m = .ok (.mem L.db ((L.d : Int) + 64064), m) :=
    run_gep1 hD 64064 (by omega) (by omega) (by omega) (by omega)
  have l7 : (load 32 (.mem L.db ((L.d : Int) + 64064)) 8).run m = .ok (reloadBits x.groupNo, m) :=
    run_load32_bits (k := L.d + 64064) hD (by omega) h.groupNo (bytes_length32 _) (decode_reload _) (by omega)
  have g8 : (gep L.dp [64068]).run m = .ok (.mem L.db ((L.d : Int) + 64068), m) :=
    run_gep1 hD 64068 (by omega) (by omega) (by omega) (by omega)
  have l8 : (load 32 (.mem L.db ((L.d : Int) + 64068)) 4).run m = .ok (reloadBits x.groupPos, m) :=
    run_load32_bits (k := L.d + 64068) hD (by omega) h.groupPos (bytes_length32 _) (decode_reload _) (by omega)
  have g9 : (gep L.dp [64072]).run m = .ok (.mem L.db ((L.d : Int) + 64072), m) :=
    run_gep1 hD 64072 (by omega) (by omega) (by omega) (by omega)
  have l9 : (load 32 (.mem L.db ((L.d : Int) + 64072)) 8).run m = .ok (reloadBits x.nextSym, m) :=
    run_load32_bits (k := L.d + 64072) hD (by omega) h.nextSym (bytes_length32 _) (decode_reload _) (by omega)
  have g10 : (gep L.dp [64076]).run m = .ok (.mem L.db ((L.d : Int) + 64076), m) :=
    run_gep1 hD 64076 (by omega) (by omega) (by omega) (by omega)
  have l10 : (load 32 (.mem L.db ((L.d : Int) + 64076)) 4).run m = .ok (reloadBits x.nblockMAX, m) :=
    run_load32_bits (k := L.d + 64076) hD (by omega) h.nblockMAX (bytes_length32 _) (decode_reload _) (by omega)
  have g11 : (gep L.dp [64080]).run m = .ok (.mem L.db ((L.d : Int) + 64080), m) :=
    run_gep1 hD 64080 (by omega) (by omega) (by omega) (by omega)
  have l11 : (load 32 (.mem L.db ((L.d : Int) + 64080)) 8).run m = .ok (reloadBits x.nblock, m) :=
    run_load32_bits (k := L.d + 64080) hD (by omega) h.nblock (bytes_length32 _) (decode_reload _) (by omega)
  have g12 : (gep L.dp [64084]).run m = .ok (.mem L.db ((L.d : Int) + 64084), m) :=
    run_gep1 hD 64084 (by omega) (by omega) (by omega) (by omega)
  have l12 : (load 32 (.mem L.db ((L.d : Int) + 64084)) 4).run m = .ok (reloadBits x.es, m) :=
    run_load32_bits (k := L.d + 64084) hD (by omega) h.es (bytes_length32 _) (decode_reload _) (by omega)
  have g13 : (gep L.dp [64088]).run m = .ok (.mem L.db ((L.d : Int) + 64088), m) :=
    run_gep1 hD 64088 (by omega) (by omega) (by omega) (by omega)
  have l13 : (load 32 (.mem L.db ((L.d : Int) + 64088)) 8).run m = .ok (reloadBits x.N, m) :=
    run_load32_bits (k := L.d + 64088) hD (by omega) h.N (bytes_length32 _) (decode_reload _) (by omega)
  have g14 : (gep L.dp [64092]).run m = .ok (.mem L.db ((L.d : Int) + 64092), m) :=
    run_gep1 hD 64092 (by omega) (by omega) (by omega) (by omega)
  have l14 : (load 32 (.mem L.db ((L.d : Int) + 64092)) 4).run m = .ok (reloadBits x.curr, m) :=
    run_load32_bits (k := L.d + 64092) hD (by omega) h.curr (bytes_length32 _) (decode_reload _) (by omega)
  have g15 : (gep L.dp [64096]).run m = .ok (.mem L.db ((L.d : Int) + 64096), m) :=
    run_gep1 hD 64096 (by omega) (by omega) (by omega) (by omega)
  have l15 : (load 32 (.mem L.db ((L.d : Int) + 64096)) 8).run m = .ok (reloadBits x.zt, m) :=
    run_load32_bits (k := L.d + 64096) hD (by omega) h.zt (bytes_length32 _) (decode_reload _) (by omega)
  have g16 : (gep L.dp [64100]).run m = .ok (.mem L.db ((L.d : Int) + 64100), m) :=
    run_gep1 hD 64100 (by omega) (by omega) (by omega) (by omega)
  have l16 : (load 32 (.mem L.db ((L.d : Int) + 64100)) 4).run m = .ok (reloadBits x.zn, m) :=
    run_load32_bits (k := L.d + 64100) hD (by omega) h.zn (bytes_length32 _) (decode_reload _) (by omega)
  have g17 : (gep L.dp [64104]).run m = .ok (.mem L.db ((L.d : Int) + 64104), m) :=
    run_gep1 hD 64104 (by omega) (by omega) (by omega) (by omega)
  have l17 : (load 32 (.mem L.db ((L.d : Int) + 64104)) 8).run m = .ok (reloadBits x.zvec, m) :=
    run_load32_bits (k := L.d + 64104) hD (by omega) h.zvec (bytes_length32 _) (decode_reload _) (by omega)
  have g18 : (gep L.dp [64108]).run m = .ok (.mem L.db ((L.d : Int) + 64108), m) :=
    run_gep1 hD 64108 (by omega) (by omega) (by omega) (by omega)
  have l18 : (load 32 (.mem L.db ((L.d : Int) + 64108)) 4).run m = .ok (reloadBits x.zj, m) :=
    run_load32_bits (k := L.d + 64108) hD (by omega) h.zj (bytes_length32 _) (decode_reload _) (by omega)
  have g19 : (gep L.dp [64112]).run m = .ok (.mem L.db ((L.d : Int) + 64112), m) :=
    run_gep1 hD 64112 (by omega) (by omega) (by omega) (by omega)
  have l19 : (load 32 (.mem L.db ((L.d : Int) + 64112)) 8).run m = .ok (reloadBits x.gSel, m) :=
    run_load32_bits (k := L.d + 64112) hD (by omega) h.gSel (bytes_length32 _) (decode_reload _) (by omega)
  have g20 : (gep L.dp [64116]).run m = .ok (.mem L.db ((L.d : Int) + 64116), m) :=
    run_gep1 hD 64116 (by omega) (by omega) (by omega) (by omega)
  have l20 : (load 32 (.mem L.db ((L.d : Int) + 64116)) 4).run m = .ok (reloadBits x.gMinlen, m) :=
    run_load32_bits (k := L.d + 64116) hD (by omega) h.gMinlen (bytes_length32 _) (decode_reload _) (by omega)
  have g21 : (gep L.dp [64120]).run m = .ok (.mem L.db ((L.d : Int) + 64120), m) :=
    run_gep1 hD 64120 (by omega) (by omega) (by omega) (by omega)
  have l21 : (loadPtr (.mem L.db ((L.d : Int) + 64120)) 8).run m = .ok (x.gLimit, m) :=
    run_loadPtr' (k := L.d + 64120) hD (by omega) h.gLimit (by omega)
  have g22 : (gep L.dp [64128]).run m = .ok (.mem L.db ((L.d : Int) + 64128), m) :=
    run_gep1 hD 64128 (by omega) (by omega) (by omega) (by omega)
  have l22 : (loadPtr (.mem L.db ((L.d : Int) + 64128)) 8).run m = .ok (x.gBase, m) :=
    run_loadPtr' (k := L.d + 64128) hD (by omega) h.gBase (by omega)
  have g23 : (gep L.dp [64136]).run m = .ok (.mem L.db ((L.d : Int) + 64136), m) :=
    run_gep1 hD 64136 (by omega) (by omega) (by omega) (by omega)
  have l23 : (loadPtr (.mem L.db ((L.d : Int) + 64136)) 8).run m = .ok (x.gPerm, m) :=
    run_loadPtr' (k := L.d + 64136) hD (by omega) h.gPerm (by omega)
  have gs : (gep L.dp [8]).run m = .ok (.mem L.db ((L.d : Int) + 8), m) :=
    run_gep1 hD 8 (by omega) (by omega) (by omega) (by omega)
  have ls : (load 32 (.mem L.db ((L.d : Int) + 8)) 8).run m =
      .ok (Bits.ofBitVec (pcCode pc), m) :=
    run_load32 (k := L.d + 8) hD (by omega) hstate (by omega)
  show (bb399 E L.dp L.pp L.sp).run m = _
  unfold bb399
  refine run_then g0 ?_
  refine run_then l0 ?_
  refine run_then g1 ?_
  refine run_then l1 ?_
  refine run_then g2 ?_
  refine run_then l2 ?_
  refine run_then g3 ?_
  refine run_then l3 ?_
  refine run_then g4 ?_
  refine run_then l4 ?_
  refine run_then g5 ?_
  refine run_then l5 ?_
  refine run_then g6 ?_
  refine run_then l6 ?_
  refine run_then g7 ?_
  refine run_then l7 ?_
  refine run_then g8 ?_
  refine run_then l8 ?_
  refine run_then g9 ?_
  refine run_then l9 ?_
  refine run_then g10 ?_
  refine run_then l10 ?_
  refine run_then g11 ?_
  refine run_then l11 ?_
  refine run_then g12 ?_
  refine run_then l12 ?_
  refine run_then g13 ?_
  refine run_then l13 ?_
  refine run_then g14 ?_
  refine run_then l14 ?_
  refine run_then g15 ?_
  refine run_then l15 ?_
  refine run_then g16 ?_
  refine run_then l16 ?_
  refine run_then g17 ?_
  refine run_then l17 ?_
  refine run_then g18 ?_
  refine run_then l18 ?_
  refine run_then g19 ?_
  refine run_then l19 ?_
  refine run_then g20 ?_
  refine run_then l20 ?_
  refine run_then g21 ?_
  refine run_then l21 ?_
  refine run_then g22 ?_
  refine run_then l22 ?_
  refine run_then g23 ?_
  refine run_then l23 ?_
  refine run_then gs ?_
  refine run_then ls ?_
  refine run_then (Bits.run_switch _ _) ?_
  cases pc <;> rfl

/-! ## The entry -/

/-- The object the `alloca` of `pos` adds (`decompress.c:310`). -/
def posObj (addr : Nat) : Obj :=
  { bytes := Array.replicate 6 .undef, kind := .stack, addr := some addr }

/-- The memory between two calls: with `pos` pushed at any address, `Rep` at the label,
the locals in `save_*`
(but at `magic1`, where the call initialises them) and `s->state`. -/
structure Between (L : Layout) (g : Ghost) (pc : Pc) (x : Locals) (s : PState) (m : Mem) :
    Prop where
  pb : L.pb = m.size
  rep : ∀ addr, Rep L g pc x s (m.push (posObj addr))
  saved : pc ≠ .magic1 → Saved L x m
  state : At m L.db (L.d + 8) (encode 32 (pcCode pc))

theorem At.push {m b o bs} (h : At m b o bs) (obj : Obj) : At (m.push obj) b o bs := by
  obtain ⟨x, hb, hs, he⟩ := h
  refine ⟨x, ?_, hs, he⟩
  rw [Array.getElem?_push, ite_eq_right, hb]
  intro c
  rw [c, Array.getElem?_eq_none (le_refl _)] at hb
  cases hb

theorem At.of_push {m b o bs} {obj : Obj} (h : At (m.push obj) b o bs) (hb : b < m.size) :
    At m b o bs := by
  obtain ⟨x, hx, hs, he⟩ := h
  rw [Array.getElem?_push, ite_eq_right (by omega)] at hx
  exact ⟨x, hx, hs, he⟩

theorem Reg.of_push {m b o n} {obj : Obj} (h : Reg (m.push obj) b o n) (hb : b < m.size) :
    Reg m b o n := by
  obtain ⟨x, hx, hl⟩ := h
  rw [Array.getElem?_push, ite_eq_right (by omega)] at hx
  exact ⟨x, hx, hl⟩

theorem At.lt {m b o bs} (h : At m b o bs) : b < m.size := by
  obtain ⟨x, hb, _⟩ := h
  rcases Nat.lt_or_ge b m.size with c | c
  · exact c
  · rw [Array.getElem?_eq_none c] at hb
    cases hb

/-- The combined CRC is readable in the memory between parser calls. The temporary `pos`
object added by `Between.rep` cannot be the `DState`: it has only six bytes. -/
theorem Between.combinedCRC {L g pc x s m} (h : Between L g pc x s m) :
    At m L.db (L.d + 3188) (encode 32 g.combinedCRC) := by
  have ha := (h.rep 0).core.combinedCRC
  have hb : L.db < m.size := by
    by_contra hn
    have he : L.db = m.size := by
      have hs := At.lt ha
      simp only [Array.size_push] at hs
      omega
    obtain ⟨obj, ho, hf, _⟩ := ha
    rw [he, Array.getElem?_push_size] at ho
    have hv : obj = posObj 0 := Option.some.inj ho.symm
    subst hv
    simp [posObj, enc32_length] at hf
  exact ha.of_push hb

theorem Rep.frame_none {L g pc x s m m'} (h : Rep L g pc x s m) (hi : Inv pc s)
    (F : Frame (fun _ _ => False) m m') : Rep L g pc x s m' :=
  ⟨h.core.frame F fun _ _ c => c.elim, h.reader.frame h.core F fun _ _ c => c.elim,
    h.body.frame h.core hi.toInvCommon F fun _ _ c => c.elim⟩

theorem Reader.frame_save {L g s m m'} (h : Reader L g s m) (hc : Core L g s m)
    (F : Frame (SaveW L) m m') : Reader L g s m' := by
  have hds := hc.ds
  unfold Disj at hds
  have keepD : ∀ o bs, At m L.db o bs → o + bs.length ≤ L.d + 64036 → At m' L.db o bs := by
    intro o bs ha h1
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := c
    omega
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := c
    omega
  refine
    { buff := keepD _ _ h.buff (by rw [enc32_length]; omega),
      live := keepD _ _ h.live (by rw [enc32_length]; omega),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  obtain ⟨c1, c2, c3⟩ := c
  have := hi.d
  simp only [Disj, List.length_singleton] at this j2
  omega

/-- At `magic1`, `Rep` reads no local. -/
theorem Rep.reload_at {L g pc x s m y} (h : Rep L g pc x s m) (e : pc = .magic1) :
    Rep L g pc y s m := by
  subst e
  refine ⟨h.core, h.reader, ?_⟩
  refine
    { allocator := h.body.allocator,
      level := fun a => ?_, blockCrc := fun a => ?_, randomised := fun a => ?_,
      origPtr := fun a => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a => ?_, nInUse := fun a => ?_,
      nGroups := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
      selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
      run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by decide)

/-- The save area holds nothing that `Rep` reads. -/
theorem Rep.save {L g pc x s m m'} (h : Rep L g pc x s m) (hi : Inv pc s)
    (F : Frame (SaveW L) m m') : Rep L g pc x s m' := by
  have hds := h.core.ds
  refine ⟨h.core.frame F fun _ _ c => ?_, h.reader.frame_save h.core F,
    h.body.frame h.core hi.toInvCommon F fun _ _ c => ?_⟩
  · exact Or.inr (Or.inr (Or.inr c))
  · exact Or.inr (Or.inr (Or.inr c))

/-- **The entry**: from the function's first block, through the restore from `save_*` and the
`switch`, to the block of the label, in at most 3 blocks. The new object is at the address
chosen by `E.stackPlace`. At `magic1` the save area is set to zero as well: beyond the new
object, only the save area changes. -/
theorem entry_run (E : Env) (L : Layout) (g : Ghost) (pc : Pc) (x : Locals) (s : PState) (m : Mem)
    (hstack : StackRoom E m 16) (hinv : Inv pc s) (h : Between L g pc x s m) :
    ∃ k ≤ 3, ∃ x' m', Rep L g pc x' s m' ∧ StackRoom E m' 0 ∧ m'.size = m.size + 1 ∧
      Frame (SaveW L) (m.push (posObj (E.stackPlace m 6))) m' ∧
      At m' L.db (L.d + 8) (encode 32 (pcCode pc)) ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (.g0 (.bb L.dp))).run m =
        (Step.run (step E) fuel (labelBlock L x' pc)).run m' := by
  set new : Obj := { bytes := Array.replicate 6 .undef, kind := .stack,
                     addr := some (E.stackPlace m 6) } with hnew
  have hrep : Rep L g pc x s (m.push new) := h.rep (E.stackPlace m 6)
  have hD := hrep.core.dreg
  have halign := hrep.core.dalign
  have hdb : L.db < m.size := h.state.lt
  have hstrm : At (m.push new) L.db L.d (encodePtr L.sp) := hrep.core.strm
  have hstate : At (m.push new) L.db (L.d + 8) (encode 32 (pcCode pc)) := h.state.push new
  have halloca : (alloca E 6).run m = .ok (L.pp, m.push new) := by
    rw [Layout.pp, h.pb]
    exact run_alloca E 6 m (by
      have : Mem.reserve 6 = 16 := rfl
      unfold StackRoom at hstack
      omega)
  have hroom : StackRoom E (m.push new) 0 := by
    have : Mem.stackUse (m.push new) = Mem.stackUse m + 16 := by
      unfold Mem.stackUse
      rw [Array.size_push, List.range_succ, List.map_append, List.sum_append]
      congr 1
      · congr 1
        refine List.map_congr_left fun b hb => ?_
        have hb' : b < m.size := List.mem_range.mp hb
        unfold Mem.stackSize
        rw [Array.getElem?_push, ite_eq_right (by omega)]
      · simp [Mem.stackSize, hnew, Mem.reserve]
    unfold StackRoom at hstack ⊢
    omega
  have g0 : (gep L.dp []).run (m.push new) = .ok (L.dp, m.push new) :=
    run_gep0 hD (by omega) (by omega)
  have ld : (loadPtr L.dp 8).run (m.push new) = .ok (L.sp, m.push new) :=
    run_loadPtr' hD rfl hstrm halign
  have g8 : (gep L.dp [8]).run (m.push new) =
      .ok (.mem L.db ((L.d : Int) + 8), m.push new) :=
    run_gep1 hD 8 (by omega) (by omega) (by omega) (by omega)
  have l8 : (load 32 (.mem L.db ((L.d : Int) + 8)) 8).run (m.push new) =
      .ok (Bits.ofBitVec (pcCode pc), m.push new) :=
    run_load32 (k := L.d + 8) hD (by omega) hstate (by omega)
  have hbb : (step E (.g0 (.bb L.dp))).run m =
      .ok (.jump (if pc = .magic1 then .g0 (.bb374 L.dp L.pp L.sp)
        else .g0 (.bb399 L.dp L.pp L.sp)), m.push new) := by
    show (bb E L.dp).run m = _
    unfold bb
    simp only [run_bind, halloca, g0, ld, g8, l8, Bits.eq_ofBitVec, Bits.run_branch]
    cases pc <;> rfl
  have hsize : (m.push new).size = m.size + 1 := Array.size_push ..
  by_cases e : pc = .magic1
  · obtain ⟨hs, hf⟩ := saved_putAll (x := Locals.zero) hD
    have hrep' := hrep.save hinv hf
    have hst' : At (putAll L.db L.d (saveList Locals.zero) (m.push new)) L.db (L.d + 8)
        (encode 32 (pcCode pc)) := by
      refine hf.at_ hstate fun j j1 j2 c => ?_
      obtain ⟨_, c2, _⟩ := c
      rw [enc32_length] at j2
      omega
    refine ⟨3, le_refl _, Locals.zero.reload, _, ?_, hf.stackRoom hroom, by rw [hf.size, hsize],
      hf, hst', fun fuel => ?_⟩
    · exact hrep'.reload_at e
    · rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl, run_step_succ, hbb]
      simp only [ok_bind, ite_eq_left e]
      rw [run_step_succ, init_save E L _ hD halign]
      simp only [ok_bind]
      rw [run_step_succ, restore_run E L Locals.zero pc _ (hf.reg hD) halign hs hst']
  · have hsv : Saved L x (m.push new) := by
      have y := h.saved e
      exact
        { i := y.i.push new,
          j := y.j.push new,
          t := y.t.push new,
          alphaSize := y.alphaSize.push new,
          nGroups := y.nGroups.push new,
          nSelectors := y.nSelectors.push new,
          EOB := y.EOB.push new,
          groupNo := y.groupNo.push new,
          groupPos := y.groupPos.push new,
          nextSym := y.nextSym.push new,
          nblockMAX := y.nblockMAX.push new,
          nblock := y.nblock.push new,
          es := y.es.push new,
          N := y.N.push new,
          curr := y.curr.push new,
          zt := y.zt.push new,
          zn := y.zn.push new,
          zvec := y.zvec.push new,
          zj := y.zj.push new,
          gSel := y.gSel.push new,
          gMinlen := y.gMinlen.push new,
          gLimit := y.gLimit.push new,
          gBase := y.gBase.push new,
          gPerm := y.gPerm.push new }
    refine ⟨2, by omega, x.reload, _, hrep.reload, hroom, hsize, Frame.refl _ _, hstate,
      fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, hbb]
    simp only [ok_bind, ite_eq_right e]
    rw [run_step_succ, restore_run E L x pc _ hD halign hsv hstate]

/-- A run of the label's blocks that ends at the common exit, as a run of the lifted function:
it returns `ret`, `save_*` holds the locals, and `pos` dies. -/
theorem lifted_run (E : Env) (L : Layout) (x : Locals) (ret : BitVec 32) (m m1 m2 : Mem)
    (k1 k2 : Nat) (l : Label)
    (h1 : ∀ fuel, (Step.run (step E) (fuel + k1) (.g0 (.bb L.dp))).run m =
      (Step.run (step E) fuel l).run m1)
    (h2 : ∀ fuel, (Step.run (step E) (fuel + k2) l).run m1 =
      (Step.run (step E) fuel (exitBlock L x ret)).run m2)
    (hD : Reg m2 L.db L.d 64144) (hal : L.d % 8 = 0) :
    ∃ m3, Frame (SaveW L) m2 m3 ∧ Saved L x m3 ∧
      ∀ fuel, (lifted E (fuel + (2 + k2 + k1)) L.dp).run m =
        .ok (Bits.ofBitVec ret, killStack m.size m3) := by
  obtain ⟨m3, F, hs, hrun⟩ := exit_run E L x ret m2 hD hal
  refine ⟨m3, F, hs, fun fuel => ?_⟩
  unfold lifted
  refine run_frame _ _ _ _ ?_
  rw [show fuel + (2 + k2 + k1) = fuel + 2 + k2 + k1 by omega, h1, h2, hrun]

end Bzip2.Bridge.Fn.BZ2_decompress

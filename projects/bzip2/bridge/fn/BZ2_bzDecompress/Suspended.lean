import fn.BZ2_decompress.RunCall
import fn.BZ2_bzDecompress.Crc

/-!
# The parser state after a call

`BZ2_decompress` saves its locals on return (`decompress.c:619-646`). Its local `pos` object
dies on return. These lemmas extract the representation on the memory just before that death,
and the bytes that remain readable afterward. The next input window and its new `pos` object
still have to be installed before the next call can use `Between`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv Rep Saved At Reg CallPost
  Core FastExit SmallExit block smallState)

/-- The persistent part of the parser's representation after its local `pos` dies. These are
the fields the wrapper can read before the next parser call; the workspace slots are included
because teardown may follow any return (`bzlib.c:862-874`). -/
structure ReturnedCore (L : Layout) (g : Ghost) (s : PState) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  sreg : Reg m L.sb L.s 80
  dalign : L.d % 8 = 0
  salign : L.s % 8 = 0
  ds : Bzip2.Bridge.Fn.BZ2_decompress.Disj L.db L.d 64144 L.sb L.s 80
  strm : At m L.db L.d (encodePtr L.sp)
  currBlockNo : At m L.db (L.d + 48) (encode 32 g.currBlockNo)
  verbosity : At m L.db (L.d + 52) (encode 32 g.verbosity)
  combinedCRC : At m L.db (L.d + 3188) (encode 32 g.combinedCRC)
  small : At m L.db (L.d + 44) [Bzip2.Bridge.Fn.BZ2_decompress.boolByte s.small]
  tt : At m L.db (L.d + 3152)
    (encodePtr (if s.hasTt then .mem L.tb L.t else .null))
  ll16 : At m L.db (L.d + 3160)
    (encodePtr (if s.hasLl16 then .mem L.tb L.t else .null))
  ll4 : At m L.db (L.d + 3168)
    (encodePtr (if s.hasLl4 then .mem L.lb L.l else .null))

private theorem reg_killStack {m : Mem} {b o n cut : Nat}
    (h : Reg m b o n) (old : b < cut) : Reg (killStack cut m) b o n := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := h
  refine ⟨obj, ?_, hl, hw, hs⟩
  simp only [killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  simp [Nat.not_le.mpr old]

/-- Ending the lifetime of `pos` preserves the previously allocated DState and stream and
their fields. Both objects predate this call, so neither is the stack object being killed. -/
theorem ReturnedCore.of_core {L : Layout} {g : Ghost} {s : PState} {m : Mem} {cut : Nat}
    (h : Core L g s m) (hd : L.db < cut) (hs : L.sb < cut) :
    ReturnedCore L g s (killStack cut m) where
  dreg := reg_killStack h.dreg hd
  sreg := reg_killStack h.sreg hs
  dalign := h.dalign
  salign := h.salign
  ds := h.ds
  strm := h.strm.killStack cut
  currBlockNo := h.currBlockNo.killStack cut
  verbosity := h.verbosity.killStack cut
  combinedCRC := h.combinedCRC.killStack cut
  small := h.small.killStack cut
  tt := h.tt.killStack cut
  ll16 := h.ll16.killStack cut
  ll4 := h.ll4.killStack cut

/-- The next parser call may allocate `pos` at any address without changing any persistent
`DState` or stream field from the preceding call. -/
theorem ReturnedCore.with_new_pos {L : Layout} {g : Ghost} {s : PState} {m : Mem}
    (h : ReturnedCore L g s m) (addr : Nat) :
    ReturnedCore L g s (m.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) where
  dreg := by
    obtain ⟨obj, hb, hl, hw, hs⟩ := h.dreg
    exact ⟨obj, Bzip2.Bridge.Fn.BZ2_decompress.get_push hb _, hl, hw, hs⟩
  sreg := by
    obtain ⟨obj, hb, hl, hw, hs⟩ := h.sreg
    exact ⟨obj, Bzip2.Bridge.Fn.BZ2_decompress.get_push hb _, hl, hw, hs⟩
  dalign := h.dalign
  salign := h.salign
  ds := h.ds
  strm := h.strm.push _
  currBlockNo := h.currBlockNo.push _
  verbosity := h.verbosity.push _
  combinedCRC := h.combinedCRC.push _
  small := h.small.push _
  tt := h.tt.push _
  ll16 := h.ll16.push _
  ll4 := h.ll4.push _

/-- The parser's saved locals occupy the persistent `DState`; ending the lifetime of its
temporary `pos` object leaves every saved byte available to the next call. -/
theorem Saved.after_pos {L : Layout} {x : Locals} {m : Mem} (h : Saved L x m) (cut : Nat) :
    Saved L x (killStack cut m) where
  i := h.i.killStack cut
  j := h.j.killStack cut
  t := h.t.killStack cut
  alphaSize := h.alphaSize.killStack cut
  nGroups := h.nGroups.killStack cut
  nSelectors := h.nSelectors.killStack cut
  EOB := h.EOB.killStack cut
  groupNo := h.groupNo.killStack cut
  groupPos := h.groupPos.killStack cut
  nextSym := h.nextSym.killStack cut
  nblockMAX := h.nblockMAX.killStack cut
  nblock := h.nblock.killStack cut
  es := h.es.killStack cut
  N := h.N.killStack cut
  curr := h.curr.killStack cut
  zt := h.zt.killStack cut
  zn := h.zn.killStack cut
  zvec := h.zvec.killStack cut
  zj := h.zj.killStack cut
  gSel := h.gSel.killStack cut
  gMinlen := h.gMinlen.killStack cut
  gLimit := h.gLimit.killStack cut
  gBase := h.gBase.killStack cut
  gPerm := h.gPerm.killStack cut

/-- A fresh `pos` allocation cannot change the saved locals in the older `DState` object. -/
theorem Saved.with_new_pos {L : Layout} {x : Locals} {m : Mem} (h : Saved L x m)
    (addr : Nat) : Saved L x (m.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) where
  i := h.i.push _
  j := h.j.push _
  t := h.t.push _
  alphaSize := h.alphaSize.push _
  nGroups := h.nGroups.push _
  nSelectors := h.nSelectors.push _
  EOB := h.EOB.push _
  groupNo := h.groupNo.push _
  groupPos := h.groupPos.push _
  nextSym := h.nextSym.push _
  nblockMAX := h.nblockMAX.push _
  nblock := h.nblock.push _
  es := h.es.push _
  N := h.N.push _
  curr := h.curr.push _
  zt := h.zt.push _
  zn := h.zn.push _
  zvec := h.zvec.push _
  zj := h.zj.push _
  gSel := h.gSel.push _
  gMinlen := h.gMinlen.push _
  gLimit := h.gLimit.push _
  gBase := h.gBase.push _
  gPerm := h.gPerm.push _

/-- A caller may replace the first 36 bytes of `bz_stream`, including its input and output
window slots (`bzlib.h:58-67`), without changing a byte of the disjoint `DState`. This carries
the old parser fields through a new window. -/
private theorem at_after_window {L : Layout} {m m' : Mem} {o : Nat} {bs : List Byte}
    (F : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes L.sb L.s 36) m m')
    (hd : Bzip2.Bridge.Fn.BZ2_decompress.Disj L.db L.d 64144 L.sb L.s 80)
    (ha : At m L.db (L.d + o) bs) (hr : o + bs.length ≤ 64144) :
    At m' L.db (L.d + o) bs :=
  F.at_ ha (by
    intro k lo hi hw
    unfold Bzip2.Bridge.Fn.BZ2_decompress.Bytes at hw
    unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj at hd
    omega)

/-- Refilling the stream's input and output window leaves every persistent parser field
readable in the returned memory. -/
theorem ReturnedCore.after_window {L : Layout} {g : Ghost} {s : PState} {m m' : Mem}
    (h : ReturnedCore L g s m)
    (F : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes L.sb L.s 36) m m') :
    ReturnedCore L g s m' where
  dreg := F.reg h.dreg
  sreg := F.reg h.sreg
  dalign := h.dalign
  salign := h.salign
  ds := h.ds
  strm := by
    simpa only [Nat.add_zero] using
      at_after_window F h.ds (o := 0) (by simpa only [Nat.add_zero] using h.strm)
        (by simp)
  currBlockNo := at_after_window F h.ds h.currBlockNo (by simp)
  verbosity := at_after_window F h.ds h.verbosity (by simp)
  combinedCRC := at_after_window F h.ds h.combinedCRC (by simp)
  small := at_after_window F h.ds h.small (by simp)
  tt := at_after_window F h.ds h.tt (by simp)
  ll16 := at_after_window F h.ds h.ll16 (by simp)
  ll4 := at_after_window F h.ds h.ll4 (by simp)

/-- The same stream-window replacement leaves all 24 saved parser locals in `DState` for
the next call to reload. -/
theorem Saved.after_window {L : Layout} {x : Locals} {m m' : Mem}
    (h : Saved L x m)
    (hd : Bzip2.Bridge.Fn.BZ2_decompress.Disj L.db L.d 64144 L.sb L.s 80)
    (F : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes L.sb L.s 36) m m') : Saved L x m' where
  i := at_after_window F hd h.i (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  j := at_after_window F hd h.j (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  t := at_after_window F hd h.t (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  alphaSize := at_after_window F hd h.alphaSize (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  nGroups := at_after_window F hd h.nGroups (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  nSelectors := at_after_window F hd h.nSelectors (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  EOB := at_after_window F hd h.EOB (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  groupNo := at_after_window F hd h.groupNo (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  groupPos := at_after_window F hd h.groupPos (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  nextSym := at_after_window F hd h.nextSym (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  nblockMAX := at_after_window F hd h.nblockMAX (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  nblock := at_after_window F hd h.nblock (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  es := at_after_window F hd h.es (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  N := at_after_window F hd h.N (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  curr := at_after_window F hd h.curr (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  zt := at_after_window F hd h.zt (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  zn := at_after_window F hd h.zn (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  zvec := at_after_window F hd h.zvec (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  zj := at_after_window F hd h.zj (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  gSel := at_after_window F hd h.gSel (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  gMinlen := at_after_window F hd h.gMinlen (by simp [Bzip2.Bridge.Fn.BZ2_decompress.bytes_length32])
  gLimit := at_after_window F hd h.gLimit (by simp)
  gBase := at_after_window F hd h.gBase (by simp)
  gPerm := at_after_window F hd h.gPerm (by simp)

/-- The persistent fields do not mention the temporary selector array's object index. -/
theorem ReturnedCore.change_pb {L : Layout} {g : Ghost} {s : PState} {m : Mem}
    (h : ReturnedCore L g s m) (pb : Nat) :
    ReturnedCore { L with pb := pb } g s m := by
  cases h
  constructor <;> assumption

/-- The saved parser locals occupy DState and do not depend on `pos`'s object index. -/
theorem Saved.change_pb {L : Layout} {x : Locals} {m : Mem}
    (h : Saved L x m) (pb : Nat) : Saved { L with pb := pb } x m := by
  cases h
  constructor <;> assumption

/-- Every parser outcome leaves the saved locals in the returned memory, including errors.
The next parser call can reuse these values after allocating its own `pos`. -/
theorem CallPost.saved_after_return {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s : PState} {m m' : Mem}
    {p : Bzip2.Oracle.Stream.Decompress.Machine.Ret × PState} {r : Bits 32}
    (h : CallPost E L g s m p r m') :
    ∃ L' x, L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      Saved L' x m' := by
  rcases h with ⟨_, L', x, _, m3, hm, _, _, _, hL, _, _, saved, _⟩
  exact ⟨L', x, hL, hm ▸ Saved.after_pos saved m.size⟩

/-- The next call receives the old saved locals under every placement of its new `pos` object. -/
theorem CallPost.saved_with_new_pos {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s : PState} {m m' : Mem}
    {p : Bzip2.Oracle.Stream.Decompress.Machine.Ret × PState} {r : Bits 32}
    (h : CallPost E L g s m p r m') (addr : Nat) :
    ∃ L' x, L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      Saved L' x (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) := by
  obtain ⟨L', x, hL, hs⟩ := CallPost.saved_after_return h
  exact ⟨L', x, hL, Saved.with_new_pos hs addr⟩

/-- For each successful parser return, the wrapper receives the persistent DState and stream
fields. The next call still needs a new input window and a new `pos` representation. -/
theorem CallPost.returnedCore {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s s' : PState} {m m' : Mem}
    {r : Bits 32} {e : Bzip2.Oracle.Stream.Decompress.Machine.Ret}
    (h : CallPost E L g s m (e, s') r m')
    (good : e = .needInput ∨ e = .streamEnd ∨ ∃ o, e = .block o)
    (hd : L.db < m.size) (hs : L.sb < m.size) :
    ∃ L' g' s'',
      L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      (s'' = s' ∨ s'' = { s' with pc := .blkhdr1 }) ∧ ReturnedCore L' g' s'' m' := by
  rcases h with ⟨_, L', x, m2, m3, hm, _, _, _, hL, _, _, _, hres, -⟩
  have hdb : L'.db = L.db := (congrArg Layout.db hL).trans rfl
  have hsb : L'.sb = L.sb := (congrArg Layout.sb hL).trans rfl
  have hd' : L'.db < m.size := by rw [hdb]; exact hd
  have hs' : L'.sb < m.size := by rw [hsb]; exact hs
  rcases good with he | he | ⟨o, he⟩
  · subst he
    obtain ⟨g', _, _, _, _, _, hr, _⟩ := hres
    exact ⟨L', g', s', hL, Or.inl rfl, hm ▸ ReturnedCore.of_core hr.core hd' hs'⟩
  · subst he
    obtain ⟨g', _, _, _, _, _, hr, _⟩ := hres
    exact ⟨L', g', s', hL, Or.inl rfl, hm ▸ ReturnedCore.of_core hr.core hd' hs'⟩
  · subst he
    obtain ⟨_, _, _, _, _, _, _, g', _, _, _, _, _, hr⟩ := hres
    exact ⟨L', g', { s' with pc := .blkhdr1 }, hL, Or.inr rfl,
      hm ▸ ReturnedCore.of_core hr.core hd' hs'⟩

/-- A normal parser result supplies the saved locals and the persistent fields together,
after the old `pos` dies and under every placement of the next call's `pos`. The witness
`L'` is shared, including any workspace changes from the parser call. -/
theorem CallPost.persistent_with_new_pos {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s s' : PState}
    {m m' : Mem} {r : Bits 32} {e : Bzip2.Oracle.Stream.Decompress.Machine.Ret}
    (h : CallPost E L g s m (e, s') r m')
    (good : e = .needInput ∨ e = .streamEnd ∨ ∃ o, e = .block o)
    (hd : L.db < m.size) (hs : L.sb < m.size) (addr : Nat) :
    ∃ L' g' x s'',
      L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      (s'' = s' ∨ s'' = { s' with pc := .blkhdr1 }) ∧
      ReturnedCore L' g' s'' (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) ∧
      Saved L' x (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) := by
  rcases h with ⟨_, L', x, _, m3, hm, _, _, _, hL, _, _, saved, hres, -⟩
  have hdb : L'.db = L.db := (congrArg Layout.db hL).trans rfl
  have hsb : L'.sb = L.sb := (congrArg Layout.sb hL).trans rfl
  have hd' : L'.db < m.size := by rw [hdb]; exact hd
  have hs' : L'.sb < m.size := by rw [hsb]; exact hs
  have hsave : Saved L' x (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) :=
    Saved.with_new_pos (hm ▸ Saved.after_pos saved m.size) addr
  rcases good with he | he | ⟨o, he⟩
  · subst he
    obtain ⟨g', _, _, _, _, _, hr, _⟩ := hres
    exact ⟨L', g', x, s', hL, Or.inl rfl,
      (hm ▸ ReturnedCore.of_core hr.core hd' hs').with_new_pos addr, hsave⟩
  · subst he
    obtain ⟨g', _, _, _, _, _, hr, _⟩ := hres
    exact ⟨L', g', x, s', hL, Or.inl rfl,
      (hm ▸ ReturnedCore.of_core hr.core hd' hs').with_new_pos addr, hsave⟩
  · subst he
    obtain ⟨_, _, _, _, _, _, _, g', _, _, _, _, _, hr⟩ := hres
    exact ⟨L', g', x, { s' with pc := .blkhdr1 }, hL, Or.inr rfl,
      (hm ▸ ReturnedCore.of_core hr.core hd' hs').with_new_pos addr, hsave⟩

/-- The persistent fields, saved locals, and state code for the next call after the parser
needs input. The next layout names the fresh `pos` object at the end of the returned memory;
its placement address is arbitrary. The input and output windows still have to be installed. -/
theorem CallPost.needInput_next_core {E : Bzip2.Bridge.Env} {L : Layout} {g : Ghost} {s s' : PState}
    {m m' : Mem} {r : Bits 32} (h : CallPost E L g s m (.needInput, s') r m')
    (hd : L.db < m.size) (hs : L.sb < m.size) (addr : Nat) :
    ∃ (Lo L' : Layout) (g' : Ghost) (x : Locals),
      Lo = { L with tb := Lo.tb, t := Lo.t, lb := Lo.lb, l := Lo.l } ∧
      L' = { Lo with pb := m'.size } ∧
      Inv s'.pc s' ∧ g'.combinedCRC = g.combinedCRC ∧
      ReturnedCore L' g' s' (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) ∧
      Saved L' x (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) ∧
      At (m'.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) L'.db (L'.d + 8)
        (encode 32 (Bzip2.Bridge.Fn.BZ2_decompress.pcCode s'.pc)) := by
  rcases h with ⟨_, Lo, x, _, m3, hm, _, _, _, hL, _, _, saved, result, -⟩
  obtain ⟨g', _, _, _, hcrc, hi, hr, hstate⟩ := result
  have hdb : Lo.db = L.db := (congrArg Layout.db hL).trans rfl
  have hsb : Lo.sb = L.sb := (congrArg Layout.sb hL).trans rfl
  have hd' : Lo.db < m.size := by rw [hdb]; exact hd
  have hs' : Lo.sb < m.size := by rw [hsb]; exact hs
  let Ln : Layout := { Lo with pb := m'.size }
  refine ⟨Lo, Ln, g', x, hL, rfl, hi, hcrc, ?_, ?_, ?_⟩
  · exact ((hm ▸ ReturnedCore.of_core hr.core hd' hs').with_new_pos addr).change_pb m'.size
  · exact Bzip2.Bridge.Fn.BZ2_bzDecompress.Saved.change_pb
      (Saved.with_new_pos (hm ▸ Saved.after_pos saved m.size) addr) m'.size
  · simpa only [Ln] using
      At.push (hm ▸ hstate.killStack m.size) (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)

/-- After `needInput`, replacing the four stream window slots leaves the parser's
persistent fields, saved locals, and state code available under a new `pos` object.
The actual input bytes and new cursor still have to be related to the Oracle. -/
theorem CallPost.needInput_after_window {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s s' : PState}
    {m m' mw : Mem} {r : Bits 32}
    (h : CallPost E L g s m (.needInput, s') r m')
    (hd : L.db < m.size) (hs : L.sb < m.size)
    (F : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes L.sb L.s 36) m' mw)
    (addr : Nat) :
    ∃ (Lo L' : Layout) (g' : Ghost) (x : Locals),
      Lo = { L with tb := Lo.tb, t := Lo.t, lb := Lo.lb, l := Lo.l } ∧
      L' = { Lo with pb := mw.size } ∧
      Inv s'.pc s' ∧ g'.combinedCRC = g.combinedCRC ∧
      ReturnedCore L' g' s' (mw.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) ∧
      Saved L' x (mw.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) ∧
      At (mw.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) L'.db (L'.d + 8)
        (encode 32 (Bzip2.Bridge.Fn.BZ2_decompress.pcCode s'.pc)) := by
  rcases h with ⟨_, Lo, x, _, m3, hm, _, _, _, hL, _, _, saved, result, -⟩
  obtain ⟨g', _, _, _, hcrc, hi, hr, hstate⟩ := result
  have hdb : Lo.db = L.db := (congrArg Layout.db hL).trans rfl
  have hsb : Lo.sb = L.sb := (congrArg Layout.sb hL).trans rfl
  have hss : Lo.s = L.s := (congrArg Layout.s hL).trans rfl
  have hd' : Lo.db < m.size := by rw [hdb]; exact hd
  have hs' : Lo.sb < m.size := by rw [hsb]; exact hs
  have F' : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes Lo.sb Lo.s 36) m' mw := by
    simpa only [hsb, hss] using F
  have hc : ReturnedCore Lo g' s' m' := hm ▸ ReturnedCore.of_core hr.core hd' hs'
  have hx : Saved Lo x m' := hm ▸ Saved.after_pos saved m.size
  have hz : At m' Lo.db (Lo.d + 8)
      (encode 32 (Bzip2.Bridge.Fn.BZ2_decompress.pcCode s'.pc)) :=
    hm ▸ hstate.killStack m.size
  let Ln : Layout := { Lo with pb := mw.size }
  refine ⟨Lo, Ln, g', x, hL, rfl, hi, hcrc, ?_, ?_, ?_⟩
  · exact ((hc.after_window F').with_new_pos addr).change_pb mw.size
  · exact Bzip2.Bridge.Fn.BZ2_bzDecompress.Saved.change_pb
      (Saved.with_new_pos (Saved.after_window hx hc.ds F') addr) mw.size
  · have hz' := at_after_window F' hc.ds hz
      (by simp)
    simpa only [Ln] using
      At.push hz' (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)

/-- A completed parser block also leaves the persistent fields and saved locals usable after
the caller installs another stream window and the next parser call allocates its own `pos`.
The wrapper must finish the output and CRC check before it can resume at `blkhdr1`. -/
theorem CallPost.block_after_window {E : Bzip2.Bridge.Env} {L : Layout} {g : Ghost} {s s' : PState}
    {m m' mw : Mem} {r : Bits 32} {o : Output.State}
    (h : CallPost E L g s m (.block o, s') r m')
    (hd : L.db < m.size) (hs : L.sb < m.size)
    (F : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes L.sb L.s 36) m' mw)
    (addr : Nat) :
    ∃ (Lo L' : Layout) (g' : Ghost) (x : Locals),
      Lo = { L with tb := Lo.tb, t := Lo.t, lb := Lo.lb, l := Lo.l } ∧
      L' = { Lo with pb := mw.size } ∧
      Inv .blkhdr1 { s' with pc := .blkhdr1 } ∧ g'.combinedCRC = g.combinedCRC ∧
      ReturnedCore L' g' { s' with pc := .blkhdr1 }
        (mw.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) ∧
      Saved L' x (mw.push (Bzip2.Bridge.Fn.BZ2_decompress.posObj addr)) := by
  rcases h with ⟨_, Lo, x, _, m3, hm, _, _, _, hL, _, _, saved, result, -⟩
  obtain ⟨_, _, _, _, _, _, _, g', _, _, _, hcrc, hi, hr⟩ := result
  have hdb : Lo.db = L.db := (congrArg Layout.db hL).trans rfl
  have hsb : Lo.sb = L.sb := (congrArg Layout.sb hL).trans rfl
  have hss : Lo.s = L.s := (congrArg Layout.s hL).trans rfl
  have hd' : Lo.db < m.size := by rw [hdb]; exact hd
  have hs' : Lo.sb < m.size := by rw [hsb]; exact hs
  have F' : Bzip2.Bridge.Fn.BZ2_decompress.Frame
      (Bzip2.Bridge.Fn.BZ2_decompress.Bytes Lo.sb Lo.s 36) m' mw := by
    simpa only [hsb, hss] using F
  have hc : ReturnedCore Lo g' { s' with pc := .blkhdr1 } m' :=
    hm ▸ ReturnedCore.of_core hr.core hd' hs'
  have hx : Saved Lo x m' := hm ▸ Saved.after_pos saved m.size
  let Ln : Layout := { Lo with pb := mw.size }
  refine ⟨Lo, Ln, g', x, hL, rfl, hi, hcrc, ?_, ?_⟩
  · exact ((hc.after_window F').with_new_pos addr).change_pb mw.size
  · exact Bzip2.Bridge.Fn.BZ2_bzDecompress.Saved.change_pb
      (Saved.with_new_pos (Saved.after_window hx hc.ds F') addr) mw.size

/-- A parser result awaiting another input window: the saved locals and parser representation
are present before `pos` dies, while the state code and combined CRC remain readable in the
returned memory. -/
def ParseSuspended (L : Layout) (g : Ghost) (s : PState) (m m' : Mem) : Prop :=
  ∃ L' : Layout, ∃ x : Locals, ∃ g' : Ghost, ∃ m3 : Mem,
    m' = killStack m.size m3 ∧
    L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
    g'.combinedCRC = g.combinedCRC ∧
    Inv s.pc s ∧ Rep L' g' s.pc x s m3 ∧ Saved L' x m3 ∧
    At m' L'.db (L'.d + 8) (encode 32 (Bzip2.Bridge.Fn.BZ2_decompress.pcCode s.pc)) ∧
    At m' L'.db (L'.d + 3188) (encode 32 g.combinedCRC)

/-- The `needInput` branch of `BZ2_decompress`'s modular contract provides the parser state
and the two fields that survive the lifetime end of `pos`. -/
theorem needInput_suspended {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s s' : PState} {m m' : Mem}
    {r : Bits 32} (h : CallPost E L g s m (.needInput, s') r m') :
    ParseSuspended L g s' m m' := by
  rcases h with ⟨_, L', x, m2, m3, hm, _, _, _, hL, _, _, saved, result, -⟩
  rcases result with ⟨g', _, _, _, hcrc, hi, hr, hstate⟩
  refine ⟨L', x, g', m3, hm, hL, hcrc, hi, hr, saved, ?_, ?_⟩
  · rw [hm]
    exact hstate.killStack m.size
  · rw [hm, ← hcrc]
    exact hr.core.combinedCRC.killStack m.size

/-- The parser has reached the end marker. The wrapper still has to compare the combined CRC
before returning `BZ_STREAM_END` (`bzlib.c:843-849`). -/
def StreamEndSuspended (L : Layout) (g : Ghost) (s : PState) (m m' : Mem) : Prop :=
  ∃ L' : Layout, ∃ x : Locals, ∃ g' : Ghost, ∃ m3 : Mem,
    m' = killStack m.size m3 ∧
    L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
    g'.verbosity = g.verbosity ∧
    g'.combinedCRC = g.combinedCRC ∧
    Inv .ccrc4 s ∧ Rep L' g' .ccrc4 x s m3 ∧ Saved L' x m3 ∧
    At m' L'.db (L'.d + 8) (encode 32 (1 : BitVec 32)) ∧
    At m' L'.db (L'.d + 3188) (encode 32 g.combinedCRC)

/-- The `streamEnd` branch makes the idle code and combined CRC readable after `pos` dies. -/
theorem streamEnd_suspended {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s s' : PState} {m m' : Mem}
    {r : Bits 32} (h : CallPost E L g s m (.streamEnd, s') r m') :
    StreamEndSuspended L g s' m m' := by
  rcases h with ⟨_, L', x, m2, m3, hm, _, _, _, hL, _, _, saved, result, -⟩
  rcases result with ⟨g', _, hverb, _, hcrc, hi, hr, hstate⟩
  refine ⟨L', x, g', m3, hm, hL, hverb, hcrc, hi, hr, saved, ?_, ?_⟩
  · rw [hm]
    exact hstate.killStack m.size
  · rw [hm, ← hcrc]
    exact hr.core.combinedCRC.killStack m.size

/-- The end-marker result has the remaining fields read by the wrapper's combined-CRC check
(`bzlib.c:843-849`). The DState was allocated before this call, so ending the local `pos`
lifetime cannot end the DState lifetime. -/
theorem streamEnd_crc_fields {L : Layout} {g : Ghost} {s : PState} {m m' : Mem}
    (h : StreamEndSuspended L g s m m') (hold : L.db < m.size) :
    Reg m' L.db L.d 64144 ∧ L.d % 8 = 0 ∧
      At m' L.db (L.d + 52) (encode 32 g.verbosity) ∧
      At m' L.db (L.d + 3180) (encode 32 s.storedCombinedCRC.toBitVec) := by
  rcases h with ⟨L', x, g', m3, hm, hL, hverb, _, _, hr, _, _, _⟩
  have hdb : L'.db = L.db := (congrArg Layout.db hL).trans rfl
  have hd : L'.d = L.d := (congrArg Layout.d hL).trans rfl
  have hreg : Reg (killStack m.size m3) L'.db L'.d 64144 := by
    obtain ⟨obj, hb, hl, hw, hs⟩ := hr.core.dreg
    have old : L'.db < m.size := by rw [hdb]; exact hold
    refine ⟨obj, ?_, hl, hw, hs⟩
    simp only [killStack, Array.getElem?_mapIdx, hb, Option.map_some]
    simp [Nat.not_le.mpr old]
  rw [hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hdb, ← hd]; exact hreg
  · rw [← hd]; exact hr.core.dalign
  · rw [← hdb, ← hd, ← hverb]; exact hr.core.verbosity.killStack m.size
  · rw [← hdb, ← hd]; exact (hr.body.combinedCrc (by decide)).killStack m.size

set_option maxHeartbeats 1000000 in
/-- The parser's end-marker result supplies the memory facts needed to execute the wrapper's
combined-CRC comparison (`bzlib.c:843-849`), including after its local `pos` has died. -/
theorem streamEnd_call_crc_run (E : Env) {L : Layout} {g : Ghost} {s s' : PState}
    {m m' : Mem} {r : Bits 32} {cc : UInt32}
    (h : CallPost E L g s m (.streamEnd, s') r m') (hold : L.db < m.size)
    (hcc : g.combinedCRC = cc.toBitVec) (hv : g.verbosity.toInt < 3) (fuel : Nat) :
    (Step.run (step E) (fuel + 3) (.bb99 L.dp (Bits.ofBitVec (4 : BitVec 32)))).run m' =
      .ok (Bits.ofBitVec
        (if cc != s'.storedCombinedCRC then BitVec.ofInt 32 (-4) else 4),
        m') := by
  have hs := streamEnd_suspended h
  obtain ⟨hr, hal, hverb, hstored⟩ := streamEnd_crc_fields hs hold
  have hcalc : At m' L.db (L.d + 3188) (encode 32 g.combinedCRC) := by
    rcases hs with ⟨L', _, _, _, _, hL, _, _, _, _, _, _, hc⟩
    have hdb : L'.db = L.db := (congrArg Layout.db hL).trans rfl
    have hd : L'.d = L.d := (congrArg Layout.d hL).trans rfl
    rw [← hdb, ← hd]
    exact hc
  rw [hcc] at hcalc
  simpa only [Layout.dp] using
    streamEnd_run E hr hal hv hcalc hstored hverb fuel

/-- At the block result the output loop's hypotheses hold in the memory before the parser's
save, and the parser state for the next block holds after it. -/
def BlockSuspended (L : Layout) (g : Ghost) (s : PState) (o : Output.State) (m m' : Mem) : Prop :=
  ∃ L' : Layout, ∃ x : Locals, ∃ g' : Ghost, ∃ m2 m3 : Mem, ∃ s1 : PState,
    m' = killStack m.size m3 ∧
    L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
    g'.combinedCRC = g.combinedCRC ∧
    s = { s1 with tt := #[] } ∧
    (s1.small = false → FastExit L' o m2) ∧
    (s1.small = true → SmallExit L' (block s1) s1.origPtr
      (smallState (block s1) s1.origPtr s1.blockRandomised s1.storedBlockCRC) m2) ∧
    Inv .blkhdr1 { s with pc := .blkhdr1 } ∧
    Rep L' g' .blkhdr1 x { s with pc := .blkhdr1 } m3 ∧ Saved L' x m3 ∧
    At m' L'.db (L'.d + 3188) (encode 32 g.combinedCRC)

/-- The `block` branch provides both output modes' exit facts and the parser state at the next
block header. A fresh `pos` object and the wrapper's CRC update remain to be shown. -/
theorem block_suspended {E : Bzip2.Bridge.Env} {L : Layout} {g : Ghost} {s s' : PState} {m m' : Mem}
    {r : Bits 32} {o : Output.State} (h : CallPost E L g s m (.block o, s') r m') :
    BlockSuspended L g s' o m m' := by
  rcases h with ⟨_, L', x, m2, m3, hm, _, _, _, hL, _, _, saved, result, -⟩
  rcases result with ⟨s1, hs, _, _, hf, hsmall, _, g', _, _, _, hcrc, hi, hr⟩
  refine ⟨L', x, g', m2, m3, s1, hm, hL, hcrc, hs, hf, hsmall, hi, hr, saved, ?_⟩
  rw [hm, ← hcrc]
  exact hr.core.combinedCRC.killStack m.size

end Bzip2.Bridge.Fn.BZ2_bzDecompress

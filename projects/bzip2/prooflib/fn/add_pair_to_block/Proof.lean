import fn.add_pair_to_block.Spec
import fn.add_pair_to_block.Machine
import Bzip2ProofLib.Atoms.Crctable

/-!
# `add_pair_to_block` (`bzlib.c:215-247`) on AArch64 is the Oracle's `addPairToBlock`

`add_pair_to_block_refines` is the result: an `AbiCallOk` contract (ProofLib's AAPCS64 call rule,
over the trusted `Arm64` semantics) for the 312 bytes clang emits for `add_pair_to_block`, with
`Spec.addPairToBlockSpec` as pre- and postcondition. After the call, the six fields of `EState`
hold `Bzip2.Oracle.Compress.Blocks.addPairToBlock st` of the state `st` they held before, and the
block buffer holds its block.

How: `Machine.add_pair_to_block_model` proves the same call over the blocks for the values the C
code leaves (`Model.lean`: `runBytes`, `useBytes`, `crcRun`); `spec_eq` shows that
`addPairToBlockSpec` is `modelSpec` at those values, from what the Oracle computes on a pending
run (`apb_block`, `apb_size`, `apb_crc`, `apb_inUse`; the first and the CRC one are the
statements of `Bzip2.Proofs.Rle.Split.addPairToBlock_block` and `addPairToBlock_crc_inUse`,
`proofs/Bzip2/Proofs/Rle/Split.lean:105`, `143`, which cannot be imported here: `../proofs` is
Lean 4.36 + Mathlib), and that one `Crc.updateByte` is one `BZ_UPDATE_CRC` on the table's words
(`updateByte_bv`). `crcTableBytes_eq_atom`: the bytes the data atom `BZ2_crc32Table` starts with
are the Oracle's table, so the contract's table is the library's.

This file is not a Lean `module`: it imports the Oracle (through `Spec.lean`). The machine-code
proof is in module files (`Machine.lean`), where the IPM tactics work.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.add_pair_to_block

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Atoms.Crctable
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-! ## What the Oracle computes on a pending run -/

/-- Pushing `c` once per element of `l`. -/
theorem foldl_push (bs : ByteArray) (c : UInt8) (l : List Nat) :
    (l.foldl (fun b _ => b.push c) bs).data.toList =
      bs.data.toList ++ List.replicate l.length c := by
  induction l generalizing bs with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp [ByteArray.push, List.replicate_succ]

theorem u8_bv (c : UInt8) : c.toBitVec = BitVec.ofNat 8 c.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The block after `addPairToBlock`: the run's bytes appended (as
`Bzip2.Proofs.Rle.Split.addPairToBlock_block`, `proofs/Bzip2/Proofs/Rle/Split.lean:105`). -/
theorem apb_block (s : Compress.Blocks.State) (c : UInt8) (hc : s.ch = some c) :
    blockBytes (addPairToBlock s).block =
      blockBytes s.block ++ runBytes (BitVec.ofNat 8 c.toNat) s.len := by
  unfold addPairToBlock
  rw [hc]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    Array.set!_eq_setIfInBounds, bind_pure_comp, map_pure, Nat.reduceAdd, Nat.toUInt8_eq,
    pure_bind]
  unfold blockBytes runBytes
  split
  · rename_i h3
    show List.map UInt8.toBitVec (List.foldl (fun b _ => b.push c) s.block _).data.toList = _
    rw [foldl_push, List.length_range', List.map_append, List.map_replicate, u8_bv]
  · rename_i h3
    show List.map UInt8.toBitVec
      ((List.foldl (fun b _ => b.push c) s.block _).push _).data.toList = _
    rw [show ∀ (bs : ByteArray) (x : UInt8), (bs.push x).data.toList = bs.data.toList ++ [x] from
      fun bs x => Array.toList_push .., foldl_push]
    simp [List.replicate_succ]
    rfl

/-- The Oracle's `addPairToBlock` on a pending run `c`: its loops as folds. -/
theorem apb_crc_inUse (s : Compress.Blocks.State) (c : UInt8) (hc : s.ch = some c) :
    (addPairToBlock s).crc =
        List.foldl (fun b _ => Crc.updateByte b c) s.crc (List.range' 0 s.len) ∧
      (addPairToBlock s).inUse = (if s.len ≤ 3 then s.inUse.setIfInBounds c.toNat true
        else (s.inUse.setIfInBounds c.toNat true).setIfInBounds (s.len - 4) true) ∧
      (addPairToBlock s).ch = s.ch ∧ (addPairToBlock s).len = s.len := by
  unfold addPairToBlock
  rw [hc]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    Array.set!_eq_setIfInBounds, bind_pure_comp, map_pure, Nat.reduceAdd, Nat.toUInt8_eq,
    pure_bind]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem table_size : Crc.table.size = 256 := by simp [Crc.table]

theorem crcTableWords_length : crcTableWords.length = 256 := by
  simp [crcTableWords, table_size]

/-- `crcRun` takes its first step first. -/
theorem crcRun_succ' (T : List (BitVec 32)) (chw : BitVec 32) (n : Nat) (crc : BitVec 32) :
    crcRun T chw (n + 1) crc = crcRun T chw n (crcStep T chw crc) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show crcStep T chw (crcRun T chw (n + 1) crc) =
      crcStep T chw (crcRun T chw n (crcStep T chw crc))
    rw [ih]

theorem idx_lt' (crc : UInt32) (c : UInt8) : c.toNat ^^^ crc.toNat >>> 24 < 256 := by
  have h1 : crc.toNat >>> 24 < 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    have := crc.toNat_lt
    omega
  exact Nat.xor_lt_two_pow (n := 8) c.toNat_lt h1

/-- The table index `Crc.updateByte` computes is the one the code computes
(`eor w14, w10, w11, lsr #24`). -/
theorem idx_eq (crc : UInt32) (c : UInt8) :
    ((crc >>> 24) ^^^ c.toUInt32).toNat &&& 0xff =
      (BitVec.ofNat 32 c.toNat ^^^ crc.toBitVec >>> 24).toNat := by
  simp only [UInt32.toNat_xor, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32, BitVec.toNat_xor,
    BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec]
  rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_comm]
  have h1 := idx_lt' crc c
  have h2 := c.toNat_lt
  simp only [Nat.mod_eq_of_lt (show c.toNat < 2 ^ 32 by omega)]
  rw [show UInt32.toNat 24 % 32 = 24 from rfl, Nat.mod_eq_of_lt h1]

theorem getElem!_bv (t : Array UInt32) (i : Nat) (hi : i < t.size) :
    t[i]!.toBitVec = ((t.toList.map UInt32.toBitVec)[i]?).getD 0 := by
  rw [getElem!_pos t i hi]
  simp [hi]

/-- One `Crc.updateByte` is one `BZ_UPDATE_CRC` (`crcStep`) on the table's words. -/
theorem updateByte_bv (crc : UInt32) (c : UInt8) :
    (Crc.updateByte crc c).toBitVec =
      crcStep crcTableWords (BitVec.ofNat 32 c.toNat) crc.toBitVec := by
  have hs := table_size
  unfold Crc.updateByte crcStep crcTableWords
  rw [idx_eq]
  generalize Crc.table = t at hs ⊢
  have hi : (BitVec.ofNat 32 c.toNat ^^^ crc.toBitVec >>> 24).toNat < t.size := by
    rw [← idx_eq, hs]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [UInt32.toBitVec_xor, getElem!_bv t _ hi, BitVec.xor_comm]
  congr 1

theorem foldl_crc (c : UInt8) (l : List Nat) (crc : UInt32) :
    (l.foldl (fun b _ => Crc.updateByte b c) crc).toBitVec =
      crcRun crcTableWords (BitVec.ofNat 32 c.toNat) l.length crc.toBitVec := by
  induction l generalizing crc with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, updateByte_bv, List.length_cons, crcRun_succ']

/-- `blockCRC` after `addPairToBlock`: `len` updates with the byte (as
`Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse`, `proofs/Bzip2/Proofs/Rle/Split.lean:143`). -/
theorem apb_crc (s : Compress.Blocks.State) (c : UInt8) (hc : s.ch = some c) :
    (addPairToBlock s).crc.toBitVec =
      crcRun crcTableWords (BitVec.ofNat 32 c.toNat) s.len s.crc.toBitVec := by
  rw [(apb_crc_inUse s c hc).1, foldl_crc, List.length_range']

theorem inUseBytes_set (u : Array Bool) (i : Nat) :
    inUseBytes (u.setIfInBounds i true) = (inUseBytes u).set i 1#8 := by
  simp [inUseBytes, List.map_set]

/-- `inUse` after `addPairToBlock`: the byte's flag set, and for `len ≥ 4` the flag of
`len - 4` (`bzlib.c:238`). -/
theorem apb_inUse (s : Compress.Blocks.State) (c : UInt8) (hc : s.ch = some c) :
    inUseBytes (addPairToBlock s).inUse = useBytes (inUseBytes s.inUse) c.toNat s.len := by
  rw [(apb_crc_inUse s c hc).2.1]
  unfold useBytes
  split <;> simp [inUseBytes_set]

theorem runBytes_length (c : BitVec 8) (len : Nat) : (runBytes c len).length = runLen len := by
  unfold runBytes runLen
  split <;> simp

theorem blockBytes_length (b : ByteArray) : (blockBytes b).length = b.size := by
  show (b.data.toList.map UInt8.toBitVec).length = b.data.size
  simp

/-- `addPairToBlock` adds `runLen len` bytes to the block. -/
theorem apb_size (s : Compress.Blocks.State) (c : UInt8) (hc : s.ch = some c) :
    (addPairToBlock s).block.size = s.block.size + runLen s.len := by
  rw [← blockBytes_length, apb_block s c hc, List.length_append, blockBytes_length,
    runBytes_length]

/-! ## The table -/

/-- The bytes the data atom of `BZ2_crc32Table` (`crctable.c:31-99`; the symbol is the atom at
offset 0, `Bzip2ProofLib/Atoms/Crctable.lean:107`) starts with are the Oracle's table: the
table the contract asks for is the library's, which the library never writes (only
`BZ_UPDATE_CRC` names it: `bzlib_private.h:167-172`). -/
theorem crcTableBytes_eq_atom : bZ2_crc32TableAtom.bytes = crcTableBytes := by
  decide +kernel

/-! ## The contract -/

/-- The Oracle contract is the machine-level one at the values the C code leaves. -/
theorem spec_eq (tbl bp : BitVec 64) (st : Compress.Blocks.State) (c : UInt8)
    (hc : st.ch = some c) (R : List (BitVec 8)) (dq dqT : Dfrac) :
    addPairToBlockSpec tbl bp st R dq dqT =
      modelSpec tbl bp (wordsBytes crcTableWords) (BitVec.ofNat 32 c.toNat)
        (BitVec.ofNat 32 st.len) (blockBytes st.block).length (inUseBytes st.inUse)
        st.crc.toBitVec (blockBytes st.block ++ R) ((blockBytes st.block).length + runLen st.len)
        (useBytes (inUseBytes st.inUse) c.toNat st.len)
        (crcRun crcTableWords (BitVec.ofNat 32 c.toNat) st.len st.crc.toBitVec)
        (blockBytes st.block ++ runBytes (BitVec.ofNat 8 c.toNat) st.len ++
          R.drop (runLen st.len)) dq dqT := by
  have ⟨_, _, hch, hlen⟩ := apb_crc_inUse st c hc
  unfold addPairToBlockSpec modelSpec fields modelFields
  rw [apb_block st c hc, apb_size st c hc, apb_crc st c hc, apb_inUse st c hc, hch, hlen, hc,
    blockBytes_length, Nat.add_sub_cancel_left]
  rfl

/-- **`add_pair_to_block`, as compiled by clang -O2 for AArch64, is the Oracle's
`addPairToBlock`.** For every placement `pl` of its code atom (the 312 bytes of
`.text.add_pair_to_block` in `bzlib.o`) and every call that follows AAPCS64 with `s` owning the
six fields holding the Oracle state `st` (`Spec.fields`; `block = bp`, `state_in_ch`,
`state_in_len` under any fraction `dq`), `bp` pointing to `st.block` then `R`, and
`BZ2_crc32Table` holding the Oracle's `Crc.table` (under any fraction `dqT`), when

* there is a pending byte, `st.ch = some c`: `state_in_ch < 256`, which both callers test first
  (`flush_RL`, `bzlib.c:254`; `ADD_CHAR_TO_BLOCK`, `bzlib.c:277`); with `256` the C code would
  set `inUse[256]`, a byte past the array (`bzlib.c:223`);
* `1 ≤ st.len ≤ 255`: a pending byte always has a run of 1 to 255 (`bzlib.c:271`, `279-280` set
  `state_in_ch` with `state_in_len` 1, `bzlib.c:282` grows it only below 255, `bzlib.c:275-276`);
  with `0` the C code would set `inUse[-4]` (`bzlib.c:238`);
* `st.inUse.size = 256`: `inUse` is the 256 bytes of `Bool inUse[256]`;
* the buffer has room for the new block, `(addPairToBlock st).block.size ≤ st.block.size +
  R.length` (at most 5 more bytes; the block is `arr2`, `(n + BZ_N_OVERSHOOT) * 4` bytes,
  `bzlib.c:176-178`, `198`, and `nblock` stays below `nblockMAX + 10 = 100000 * blockSize100k - 9`,
  `bzlib.c:194`, `298`, `314`, `385`), and the new `nblock` is an `Int32`,
  `(addPairToBlock st).block.size < 2 ^ 31`,

the call returns to `x30` (`AbiCallOk` is total correctness: no fault, and it terminates) with
the callee-saved registers and `sp` preserved, no stack used, all other memory unchanged, the
fields holding `addPairToBlock st` and `bp` pointing to its block then the rest of `R`
(`Spec.addPairToBlockSpec`). -/
theorem add_pair_to_block_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bp : BitVec 64) (st : Compress.Blocks.State) (c : UInt8) (R : List (BitVec 8))
    (dq dqT : Dfrac) (hc : st.ch = some c) (hlen1 : 1 ≤ st.len) (hlen : st.len ≤ 255)
    (hU : st.inUse.size = 256)
    (hroom : (addPairToBlock st).block.size ≤ st.block.size + R.length)
    (hnb : (addPairToBlock st).block.size < 2 ^ 31) :
    AbiCallOk onExit (pl.atomAddr add_pair_to_blockAtom.id)
      (CodeAtomLoaded add_pair_to_blockAtom pl)
      (addPairToBlockSpec (pl.symAddr "BZ2_crc32Table") bp st R dq dqT).toAbiSpec := by
  rw [apb_size st c hc] at hroom hnb
  rw [spec_eq _ _ st c hc]
  exact add_pair_to_block_model onExit pl bp crcTableWords c.toNat st.len (blockBytes st.block) R
    (inUseBytes st.inUse) st.crc.toBitVec dq dqT crcTableWords_length c.toNat_lt hlen1 hlen
    (by simp [inUseBytes, hU]) (by rw [blockBytes_length]; omega) (by omega)

end Bzip2ProofLib.Fn.add_pair_to_block

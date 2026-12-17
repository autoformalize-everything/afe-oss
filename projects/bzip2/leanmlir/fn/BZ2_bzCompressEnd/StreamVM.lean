import BZ2_bzCompressEnd.Refines

/-!
# Allocator contract for the stream VM

The external callback passed by `lane_prepare` (`stream_vm.c:190-195`) decrements
the lane's signed `long allocs` and frees its argument (`stream_vm.c:181-188`).
In the x86-64 layout the stream starts at lane byte 8 and the counter at lane byte 96
(`stream_vm.c:153-165`). The lane itself can be embedded in a larger block, as in
`stream_vm.c:264-276`. The model uses SLLVM for the counter operations and models
libc `free` as retirement of the supplied live allocation.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

open LeanMLIR Bzip2LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Oracle.Stream

/-- The bit offset of `allocs` relative to the containing block. -/
private def counterBit (ctx : Pointer) : Nat := 8 * (ctx.offset.toNat + 96)

/-- The callback may write the eight bytes of `allocs` in the lane's block. -/
def vmWrites (ctx : Pointer) : FreeWrites :=
  fun id i => id = ctx.id ∧ counterBit ctx ≤ i ∧ i < counterBit ctx + 64

/-- The lane counter is in bounds and represents the number of live lane allocations
as a nonnegative signed long. -/
def VmValid (pool : List BlockId) (ctx : Pointer) (s : GlobalState) : Prop :=
  ∃ b : LiveBlock, s.mem.mem[ctx.id]? = some (.live b) ∧
    ctx.offset.toNat + 104 ≤ b.length ∧ ctx.offset.toNat + 104 ≤ 2 ^ 64 ∧
    (decode pool none s).live < 2 ^ 63 ∧
    b.bytes.extractLsb' (counterBit ctx) 64 = BitVec.ofNat 64 (decode pool none s).live

/-- The external effect of `vm_free` in `stream_vm.c:181-188`. -/
def vmFree (ctx q : Pointer) : EffectM Unit := do
  if same q nullPtr then
    pure ()
  else
    let address := SLLVM.ptradd (ptr ctx) (.value (96#64))
    let count ← liftM (SLLVM.load address 64)
    liftM (SLLVM.store address (LLVM.add count (.value (-1#64)) ⟨true, false⟩))
    modifyThe GlobalState (fun s => release s q)

private theorem decrement (n : Nat) (hpos : 0 < n) (hmax : n < 2 ^ 63) :
    LLVM.add (.value (BitVec.ofNat 64 n)) (.value (-1#64)) ⟨true, false⟩ =
      .value (BitVec.ofNat 64 (n - 1)) := by
  have signed : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
  have minus : (-1#64 : BitVec 64).toInt = -1 := by decide
  have noOverflow : (BitVec.ofNat 64 n).saddOverflow (-1#64) = false := by
    rw [BitVec.saddOverflow, signed, minus]
    simp
    omega
  have split : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  simp only [LLVM.add, PoisonOr.value_bind, noOverflow, Bool.false_eq_true,
    and_false, false_and, ite_false, LLVM.add?_eq]
  rw [split, BitVec.add_assoc, show (1#64 + -1#64) = 0#64 from by decide, BitVec.add_zero]

/-- The counter store followed by libc free has the footprint of `vm_free`. -/
private theorem vm_free_effect {s : GlobalState} {ctx q : Pointer} {block : LiveBlock}
    (hb : s.mem.mem[ctx.id]? = some (.live block))
    (w : BitVec 64) :
    let written := { s with mem := ⟨s.mem.mem.insert ctx.id (.live
      { block with bytes := storeBits block.bytes (counterBit ctx) w })⟩ }
    FreeEffect (vmWrites ctx) s q (release written q) := by
  dsimp only
  refine ⟨by simp [release], rfl, ?_⟩
  intro id hd
  rw [release_other _ _ _ hd]
  by_cases h : id = ctx.id
  · subst id
    rw [hb]
    refine ⟨{ block with bytes := storeBits block.bytes (counterBit ctx) w }, by simp, rfl, ?_⟩
    intro i hi hw
    rw [getLsbD_storeBits _ _ _ _ hi, ite_eq_right]
    exact fun range => hw ⟨rfl, range⟩
  · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, Ne.symm h, ite_false]
    cases hb' : s.mem.mem[id]? with
    | none => trivial
    | some b =>
      cases b with
      | dead => trivial
      | live b => exact ⟨b, rfl, rfl, fun _ _ _ => rfl⟩

theorem vm_free {s : GlobalState} {ctx q : Pointer} {pool : List BlockId}
    (hn : pool.Nodup) (hctx : ctx.id ∉ pool) (hv : VmValid pool ctx s)
    (ha : Allocation s pool q) :
    ∃ t, vmFree ctx q s = .value ((), t) ∧ VmValid pool ctx t ∧
      FreeEffect (vmWrites ctx) s q t := by
  obtain ⟨block, hb, hin, h64, hmax, hword⟩ := hv
  have hne : ctx.id ≠ q.id := fun eq => hctx (eq ▸ ha.member)
  let n := (decode pool none s).live
  let w := BitVec.ofNat 64 (n - 1)
  let newBlock := { block with bytes := storeBits block.bytes (counterBit ctx) w }
  let written := { s with mem := ⟨s.mem.mem.insert ctx.id (.live newBlock)⟩ }
  let t := release written q
  have effect : FreeEffect (vmWrites ctx) s q t := vm_free_effect hb w
  have count : (decode pool none t).live + 1 = n := effect.count hn ha none
  refine ⟨t, ?_, ?_, effect⟩
  · have hl := load_word (d := 96) hb hin h64
    have hs := store_word (d := 96) hb hin h64 w
    let address := SLLVM.ptradd (ptr ctx) (.value (96#64))
    change (liftM (SLLVM.load address 64) : EffectM _) s =
      .value (.value (block.bytes.extractLsb' (counterBit ctx) 64), s) at hl
    change (liftM (SLLVM.store address
      (.value (BitVec.ofNat 64 ((decode pool none s).live - 1)))) : EffectM Unit) s =
        .value ((), written) at hs
    rw [hword] at hl
    dsimp only [address] at hl hs
    have hd := decrement (decode pool none s).live (by omega) hmax
    simp only [vmFree, same_false ha.ne_null, Bool.false_eq_true, ite_false,
      EffectM.bind_eq, hl, PoisonOr.value_bind, hd, hs]
    rfl
  · refine ⟨newBlock, ?_, hin, h64, by omega, ?_⟩
    · rw [release_other _ _ _ hne]
      simp [written]
    · change (storeBits block.bytes (counterBit ctx) w).extractLsb' (counterBit ctx) 64 = _
      have fits : counterBit ctx + 64 ≤ 8 * block.length := by unfold counterBit; omega
      rw [extract_storeBits_same _ _ _ fits]
      exact congrArg (BitVec.ofNat 64) (by omega)

theorem vm_free_spec {X : Env} {fp ctx : Pointer} {pool : List BlockId}
    (hfp : fp ≠ nullPtr) (hn : pool.Nodup) (hctx : ctx.id ∉ pool)
    (hcall : ∀ q, X.callPtr (ptr fp) [.ptr, .ptr] [] (.cons (ptr ctx) (.cons (ptr q) .nil)) =
      (do vmFree ctx q; pure .nil)) :
    FreeSpec X pool fp ctx (VmValid pool ctx) (vmWrites ctx) := by
  refine ⟨hfp, fun s q hv ha => ?_⟩
  obtain ⟨t, hrun, valid, effect⟩ := vm_free hn hctx hv ha
  refine ⟨t, ?_, valid, effect⟩
  rw [hcall q]
  simp only [EffectM.bind_eq, hrun, PoisonOr.value_bind, EffectM.pure_eq]

/-- The embedded stream starts eight bytes into the lane. -/
def vmStream (ctx : Pointer) : Pointer := ⟨ctx.id, ctx.offset + 8#64⟩

private theorem vmStream_offset {ctx : Pointer} (h64 : ctx.offset.toNat + 104 ≤ 2 ^ 64) :
    (vmStream ctx).offset.toNat = ctx.offset.toNat + 8 := by
  simp only [vmStream, BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem vm_close_readOnly {ctx e : Pointer} (h64 : ctx.offset.toNat + 104 ≤ 2 ^ 64)
    (hne : (vmStream ctx).id ≠ e.id) :
    CloseReadOnly (vmWrites ctx) (vmStream ctx) e := by
  have streamField (d : Nat) (hd : d ≤ 72) : ReadOnly (vmWrites ctx) (vmStream ctx) d := by
    intro i _ hi ⟨_, hlo, _⟩
    rw [vmStream_offset h64] at hi
    unfold counterBit at hlo
    omega
  have stateField (d : Nat) : ReadOnly (vmWrites ctx) e d := by
    intro i _ _ hw
    exact hne hw.1.symm
  exact ⟨streamField 48 (by decide), streamField 64 (by decide), streamField 72 (by decide),
    stateField 32, stateField 40⟩

theorem VmValid.clear {ctx : Pointer} {pool : List BlockId} {u t : GlobalState}
    (hv : VmValid pool ctx u) (hc : Cleared u (vmStream ctx) t) : VmValid pool ctx t := by
  have count := congrArg Alloc.live (decode_clear hc pool none)
  obtain ⟨block, hb, hin, h64, hmax, hword⟩ := hv
  obtain ⟨b, hb', rfl⟩ := hc
  change u.mem.mem[ctx.id]? = some (.live b) at hb'
  rw [hb] at hb'
  cases hb'
  let off := 8 * ((vmStream ctx).offset.toNat + 48)
  let b' := { block with bytes := storeBits block.bytes off (0#64) }
  refine ⟨b', ?_, hin, h64, by omega, ?_⟩
  · change (u.mem.mem.insert ctx.id (.live b'))[ctx.id]? = _
    rw [Std.HashMap.getElem?_insert_self]
  · dsimp only [b', off]
    rw [extract_storeBits_other, hword, count]
    left
    rw [vmStream_offset h64]
    unfold counterBit
    omega

/-- A successful close of the VM stream leaves its actual bookkeeping counter in agreement
with the Oracle allocator, including after the null store. -/
theorem vm_close_refines {X : Env} {s : GlobalState} {ctx e a b c fp : Pointer}
    {pool : List BlockId} (hfp : fp ≠ nullPtr) (hn : pool.Nodup) (hctx : ctx.id ∉ pool)
    (hcall : ∀ q, X.callPtr (ptr fp) [.ptr, .ptr] [] (.cons (ptr ctx) (.cons (ptr q) .nil)) =
      (do vmFree ctx q; pure .nil))
    (hv : VmValid pool ctx s) (h : Ready s pool (vmStream ctx) e a b c fp ctx)
    (ha : a ≠ nullPtr) (hb : b ≠ nullPtr) (hc : c ≠ nullPtr)
    (state : Compress.State) (failIn : Option Nat) :
    ∃ t, (sem X (args (vmStream ctx)) : StateT GlobalState PoisonOr _) s =
        .value (.cons (v32 Status.ok.code) .nil, t) ∧
      Field t (vmStream ctx) 48 nullPtr ∧ VmValid pool ctx t ∧
      (decode pool failIn t).live + 4 = (decode pool failIn s).live ∧
      decode pool failIn t = Compress.close state (decode pool failIn s) := by
  have h64 : ctx.offset.toNat + 104 ≤ 2 ^ 64 := by
    obtain ⟨_, _, _, h64, _, _⟩ := hv
    exact h64
  obtain ⟨t, _, run, _, valid, clear, field, count, oracle⟩ :=
    bzCompressEnd_refines (vm_free_spec hfp hn hctx hcall) hv h
      (vm_close_readOnly h64 h.separate) hn ha hb hc state failIn
  exact ⟨t, run, field, valid.clear clear, count, oracle⟩

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

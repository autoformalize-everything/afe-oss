import fn.copy_input_until_stop.Layout
import Bzip2.Bridge.Proofs.Stack
import Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput

/-!
# `copy_input_until_stop`: one pass of its loops

The function has two loops, one while the stream is running (`bzlib.c:297-307`) and one for the
other modes (`bzlib.c:312-326`). Their bodies are the same macro `ADD_CHAR_TO_BLOCK`
(`bzlib.c:260-284`) and the same updates of the stream, lifted twice under different labels.

* `Reach`: a number of block steps from one label and memory to another.
* `Loop`: what each block of a body does to `cur`, for either copy: `loop_run`, `loop_other`.
* `add_char`: `ADD_CHAR_TO_BLOCK` is the Oracle's `addCharToBlock`. The call of
  `add_pair_to_block` (`bzlib.c:278`) goes through its `Spec`, whose precondition `pair_hyps`
  proves.
* `pass`: a whole pass, to the end of the stream's updates.
-/

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks
open Bzip2.Bridge.Fn.add_pair_to_block (est blk toInt_ofNat32 toInt_signExtend_ofNat32
  toInt_setWidth64_ofNat32 saddOverflow_one ofNat_add_one32 ofNat32_beq runBytes Table)

attribute [local irreducible] esBytes zBytes est blk writeBytes cur

/-! ## Block steps -/

/-- `k` blocks lead from label `l` and memory `M` to label `l'` and memory `M'`. -/
def Reach (E : Env) (k : Nat) (l : Label) (M : Mem) (l' : Label) (M' : Mem) : Prop :=
  ∀ fuel, (Step.run (step E) (fuel + k) l).run M = (Step.run (step E) fuel l').run M'

theorem Reach.one {E : Env} {l l' : Label} {M M' : Mem}
    (h : (step E l).run M = .ok (.jump l', M')) : Reach E 1 l M l' M' := fun fuel => by
  rw [run_step_succ, h]

theorem Reach.trans {E : Env} {k k' : Nat} {l l' l'' : Label} {M M' M'' : Mem}
    (h : Reach E k l M l' M') (h' : Reach E k' l' M' l'' M'') : Reach E (k + k') l M l'' M'' :=
  fun fuel => by rw [show fuel + (k + k') = fuel + k' + k by omega, h, h']

theorem run_jump_ite {L R : Type} (c : Bool) (a b : L) (M : Mem) :
    ((if c = true then pure (.jump a) else pure (.jump b) : Bridge.M (Step L R))).run M =
      .ok (.jump (if c = true then a else b), M) := by
  cases c <;> rfl

theorem run_add_wrap (a b : BitVec 32) (m : Mem) :
    (add false false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a + b), m) :=
  run_add (by simp) (by simp)

theorem zext_byte (x : UInt8) : x.toBitVec.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## Offsets -/

section
variable {glob : String → Ptr} {m : Mem} {L : Lay}

/-- The addresses of the `EState`'s fields, with the offsets of the lifted code. -/
theorem geps (h : Wf glob m L) (V : Vals) (d : Nat) [d.AtLeastTwo]
    (hd : (OfNat.ofNat d : Nat) ≤ 652) :
    (gep (.mem L.sb (L.so : Int)) [(OfNat.ofNat d : Int)]).run (cur m L V) =
      .ok (.mem L.sb ((L.so + OfNat.ofNat d : Nat) : Int), cur m L V) := by
  have := (ops h V).gs (OfNat.ofNat d) hd
  rwa [Nat.cast_ofNat] at this

/-- The addresses of the stream's fields. -/
theorem gepz (h : Wf glob m L) (V : Vals) (d : Nat) [d.AtLeastTwo]
    (hd : (OfNat.ofNat d : Nat) ≤ 20) :
    (gep (.mem L.zb (L.zo : Int)) [(OfNat.ofNat d : Int)]).run (cur m L V) =
      .ok (.mem L.zb ((L.zo + OfNat.ofNat d : Nat) : Int), cur m L V) := by
  have := (ops h V).gz (OfNat.ofNat d) hd
  rwa [Nat.cast_ofNat] at this

end

/-! ## The blocks of a body -/

/-- What the blocks of a loop's body do to `cur`. The labels are those of the running loop; the
other loop has its own (`loop_other`). -/
structure Loop (E : Env) (m : Mem) (L : Lay) (l18 : Label)
    (l28 l32 l64 l68 l72 l76 l77 : Bits 32 → Label) (l80 l85 l106 l112 : Label) : Prop where
  /-- `zchh != zs->state_in_ch` (`bzlib.c:264`), with `zchh` the byte at `next_in`. -/
  h18 : ∀ (V : Vals) (x : UInt8),
    (load 8 V.next 1).run (cur m L V) = .ok (Bits.ofBitVec x.toBitVec, cur m L V) →
    (step E l18).run (cur m L V) = .ok (.jump (if (BitVec.ofNat 32 x.toNat != V.ch) = true then
      l28 (BitVec.ofNat 32 x.toNat) else l64 (BitVec.ofNat 32 x.toNat)), cur m L V)
  /-- `zs->state_in_len == 1` (`bzlib.c:265`). -/
  h28 : ∀ (V : Vals) (i : BitVec 32), (step E (l28 i)).run (cur m L V) =
    .ok (.jump (if (V.len == 1) = true then l32 i else l64 i), cur m L V)
  /-- The fast track (`bzlib.c:266-271`). -/
  h32 : ∀ (V : Vals) (i : BitVec 32) (c : UInt8) (n : Nat) (crc : UInt32),
    V.ch = BitVec.ofNat 32 c.toNat → V.nb = BitVec.ofNat 32 n → V.d.length = n →
    V.crc = crc.toBitVec → L.n0 ≤ n → L.bo + n < L.ob.bytes.size → n + 1 < 2 ^ 31 →
    (step E (l32 i)).run (cur m L V) = .ok (.jump l85, cur m L { V with
      crc := (Crc.updateByte crc c).toBitVec, u := fun j => j == c.toNat || V.u j
      d := V.d ++ [c], nb := BitVec.ofNat 32 (n + 1), ch := i })
  /-- `zchh != zs->state_in_ch` (`bzlib.c:275`). -/
  h64 : ∀ (V : Vals) (i : BitVec 32), (step E (l64 i)).run (cur m L V) =
    .ok (.jump (if (i != V.ch) = true then l72 i else l68 i), cur m L V)
  /-- `zs->state_in_len == 255` (`bzlib.c:276`). -/
  h68 : ∀ (V : Vals) (i : BitVec 32), (step E (l68 i)).run (cur m L V) =
    .ok (.jump (if (V.len == 255) = true then l72 i else l80), cur m L V)
  /-- `zs->state_in_ch < 256` (`bzlib.c:277`). -/
  h72 : ∀ (V : Vals) (i : BitVec 32), (step E (l72 i)).run (cur m L V) =
    .ok (.jump (if (BitVec.ult V.ch 256) = true then l76 i else l77 i), cur m L V)
  /-- `add_pair_to_block ( zs )` (`bzlib.c:278`). -/
  h76 : ∀ (M M' : Mem) (r : Val) (i : BitVec 32),
    (E.call "add_pair_to_block" [.ptr (.mem L.sb (L.so : Int))]).run M = .ok (r, M') →
    (step E (l76 i)).run M = .ok (.jump (l77 i), M')
  /-- A new run (`bzlib.c:279-280`). -/
  h77 : ∀ (V : Vals) (i : BitVec 32), (step E (l77 i)).run (cur m L V) =
    .ok (.jump l85, cur m L { V with ch := i, len := 1 })
  /-- `zs->state_in_len++` (`bzlib.c:282`). -/
  h80 : ∀ (V : Vals) (n : Nat), V.len = BitVec.ofNat 32 n → n + 1 < 2 ^ 31 →
    (step E l80).run (cur m L V) = .ok (.jump l85,
      cur m L { V with len := BitVec.ofNat 32 (n + 1) })
  /-- `next_in++; avail_in--; total_in_lo32++` and the test for a carry (`bzlib.c:303-306`). -/
  h85 : ∀ (V : Vals) (p : Ptr),
    (gep V.next [1]).run (cur m L V) = .ok (p, cur m L V) →
    (step E l85).run (cur m L V) = .ok (.jump (if (V.lo + 1 == 0) = true then l106 else l112),
      cur m L { V with next := p, avail := V.avail + BitVec.ofInt 32 (-1), lo := V.lo + 1 })
  /-- `total_in_hi32++` (`bzlib.c:306`). -/
  h106 : ∀ V : Vals, (step E l106).run (cur m L V) =
    .ok (.jump l112, cur m L { V with hi := V.hi + 1 })

section
variable {E : Env} {m : Mem} {L : Lay}

/-- The pieces of the index into `BZ2_crc32Table` and of `BZ_UPDATE_CRC`, as the lifted code
computes them. -/
theorem trunc_zext (c : UInt8) :
    ((BitVec.ofNat 32 c.toNat).setWidth 8) = c.toBitVec := add_pair_to_block.ch_byte c

/-- The blocks of one copy of the body, proved by running each on `cur`. -/
macro "loop_tac" h:term:max bs:Lean.Parser.Tactic.simpLemma,* : tactic => `(tactic|
  (constructor
   case h18 =>
     intro V x hx
     simp only [step, $bs,*, run_bind, (ops $h V).gs0, (ops $h V).lstrm, (ops $h V).gz0,
       (ops $h V).lnext, hx, geps $h V 92 (by norm_num), (ops $h V).lch, bits_simp,
       Bits.run_branch, run_jump_ite, zext_byte]
   case h28 =>
     intro V i
     simp only [step, $bs,*, run_bind, geps $h V 96 (by norm_num), (ops $h V).llen, bits_simp,
       Bits.run_branch, run_jump_ite]
   case h32 =>
     intro V i c n crc hch hnb hd hcrc h0 hroom hn
     obtain ⟨tb, tof, ot, ht, htb, htz⟩ := ($h).table
     have hc : c.toNat < 256 := c.toNat_lt
     have hT : ∀ V, (cur m L V)[tb]? = some ot := fun V => by
       rw [cur_ne V ht.ne htb htz]; exact ht.obj
     have hS := fun (V' : Vals) (hd' : V'.d = V.d) =>
       store_blk $h V' n (by rw [hd']; exact hd) h0 hroom c
     simp only [step, $bs,*, run_bind, geps $h _ 92 (by norm_num), geps $h _ 648 (by norm_num),
       geps $h _ 128 (by norm_num), geps $h _ 64 (by norm_num), geps $h _ 108 (by norm_num),
       (ops $h _).lch, (ops $h _).lcrc, (ops $h _).lblock, (ops $h _).lnb, (ops $h _).scrc,
       (ops $h _).snb, (ops $h _).sch, hch, hnb, hcrc, bits_simp, trunc_zext,
       run_shl (show (8 : BitVec 32).toNat < 32 by decide),
       run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
       show (8 : BitVec 32).toNat = 8 from rfl, show (24 : BitVec 32).toNat = 24 from rfl,
       Bits.run_index, add_pair_to_block.gep_table ht _ (add_pair_to_block.idx_lt crc c) _ (hT _),
       add_pair_to_block.load_table ht _ (add_pair_to_block.idx_lt crc c) _ (hT _),
       add_pair_to_block.crc_step, toInt_setWidth64_ofNat32 c.toNat (by omega),
       gep_u $h _ c.toNat hc, store_u $h _ c.toNat hc, toInt_signExtend_ofNat32 n (by omega),
       gep_blk $h _ n (by omega), hS,
       run_add_nsw (by rw [saddOverflow_one n hn]; simp), ofNat_add_one32, run_pure]
   case h64 =>
     intro V i
     simp only [step, $bs,*, run_bind, geps $h V 92 (by norm_num), (ops $h V).lch, bits_simp,
       Bits.run_branch, run_jump_ite]
   case h68 =>
     intro V i
     simp only [step, $bs,*, run_bind, geps $h V 96 (by norm_num), (ops $h V).llen, bits_simp,
       Bits.run_branch, run_jump_ite]
   case h72 =>
     intro V i
     simp only [step, $bs,*, run_bind, geps $h V 92 (by norm_num), (ops $h V).lch, bits_simp,
       Bits.run_branch, run_jump_ite]
   case h76 =>
     intro M M' r i hc
     simp only [step, $bs,*, run_bind, hc, run_pure]
   case h77 =>
     intro V i
     simp only [step, $bs,*, run_bind, geps $h _ 92 (by norm_num), geps $h _ 96 (by norm_num),
       (ops $h _).sch, (ops $h _).slen, run_pure]
   case h80 =>
     intro V n hl hn
     simp only [step, $bs,*, run_bind, geps $h _ 96 (by norm_num), (ops $h _).llen,
       (ops $h _).slen, hl, run_add_nsw (by rw [saddOverflow_one n hn]; simp), ofNat_add_one32,
       run_pure]
   case h85 =>
     intro V p hp
     simp only [step, $bs,*, run_bind, (ops $h _).gs0, (ops $h _).lstrm, (ops $h _).gz0,
       (ops $h _).lnext, hp, (ops $h _).snext, gepz $h _ 8 (by norm_num),
       gepz $h _ 12 (by norm_num), (ops $h _).lavail, (ops $h _).savail, (ops $h _).llo,
       (ops $h _).slo, run_add_wrap, bits_simp, Bits.run_branch, run_jump_ite]
   case h106 =>
     intro V
     simp only [step, $bs,*, run_bind, (ops $h _).gs0, (ops $h _).lstrm,
       gepz $h _ 16 (by norm_num), (ops $h _).lhi, (ops $h _).shi, run_add_wrap, run_pure]))

/-- The running loop's body (`bzlib.c:302-306`). -/
theorem loop_run (h : Wf E.glob m L) :
    Loop E m L (.bb18 (.mem L.sb (L.so : Int))) (.bb28 (.mem L.sb (L.so : Int)))
      (.bb32 (.mem L.sb (L.so : Int))) (.bb64 (.mem L.sb (L.so : Int)))
      (.bb68 (.mem L.sb (L.so : Int))) (.bb72 (.mem L.sb (L.so : Int)))
      (.bb76 (.mem L.sb (L.so : Int))) (.bb77 (.mem L.sb (L.so : Int)))
      (.bb80 (.mem L.sb (L.so : Int))) (.bb85 (.mem L.sb (L.so : Int)))
      (.bb106 (.mem L.sb (L.so : Int))) (.bb112 (.mem L.sb (L.so : Int))) := by
  loop_tac h bb18, bb28, bb32, bb64, bb68, bb72, bb76, bb77, bb80, bb85, bb106

/-- The other loop's body (`bzlib.c:320-324`). -/
theorem loop_other (h : Wf E.glob m L) :
    Loop E m L (.bb134 (.mem L.sb (L.so : Int))) (.bb144 (.mem L.sb (L.so : Int)))
      (.bb148 (.mem L.sb (L.so : Int))) (.bb180 (.mem L.sb (L.so : Int)))
      (.bb184 (.mem L.sb (L.so : Int))) (.bb188 (.mem L.sb (L.so : Int)))
      (.bb192 (.mem L.sb (L.so : Int))) (.bb193 (.mem L.sb (L.so : Int)))
      (.bb196 (.mem L.sb (L.so : Int))) (.bb201 (.mem L.sb (L.so : Int)))
      (.bb222 (.mem L.sb (L.so : Int))) (.bb228 (.mem L.sb (L.so : Int))) := by
  loop_tac h bb134, bb144, bb148, bb180, bb184, bb188, bb192, bb193, bb196, bb201, bb222

end

/-! ## The Oracle's state in memory -/

/-- `state_in_ch` for the Oracle's `ch`: 256 when no run is pending (`init_RL`,
`bzlib.c:131-135`). -/
def chVal : Option UInt8 → BitVec 32
  | none => 256
  | some c => BitVec.ofNat 32 c.toNat

/-- The values of the fields for the Oracle's run-length state `S`, `next_in = p`,
`avail_in = A` and the 64-bit `total_in = T`. -/
def vals (a : Option (BitVec 32)) (S : State) (p : Ptr) (A T : Nat) : Vals where
  aie := a
  ch := chVal S.ch
  len := BitVec.ofNat 32 S.len
  nb := BitVec.ofNat 32 S.block.size
  u := fun i => S.inUse[i]!
  crc := S.crc.toBitVec
  d := S.block.data.toList
  next := p
  avail := BitVec.ofNat 32 A
  lo := BitVec.ofNat 32 T
  hi := BitVec.ofNat 32 (T / 2 ^ 32)

/-- With no run pending `state_in_len` is 0 (`init_RL`, `bzlib.c:134`), else it is from 1 to 255
(`bzlib.c:276-282`). -/
def RunLen (S : State) : Prop :=
  (S.ch = none → S.len = 0) ∧ ∀ c, S.ch = some c → 1 ≤ S.len ∧ S.len ≤ 255

/-- What the loops keep of the Oracle's state. -/
structure Good (L : Lay) (S : State) : Prop where
  run : RunLen S
  inUse_size : S.inUse.size = 256
  n0 : L.n0 ≤ S.block.size

/-- The room in the block: a block with fewer than `max` bytes may get 5 more. -/
structure Room (L : Lay) (max : Nat) : Prop where
  size : L.bo + max + 4 ≤ L.ob.bytes.size
  lt : max + 4 < 2 ^ 31

theorem runBytes_le (n : Nat) : runBytes n ≤ 5 := by
  unfold runBytes
  split <;> omega

theorem apb_inUse_size (S : State) : (addPairToBlock S).inUse.size = S.inUse.size := by
  rcases h : S.ch with _ | c
  · rw [Bzip2.Proofs.Rle.Split.addPairToBlock_none S h]
  · rw [(Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c h).2]
    split <;> simp

theorem apb_size_le (S : State) :
    S.block.size ≤ (addPairToBlock S).block.size ∧
      (addPairToBlock S).block.size ≤ S.block.size + 5 := by
  rcases h : S.ch with _ | c
  · rw [Bzip2.Proofs.Rle.Split.addPairToBlock_none S h]
    omega
  · rw [add_pair_to_block.apb_size S c h]
    have := runBytes_le S.len
    omega

/-- `ADD_CHAR_TO_BLOCK` keeps what the loops need, and adds at most 5 bytes to the block. -/
theorem good_add {L : Lay} {S : State} (h : Good L S) (x : UInt8) :
    Good L (addCharToBlock S x) ∧ (addCharToBlock S x).block.size ≤ S.block.size + 5 := by
  have h1 := apb_size_le S
  have h2 := h.n0
  unfold addCharToBlock
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    have h3 := h.run.2 x hc.1
    refine ⟨⟨⟨fun e => ?_, fun c _ => ?_⟩, h.inUse_size, h2⟩, by simp⟩
    · simp [hc.1] at e
    · simp only; omega
  · refine ⟨⟨⟨fun e => by simp at e, fun c _ => by simp⟩, ?_, ?_⟩, h1.2⟩
    · simp only [apb_inUse_size, h.inUse_size]
    · exact le_trans h2 h1.1

section
variable {E : Env} {m : Mem} {L : Lay} {max : Nat} {a : Option (BitVec 32)} {S : State} {p : Ptr}
  {A T : Nat} {c : UInt8}

/-- **The call meets `add_pair_to_block`'s precondition** (L3): `ADD_CHAR_TO_BLOCK` calls it with
a run pending (`bzlib.c:277`) and fewer than `nblockMAX` bytes in the block. -/
theorem pair_hyps (h : Wf E.glob m L) (hr : Room L max) (hg : Good L S) (hch : S.ch = some c)
    (hlt : S.block.size < max) :
    add_pair_to_block.Hyps E.glob (cur m L (vals a S p A T)) L.sb L.so L.bk L.bo
      { L.os with bytes := esBytes L.os.bytes L.so (vals a S p A T) }
      { L.ob with bytes := blk L.ob.bytes L.bo L.n0 S.block.data.toList } S c := by
  have hs := h.s_size
  have h5 := runBytes_le S.len
  have hz := hr.size
  have hm := hr.lt
  obtain ⟨tb, tof, ot, ht, htb, htz⟩ := h.table
  exact
    { s_obj := cur_sb h _
      s_live := h.s_live
      s_writable := h.s_writable
      s_align := h.s_align
      s_size := by simpa using hs
      ch_eq := hch
      ch_bytes := by rw [read_es_ch hs]; simp only [vals, hch, chVal]
      len_bytes := read_es_len hs
      len_pos := (hg.run.2 c hch).1
      len_le := (hg.run.2 c hch).2
      nblock_bytes := read_es_nb hs
      crc_bytes := read_es_crc hs
      inUse_size := hg.inUse_size
      inUse_bytes := fun i hi => read_es_u hs hi
      block_ptr := by rw [read_es_same hs (by omega) (by omega)]; exact h.block_ptr
      b_obj := cur_bk h _
      b_live := h.b_live
      b_writable := h.b_writable
      b_ne := h.b_ne
      b_room := by simp only [add_pair_to_block.blk_size]; omega
      nblock_lt := by omega
      table := ⟨tb, tof, ot, { ht with obj := (cur_ne _ ht.ne htb htz).trans ht.obj }⟩ }

/-- The call of `add_pair_to_block`, through its `Spec`. -/
theorem call_pair (h : Wf E.glob m L) (hr : Room L max) (hg : Good L S) (hch : S.ch = some c)
    (hlt : S.block.size < max) (hs : StackRoom E m 0)
    (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block")) :
    ∃ r, (E.call "add_pair_to_block" [.ptr (.mem L.sb (L.so : Int))]).run
      (cur m L (vals a S p A T)) = .ok (r, cur m L (vals a (addPairToBlock S) p A T)) := by
  have hy := pair_hyps (a := a) (p := p) (A := A) (T := T) h hr hg hch hlt
  obtain ⟨r, m', hrun, hpost⟩ := hc (add_pair_to_block.callArgs L.sb L.so) _
    (hs.of_same (cur_same h _)) ⟨_, _, _, _, _, _, _, _, rfl, hy⟩
  obtain ⟨-, hm⟩ := hpost _ _ _ _ _ _ _ _ rfl hy
  refine ⟨r, hrun.trans (congrArg _ (congrArg _ (hm.trans ?_)))⟩
  have hl := Bzip2.Proofs.Rle.Split.length_data S.block
  have key := after_pair h (vals a S p A T) (BitVec.ofNat 32 (addPairToBlock S).block.size)
    (fun i => (addPairToBlock S).inUse[i]!) (addPairToBlock S).crc.toBitVec
    (Bzip2.Spec.Rle1.pair c S.len) (by simp only [vals, hl]; exact hg.n0)
  have hv : ({ vals a S p A T with
      nb := BitVec.ofNat 32 (addPairToBlock S).block.size
      u := fun i => (addPairToBlock S).inUse[i]!
      crc := (addPairToBlock S).crc.toBitVec
      d := (vals a S p A T).d ++ Bzip2.Spec.Rle1.pair c S.len } : Vals) =
      vals a (addPairToBlock S) p A T := by
    have h2 := Bzip2.Proofs.Rle.Split.addPairToBlock_ch S
    simp only [vals, h2.1, h2.2, Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hch]
  rw [hv] at key
  rw [← key]
  have hd : (vals a S p A T).d = S.block.data.toList := rfl
  rw [hd, hl, ← Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hch]
  rfl

theorem ne_byte (x c : UInt8) :
    (BitVec.ofNat 32 x.toNat != BitVec.ofNat 32 c.toNat) = decide (x ≠ c) := by
  have hx := x.toNat_lt
  have hc := c.toNat_lt
  rw [bne, ofNat32_beq _ _ (by omega) (by omega)]
  by_cases e : x = c
  · simp [e]
  · have : x.toNat ≠ c.toNat := fun h => e (UInt8.toNat_inj.mp h)
    simp [e, this]

theorem ne_none (x : UInt8) : (BitVec.ofNat 32 x.toNat != (256 : BitVec 32)) = true := by
  have hx := x.toNat_lt
  rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl, bne,
    ofNat32_beq _ _ (by omega) (by omega)]
  simp
  omega

theorem ult_byte (c : UInt8) : BitVec.ult (BitVec.ofNat 32 c.toNat) 256 = true := by
  have hc := c.toNat_lt
  simp [BitVec.ult]
  omega

variable {l18 l80 l85 l106 l112 : Label} {l28 l32 l64 l68 l72 l76 l77 : Bits 32 → Label}

/-- **`ADD_CHAR_TO_BLOCK` (`bzlib.c:260-284`) is the Oracle's `addCharToBlock`**, with
`add_pair_to_block`'s `Spec` for the call. -/
theorem add_char (K : Loop E m L l18 l28 l32 l64 l68 l72 l76 l77 l80 l85 l106 l112)
    (h : Wf E.glob m L) (hr : Room L max) (hg : Good L S) (hlt : S.block.size < max)
    (hs : StackRoom E m 0) (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block"))
    (x : UInt8)
    (hx : (load 8 p 1).run (cur m L (vals a S p A T)) =
      .ok (Bits.ofBitVec x.toBitVec, cur m L (vals a S p A T))) :
    ∃ k ≤ 6, Reach E k l18 (cur m L (vals a S p A T)) l85
      (cur m L (vals a (addCharToBlock S x) p A T)) := by
  have hz := hr.size
  have hm := hr.lt
  have r18 := K.h18 (vals a S p A T) x hx
  have r28 := K.h28 (vals a S p A T) (BitVec.ofNat 32 x.toNat)
  have r64 := K.h64 (vals a S p A T) (BitVec.ofNat 32 x.toNat)
  have r68 := K.h68 (vals a S p A T) (BitVec.ofNat 32 x.toNat)
  have r72 := K.h72 (vals a S p A T) (BitVec.ofNat 32 x.toNat)
  simp only [show (vals a S p A T).ch = chVal S.ch from rfl,
    show (vals a S p A T).len = BitVec.ofNat 32 S.len from rfl] at r18 r28 r64 r68 r72
  -- The end of the general case: a new run of `x`.
  have r77 : ∀ S' : State, Reach E 1 (l77 (BitVec.ofNat 32 x.toNat)) (cur m L (vals a S' p A T)) l85
      (cur m L (vals a { S' with ch := some x, len := 1 } p A T)) := fun S' =>
    .one (K.h77 (vals a S' p A T) (BitVec.ofNat 32 x.toNat))
  rcases hch : S.ch with _ | c
  · -- No run pending.
    have hl := hg.run.1 hch
    have e1 : (BitVec.ofNat 32 S.len == (1 : BitVec 32)) = false := by rw [hl]; rfl
    simp only [hch, chVal, ne_none, e1, show BitVec.ult (256 : BitVec 32) 256 = false from rfl,
      ↓reduceIte, Bool.false_eq_true] at r18 r28 r64 r72
    have hS : addCharToBlock S x = { S with ch := some x, len := 1 } := by
      unfold addCharToBlock
      rw [Bzip2.Proofs.Rle.Split.addPairToBlock_none S hch, hch]
      rfl
    rw [hS]
    exact ⟨5, by omega, ((((Reach.one r18).trans (.one r28)).trans (.one r64)).trans
      (.one r72)).trans (r77 S)⟩
  · obtain ⟨h1, h255⟩ := hg.run.2 c hch
    simp only [hch, chVal, ne_byte, ult_byte, ↓reduceIte, decide_eq_true_eq] at r18 r28 r64 r68 r72
    obtain ⟨r, hcall⟩ := call_pair (a := a) (p := p) (A := A) (T := T) h hr hg hch hlt hs hc
    have r76 := K.h76 _ _ r (BitVec.ofNat 32 x.toNat) hcall
    have e1 : (BitVec.ofNat 32 S.len == (1 : BitVec 32)) = decide (S.len = 1) :=
      ofNat32_beq S.len 1 (by omega) (by omega)
    have e255 : (BitVec.ofNat 32 S.len == (255 : BitVec 32)) = decide (S.len = 255) :=
      ofNat32_beq S.len 255 (by omega) (by omega)
    simp only [e1, e255, decide_eq_true_eq] at r28 r68
    by_cases hxc : x = c
    · subst hxc
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at r18 r64
      by_cases hl : S.len = 255
      · -- A run of 255 bytes is cut.
        simp only [hl, ↓reduceIte] at r68
        have hS : addCharToBlock S x = { addPairToBlock S with ch := some x, len := 1 } := by
          unfold addCharToBlock
          rw [ite_neg (by simp [hl])]
        rw [hS]
        exact ⟨6, by omega, (((((Reach.one r18).trans (.one r64)).trans (.one r68)).trans
          (.one r72)).trans (.one r76)).trans (r77 (addPairToBlock S))⟩
      · -- The run grows.
        simp only [hl, ↓reduceIte] at r68
        have hS : addCharToBlock S x = { S with len := S.len + 1 } := by
          unfold addCharToBlock
          rw [ite_pos (by simp [hl, hch])]
        have r80 := K.h80 (vals a S p A T) S.len rfl (by omega)
        rw [hS]
        exact ⟨4, by omega, (((Reach.one r18).trans (.one r64)).trans (.one r68)).trans
          (.one r80)⟩
    · simp only [ne_eq, hxc, not_false_eq_true, ↓reduceIte] at r18 r64
      have hS : addCharToBlock S x = { addPairToBlock S with ch := some x, len := 1 } := by
        unfold addCharToBlock
        rw [ite_neg (by simp [hch, Ne.symm hxc])]
      rw [hS]
      by_cases hl : S.len = 1
      · -- The fast track.
        simp only [hl, ↓reduceIte] at r28
        have hd := Bzip2.Proofs.Rle.Split.length_data S.block
        have r32 := K.h32 (vals a S p A T) (BitVec.ofNat 32 x.toNat) c S.block.size S.crc
          (by simp only [vals, hch, chVal]) rfl hd rfl hg.n0 (by omega) (by omega)
        refine ⟨1 + 1 + 1, by omega, ((Reach.one r18).trans (.one r28)).trans ?_⟩
        have hb := Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hch
        have hn := add_pair_to_block.apb_size S c hch
        have hcrc := (Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c hch).1
        rw [hl] at hb hn hcrc
        have hv : cur m L (vals a { addPairToBlock S with ch := some x, len := 1 } p A T) =
            cur m L { vals a S p A T with
              crc := (Crc.updateByte S.crc c).toBitVec
              u := fun j => j == c.toNat || S.inUse[j]!
              d := S.block.data.toList ++ [c]
              nb := BitVec.ofNat 32 (S.block.size + 1)
              ch := BitVec.ofNat 32 x.toNat } := by
          rw [← cur_congr_u (V := vals a { addPairToBlock S with ch := some x, len := 1 } p A T)
            (u := fun j => j == c.toNat || S.inUse[j]!) fun i hi => by
              have := add_pair_to_block.apb_inUse S c hch hg.inUse_size i hi
              simp only [vals, this, hl]
              simp]
          congr 1
          simp only [vals, hb, hn, hcrc, hl, chVal]
          rfl
        rw [hv]
        exact .one r32
      · -- The run ends.
        simp only [hl, ↓reduceIte] at r28
        exact ⟨6, by omega, (((((Reach.one r18).trans (.one r28)).trans (.one r64)).trans
          (.one r72)).trans (.one r76)).trans (r77 (addPairToBlock S))⟩

/-- `total_in_lo32++; if (total_in_lo32 == 0) total_in_hi32++` counts in 64 bits. -/
theorem carry (T : Nat) :
    (BitVec.ofNat 32 (T + 1) == (0 : BitVec 32)) = decide ((T + 1) % 2 ^ 32 = 0) := by
  have : (BitVec.ofNat 32 (T + 1) = (0 : BitVec 32)) ↔ (T + 1) % 2 ^ 32 = 0 := by
    rw [← BitVec.toNat_inj]
    simp
  by_cases e : (T + 1) % 2 ^ 32 = 0
  · rw [decide_eq_true e, beq_iff_eq]; exact this.mpr e
  · rw [decide_eq_false e, beq_eq_false_iff_ne]; exact fun h => e (this.mp h)

theorem ofNat_pred32 (n : Nat) (h : 1 ≤ n) :
    BitVec.ofNat 32 n + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (n - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← ofNat_add_one32 u, BitVec.add_assoc,
    show (1 : BitVec 32) + BitVec.ofInt 32 (-1) = 0 by decide]
  simp

/-- One pass of either loop over its body: the byte `x` at `next_in` goes through
`ADD_CHAR_TO_BLOCK` and the stream moves on by one byte (`bzlib.c:302-306`, `bzlib.c:320-324`). -/
theorem pass (K : Loop E m L l18 l28 l32 l64 l68 l72 l76 l77 l80 l85 l106 l112)
    (h : Wf E.glob m L) (hr : Room L max) (hg : Good L S) (hlt : S.block.size < max)
    (hs : StackRoom E m 0) (hc : add_pair_to_block.Spec E (E.call "add_pair_to_block"))
    (hA : 1 ≤ A) (x : UInt8) (p' : Ptr)
    (hx : (load 8 p 1).run (cur m L (vals a S p A T)) =
      .ok (Bits.ofBitVec x.toBitVec, cur m L (vals a S p A T)))
    (hp : ∀ V, (gep p [1]).run (cur m L V) = .ok (p', cur m L V)) :
    ∃ k ≤ 8, Reach E k l18 (cur m L (vals a S p A T)) l112
      (cur m L (vals a (addCharToBlock S x) p' (A - 1) (T + 1))) := by
  obtain ⟨k, hk, r1⟩ := add_char K h hr hg hlt hs hc x hx
  have r85 := K.h85 (vals a (addCharToBlock S x) p A T) p' (hp _)
  simp only [show (vals a (addCharToBlock S x) p A T).lo = BitVec.ofNat 32 T from rfl,
    show (vals a (addCharToBlock S x) p A T).avail = BitVec.ofNat 32 A from rfl,
    ofNat_add_one32, ofNat_pred32 A hA, carry, decide_eq_true_eq] at r85
  by_cases e : (T + 1) % 2 ^ 32 = 0
  · simp only [e, ↓reduceIte] at r85
    have r106 := K.h106 { vals a (addCharToBlock S x) p A T with
      next := p', avail := BitVec.ofNat 32 (A - 1), lo := BitVec.ofNat 32 (T + 1) }
    refine ⟨k + 1 + 1, by omega, (r1.trans (.one r85)).trans ?_⟩
    have hv : vals a (addCharToBlock S x) p' (A - 1) (T + 1) =
        { vals a (addCharToBlock S x) p A T with
          next := p', avail := BitVec.ofNat 32 (A - 1), lo := BitVec.ofNat 32 (T + 1)
          hi := BitVec.ofNat 32 (T / 2 ^ 32) + 1 } := by
      simp only [vals, ofNat_add_one32, show (T + 1) / 2 ^ 32 = T / 2 ^ 32 + 1 by omega]
    rw [hv]
    exact .one r106
  · simp only [e, ↓reduceIte] at r85
    refine ⟨k + 1, by omega, r1.trans ?_⟩
    have hv : vals a (addCharToBlock S x) p' (A - 1) (T + 1) =
        { vals a (addCharToBlock S x) p A T with
          next := p', avail := BitVec.ofNat 32 (A - 1), lo := BitVec.ofNat 32 (T + 1) } := by
      simp only [vals, show (T + 1) / 2 ^ 32 = T / 2 ^ 32 by omega]
    rw [hv]
    exact .one r85

end

end Bzip2.Bridge.Fn.copy_input_until_stop

import Bzip2.Bridge.Semantics
import Bzip2.Bridge.Proofs.Attr
import Mathlib.Tactic

/-!
# The C bridge: what each operation does when it has no undefined behaviour

One `run` lemma per operation of `Bzip2.Bridge.Semantics`, under the conditions that rule out
UB, the unfolding of `Step.run`, and the byte views of integer arrays (`enc8`, `enc32`) with
their load and store lemmas: these are what the refinement proofs of lifted functions rewrite
with.

A proof starts from fully defined values (`Bits.ofBitVec`, written `↑v`: every bit of a value
defined, no tag) and from memory of fully defined bytes (`Byte.val`, `encode`, `decode`), so the
specialised lemmas below give fully defined results. For these inputs the operations on
`Bits` become the operations on `BitVec` they were before undefined bits were tracked. The ones
that rewrite a pure operation are in the simp set `bits_simp`; `simp only [bits_simp, run_bind,
...]` steps through a block.
-/

namespace Bzip2.Bridge

theorem run_pure {α : Type} (a : α) (m : Mem) : (pure a : M α).run m = .ok (a, m) := rfl

/-- Undefined behaviour stops the run, from any memory. -/
theorem run_ub {α : Type} (w : String) (m : Mem) : (ub w : M α).run m = .error (.ub w) := rfl

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : Mem) :
    (x >>= f).run m = (match x.run m with
      | .ok (a, m') => (f a).run m'
      | .error e => .error e) := by
  show (x m >>= fun p => f p.1 p.2) =
    (match x m with | .ok (a, m') => f a m' | .error e => .error e)
  rcases x m with e | ⟨a, m'⟩ <;> rfl

/-- Binding a result that is there: `simp` after a `run` lemma has put an `.ok` in front of the
rest. -/
@[bits_simp] theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem run_get (m : Mem) : (get : M Mem).run m = .ok (m, m) := rfl

theorem ite_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem ite_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : M α) (m : Mem) :
    (if c then x else y).run m = if c then x.run m else y.run m := by
  split <;> rfl

/-! ## Blocks -/

/-- One block: run it, then go on from the block it jumps to. -/
theorem run_step_succ {L R : Type} (step : L → M (Step L R)) (n : Nat) (l : L) (m : Mem) :
    (Step.run step (n + 1) l).run m = (match (step l).run m with
      | .ok (.jump l', m') => (Step.run step n l').run m'
      | .ok (.ret r, m') => .ok (r, m')
      | .error e => .error e) := by
  show (step l >>= fun s => match s with
      | .jump l' => Step.run step n l'
      | .ret r => pure r).run m = _
  rw [run_bind]
  rcases (step l).run m with e | ⟨s, m'⟩
  · rfl
  · cases s <;> rfl

/-- A block that jumps to `l'` without touching memory. -/
theorem run_step_jump {L R : Type} {step : L → M (Step L R)} {n : Nat} {l l' : L} {m : Mem}
    (h : (step l).run m = .ok (.jump l', m)) :
    (Step.run step (n + 1) l).run m = (Step.run step n l').run m := by
  rw [run_step_succ, h]

/-! ## Values with defined bits

A fully defined value, `Bits.ofBitVec v` (`↑v`): what each operation does with such values. -/

namespace Bits

variable {w : Nat}

@[bits_simp] theorem ofBitVec_inj {a b : BitVec w} : (ofBitVec a = ofBitVec b) = (a = b) := by
  simp [ofBitVec]

@[simp] theorem ofBitVec_mask (a : BitVec w) : (ofBitVec a).mask = BitVec.allOnes w := rfl

@[simp] theorem ofBitVec_val (a : BitVec w) : (ofBitVec a).val = a := rfl

@[simp] theorem ofBitVec_tag (a : BitVec w) : (ofBitVec a).tag = .none := rfl

theorem full_ofBitVec (a : BitVec w) : (ofBitVec a).full = true := by simp [full, ofBitVec]

@[bits_simp] theorem and_ofBitVec (a b : BitVec w) :
    (ofBitVec a &&& ofBitVec b) = ofBitVec (a &&& b) := by
  show and _ _ = _
  simp [and, ofBitVec]

@[bits_simp] theorem or_ofBitVec (a b : BitVec w) :
    (ofBitVec a ||| ofBitVec b) = ofBitVec (a ||| b) := by
  show or _ _ = _
  simp [or, ofBitVec]

@[bits_simp] theorem xor_ofBitVec (a b : BitVec w) :
    (ofBitVec a ^^^ ofBitVec b) = ofBitVec (a ^^^ b) := by
  show xor _ _ = _
  simp [xor, ofBitVec]

@[bits_simp] theorem not_ofBitVec (a : BitVec w) : Bits.not (ofBitVec a) = ofBitVec (~~~a) := by
  simp [Bits.not, ofBitVec]

theorem setWidth_mask (n : Nat) :
    (BitVec.allOnes w).setWidth n ||| (BitVec.allOnes n <<< w) = BitVec.allOnes n := by
  ext i hi
  simp

@[bits_simp] theorem setWidth_ofBitVec (a : BitVec w) (n : Nat) :
    (ofBitVec a).setWidth n = ofBitVec (a.setWidth n) := by
  simp [Bits.setWidth, ofBitVec, setWidth_mask]

theorem signExtend_mask (h : 0 < w) (n : Nat) :
    (BitVec.allOnes w).signExtend n = BitVec.allOnes n := by
  ext i hi
  rw [BitVec.getElem_signExtend]
  simp only [BitVec.getElem_allOnes, dite_eq_ite, Bool.ite_true_left, Bool.or_eq_true,
    decide_eq_true_eq]
  right
  simp [BitVec.msb_eq_getLsbD_last]
  omega

@[bits_simp] theorem signExtend_ofBitVec (a : BitVec (w + 1)) (n : Nat) :
    (ofBitVec a).signExtend n = ofBitVec (a.signExtend n) := by
  simp [Bits.signExtend, ofBitVec, signExtend_mask (Nat.succ_pos w)]

/-- Widening an `i1`: `1` for true, `0` for false. -/
@[bits_simp] theorem setWidth_ofBool (c : Bool) (n : Nat) :
    (ofBool c).setWidth n = ofBitVec (if c = true then (1 : BitVec n) else 0) := by
  show (ofBitVec (BitVec.ofBool c)).setWidth n = _
  rw [setWidth_ofBitVec]
  congr 1
  cases c
  · simp [BitVec.ofBool]
  · ext i hi
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_one]

@[bits_simp] theorem eq_ofBitVec (a b : BitVec w) :
    Bits.eq (ofBitVec a) (ofBitVec b) = ofBool (a == b) := by
  simp [Bits.eq, icmp, ofBitVec]

@[bits_simp] theorem ne_ofBitVec (a b : BitVec w) :
    Bits.ne (ofBitVec a) (ofBitVec b) = ofBool (a != b) := by
  simp [Bits.ne, icmp, ofBitVec]

@[bits_simp] theorem ult_ofBitVec (a b : BitVec w) :
    Bits.ult (ofBitVec a) (ofBitVec b) = ofBool (a.ult b) := by
  simp [Bits.ult, icmp, ofBitVec]

@[bits_simp] theorem ule_ofBitVec (a b : BitVec w) :
    Bits.ule (ofBitVec a) (ofBitVec b) = ofBool (a.ule b) := by
  simp [Bits.ule, icmp, ofBitVec]

@[bits_simp] theorem slt_ofBitVec (a b : BitVec w) :
    Bits.slt (ofBitVec a) (ofBitVec b) = ofBool (a.slt b) := by
  simp [Bits.slt, icmp, ofBitVec]

@[bits_simp] theorem sle_ofBitVec (a b : BitVec w) :
    Bits.sle (ofBitVec a) (ofBitVec b) = ofBool (a.sle b) := by
  simp [Bits.sle, icmp, ofBitVec]

@[bits_simp] theorem phi_ofBitVec (a : BitVec w) : phi (ofBitVec a) = ofBitVec a := by
  rfl

@[bits_simp] theorem ofBool_inj {a b : Bool} : (ofBool a = ofBool b) = (a = b) := by
  cases a <;> cases b <;> decide

theorem run_defd {a : Bits w} (what : String) (m : Mem) (h : a.mask = BitVec.allOnes w) :
    (a.defd what).run m = .ok (a.val, m) := by
  simp only [defd, h, ↓reduceIte, run_pure]

theorem run_branch (b : Bool) (m : Mem) : (Bits.branch (ofBool b)).run m = .ok (b, m) := by
  cases b <;> rfl

theorem run_index (a : BitVec w) (m : Mem) :
    (Bits.index (ofBitVec a)).run m = .ok (a.toInt, m) := by
  simp [Bits.index, ofBitVec]
  rfl

theorem run_switch (a : BitVec w) (m : Mem) : (Bits.switch (ofBitVec a)).run m = .ok (a, m) := by
  simp [Bits.switch, Bits.defd, ofBitVec]
  rfl

theorem run_select_bits (c : Bool) (a b : Bits w) (m : Mem) :
    (Bits.select (ofBool c) a b).run m = .ok ((if c then a else b), m) := by
  cases c <;> rfl

theorem run_select (c : Bool) (a b : BitVec w) (m : Mem) :
    (Bits.select (ofBool c) (ofBitVec a) (ofBitVec b)).run m =
      .ok (ofBitVec (if c then a else b), m) := by
  cases c <;> simp [Bits.select, ofBool, ofBitVec] <;> rfl

end Bits

theorem run_select_ptr {α : Type} (c : Bool) (a b : α) (m : Mem) :
    (select (Bits.ofBool c) a b).run m = .ok ((if c then a else b), m) := by
  cases c <;> simp [select, Bits.ofBool, Bits.ofBitVec] <;> rfl

/-! ## Memory -/

theorem run_gep {b : Nat} {o : Int} {ds : List Int} {m : Mem} {obj : Obj} (h : m[b]? = some obj)
    (hl : obj.live = true) (hin : inbounds obj.bytes.size o ds = true) :
    (gep (.mem b o) ds).run m = .ok (.mem b (o + ds.sum), m) := by
  simp [gep, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, h, hl, hin]

theorem run_access {b : Nat} {o : Int} {n align : Nat} {m : Mem} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + n ≤ obj.bytes.size)
    (ha : o % align = 0) : (access (.mem b o) n align).run m = .ok ((b, o.toNat, obj), m) := by
  simp [access, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, h, hl, h0, hn, ha]

theorem readBytes_length (a : Array Byte) (o n : Nat) (h : o + n ≤ a.size) :
    (readBytes a o n).length = n := by
  simp [readBytes]
  omega

/-- The value and mask `Bits.decode` gives bytes that all are defined. -/
theorem decodeNat2_of_decodeNat : ∀ (bs : List Byte) (n : Nat),
    decodeNat bs = some n → decodeNat2 bs = some (n, 2 ^ (8 * bs.length) - 1)
  | [], n, h => by
    have : n = 0 := by simpa [decodeNat] using h.symm
    subst this
    simp [decodeNat2]
  | .val b :: rest, n, h => by
    simp only [decodeNat, Option.map_eq_some_iff] at h
    obtain ⟨n', hn', rfl⟩ := h
    have ih := decodeNat2_of_decodeNat rest n' hn'
    have h1 : 1 ≤ 2 ^ (8 * rest.length) := Nat.one_le_two_pow
    have h2 : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [show 8 * (rest.length + 1) = 8 * rest.length + 8 by ring, pow_add]; ring
    have h3 : (255 : BitVec 8).toNat = 255 := rfl
    simp only [decodeNat2, Byte.bits, ih, List.length_cons, h2, h3]
    congr 2
    omega
  | .undef :: _, n, h => by simp [decodeNat] at h
  | .part _ _ :: _, n, h => by simp [decodeNat] at h
  | .frag _ _ :: _, n, h => by simp [decodeNat] at h
  | .address .. :: _, n, h => by simp [decodeNat] at h

theorem ofNat_allOnes (w : Nat) : BitVec.ofNat w (2 ^ w - 1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := w); omega)

/-- Fully defined bytes load as the fully defined integer `decode` gives. -/
theorem decode_bits {w : Nat} {bs : List Byte} {v : BitVec w} (h : decode w bs = some v)
    (hl : bs.length = w / 8) (hw : w % 8 = 0) : Bits.decode w bs = some (Bits.ofBitVec v) := by
  simp only [decode, Option.map_eq_some_iff] at h
  obtain ⟨n, hn, rfl⟩ := h
  have e := decodeNat2_of_decodeNat bs n hn
  have h8 : 8 * bs.length = w := by omega
  have ht : addressTag bs = .none := by
    cases bs with
    | nil => rfl
    | cons b bs => cases b <;> first | rfl | simp [decodeNat] at hn
  simp [Bits.decode, e, h8, ofNat_allOnes, Bits.ofBitVec, ht]

theorem run_asInteger {w : Nat} {bs : List Byte} {v : Bits w} (m : Mem)
    (h : Bits.decode w bs = some v) : (asInteger w bs).run m = .ok (v, m) := by
  simp only [asInteger, h, run_pure]

/-- A raw byte copy also works for undefined bytes and pointer fragments. -/
theorem run_loadByte_raw {p : Ptr} {align b o : Nat} {m : Mem} {obj : Obj}
    (ha : (access p 1 align).run m = .ok ((b, o, obj), m)) :
    (loadByte p align).run m = .ok (obj.bytes[o]!, m) := by
  simp only [loadByte, run_bind, ha, run_pure]

/-- A possibly partial integer load, including any address tag. -/
theorem run_load_bits {w : Nat} {p : Ptr} {align b o : Nat} {m : Mem} {obj : Obj} {v : Bits w}
    (ha : (access p (w / 8) align).run m = .ok ((b, o, obj), m))
    (hv : Bits.decode w (readBytes obj.bytes o (w / 8)) = some v) :
    (load w p align).run m = .ok (v, m) := by
  simp only [load, run_bind, ha, run_asInteger m hv]

theorem run_load {w b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {v : BitVec w}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + w / 8 ≤ obj.bytes.size)
    (ha : o % align = 0) (hv : decode w (readBytes obj.bytes o.toNat (w / 8)) = some v)
    (hw : w % 8 = 0 := by decide) :
    (load w (.mem b o) align).run m = .ok (Bits.ofBitVec v, m) := by
  unfold load
  rw [run_bind, run_access h hl h0 (by exact_mod_cast hn) ha]
  have hlen : (readBytes obj.bytes o.toNat (w / 8)).length = w / 8 :=
    readBytes_length _ _ _ (by omega)
  simp only [asInteger, decode_bits hv hlen hw]
  rfl

theorem run_storeBytes {bs : List Byte} {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (hw : obj.writable = true) (h0 : 0 ≤ o)
    (hn : o + bs.length ≤ obj.bytes.size) (ha : o % align = 0) :
    (storeBytes bs (.mem b o) align).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o.toNat bs }) := by
  unfold storeBytes
  rw [run_bind, run_access h hl h0 hn ha]
  simp only [hw]
  have hb : b < m.size := by
    rcases Nat.lt_or_ge b m.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at h
  have hm : m[b] = obj := by simpa [hb] using h
  show Except.ok ((), m.modify b _) = _
  congr
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_modify, Array.set!, Array.getElem_setIfInBounds (by simpa using h2)]
    split <;> simp_all

/-- The bytes of a fully defined integer are `encode`'s. -/
theorem bytes_ofBitVec {w : Nat} (v : BitVec w) : (Bits.ofBitVec v).bytes = encode w v := by
  simp only [Bits.bytes, Bits.ofBitVec, encode]
  apply List.map_congr_left
  intro i hi
  have hi' : i < w / 8 := List.mem_range.mp hi
  have : (BitVec.allOnes w).extractLsb' (8 * i) 8 = 255 := by
    ext j hj
    have hij : 8 * i + j < w := by omega
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_allOnes, BitVec.ofNat_eq_ofNat, hij,
      decide_true]
    interval_cases j <;> simp
  simp [this, Byte.of]

/-- A store of an integer with its mask, or a tagged address. -/
theorem run_store_bits {w : Nat} {v : Bits w} {p : Ptr} {align : Nat} (m : Mem) :
    (store v p align).run m = (storeBytes v.bytes p align).run m := rfl

theorem run_storeByte (v : Byte) (p : Ptr) (align : Nat) (m : Mem) :
    (storeByte v p align).run m = (storeBytes [v] p align).run m := rfl

theorem run_store {w b : Nat} {v : BitVec w} {o : Int} {align : Nat} {m : Mem} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (hw : obj.writable = true) (h0 : 0 ≤ o)
    (hn : o + w / 8 ≤ obj.bytes.size) (ha : o % align = 0) :
    (store (Bits.ofBitVec v) (.mem b o) align).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o.toNat (encode w v) }) := by
  unfold store
  rw [bytes_ofBitVec]
  exact run_storeBytes h hl hw h0 (by simpa [encode] using hn) ha

theorem run_loadPtr {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {p : Ptr}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + 8 ≤ obj.bytes.size)
    (ha : o % align = 0) (hv : decodePtr (readBytes obj.bytes o.toNat 8) = some p) :
    (loadPtr (.mem b o) align).run m = .ok (p, m) := by
  unfold loadPtr
  rw [run_bind, run_access h hl h0 (by exact_mod_cast hn) ha]
  simp only [hv, Option.getD_some]
  rfl

/-- **`alloca` within the room**: a new stack object at the address the `Env`'s placement gives it,
`E.stackPlace m n`, whatever that is. -/
theorem run_alloca (E : Env) (n : Nat) (m : Mem) (h : Mem.stackUse m + Mem.reserve n ≤ E.stack) :
    (alloca E n).run m = .ok (.mem m.size 0,
      m.push { bytes := Array.replicate n .undef, kind := .stack,
               addr := some (E.stackPlace m n) }) := by
  unfold alloca
  simp only [run_bind, run_get, h, ↓reduceIte]
  rfl

/-- **`alloca` past the room** stops with `Stop.stack`, never with UB. -/
theorem run_alloca_stack (E : Env) (n : Nat) (m : Mem)
    (h : ¬ Mem.stackUse m + Mem.reserve n ≤ E.stack) :
    (alloca E n).run m = .error .stack := by
  unfold alloca
  simp only [run_bind, run_get, h, ↓reduceIte]
  rfl

theorem run_frame {α : Type} (x : M α) (m : Mem) (a : α) (m' : Mem)
    (h : x.run m = .ok (a, m')) : (frame x).run m = .ok (a, killStack m.size m') := by
  unfold frame
  simp only [run_bind, run_get, h]
  rfl

theorem run_storePtr {q : Ptr} {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (hw : obj.writable = true) (h0 : 0 ≤ o)
    (hn : o + 8 ≤ obj.bytes.size) (ha : o % align = 0) :
    (storePtr q (.mem b o) align).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o.toNat (encodePtr q) }) := by
  unfold storePtr
  exact run_storeBytes h hl hw h0 (by simp [encodePtr]; omega) ha

theorem run_loadPtr_invalid {p : Ptr} {align b o : Nat} {m : Mem} {obj : Obj}
    (ha : (access p 8 align).run m = .ok ((b, o, obj), m))
    (hv : decodePtr (readBytes obj.bytes o 8) = none) :
    (loadPtr p align).run m = .ok (.invalid, m) := by
  simp only [loadPtr, run_bind, ha, hv, Option.getD_none, run_pure]

theorem run_memset (p : Ptr) (v : Bits 8) (n : BitVec 64) (m : Mem) :
    (memset p v n).run m =
      (storeBytes (List.replicate n.toNat (Byte.of v.val v.mask)) p 1).run m := by
  simp [memset, Bits.defd, Bits.ofBitVec]

theorem run_memcpy {dst src : Ptr} {n : BitVec 64} {b d i j : Nat} {m : Mem} {x y : Obj}
    (hd : (access dst n.toNat 1).run m = .ok ((b, i, x), m))
    (hs : (access src n.toNat 1).run m = .ok ((d, j, y), m))
    (h : ¬ (b = d ∧ i < j + n.toNat ∧ j < i + n.toNat)) :
    (memcpy dst src n).run m = (storeBytes (readBytes y.bytes j n.toNat) dst 1).run m := by
  simp only [memcpy, Bits.defd, Bits.ofBitVec, run_bind, run_pure, hd, hs, h, ↓reduceIte]

/-! ## Pointers that may be used -/

theorem run_usable {m : Mem} {p : Ptr} (h : Usable m p) (what : String) :
    (usable p what).run m = .ok ((), m) := by
  cases p with
  | null => rfl
  | fn _ => rfl
  | mem b o =>
    obtain ⟨obj, hb, hl⟩ := h
    simp [usable, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, hb, hl]
  | noprov => exact h.elim
  | invalid => exact h.elim

theorem usable_null (m : Mem) : Usable m .null := trivial

theorem usable_fn (m : Mem) (f : String) : Usable m (.fn f) := trivial

theorem usable_mem {m : Mem} {b : Nat} {o : Int} {obj : Obj} (h : m[b]? = some obj)
    (hl : obj.live = true) : Usable m (.mem b o) := ⟨obj, h, hl⟩

/-- A use of a pointer that has no undefined behaviour is of one that may be used, and changes
no memory. -/
theorem usable_ok {m m' : Mem} {p : Ptr} {what : String} {u : Unit}
    (h : (usable p what).run m = .ok (u, m')) : Usable m p ∧ m' = m := by
  unfold usable at h
  rcases p with _ | ⟨b, o⟩ | f | _ | _
  · cases h; exact ⟨trivial, rfl⟩
  · rw [run_bind, run_get] at h
    dsimp only at h
    rcases hb : m[b]? with _ | obj
    · rw [hb, run_ub] at h; cases h
    · rw [hb] at h
      dsimp only at h
      split_ifs at h with hl
      · rw [run_pure] at h
        cases h
        exact ⟨⟨obj, hb, hl⟩, rfl⟩
      · rw [run_ub] at h; cases h
  · cases h; exact ⟨trivial, rfl⟩
  · rw [run_ub] at h; cases h
  · rw [run_ub] at h; cases h

/-! ### Equality of pointers, and the quirk `cmpDeadPtr`

Two pointers that may be used are compared as they always were (`run_ptrEq`, `run_ptrNe`), in
every `Env`: whatever `E.quirks` holds. A pointer into a dead object is compared only under
`E.quirks.cmpDeadPtr = true` (`run_ptrEq_cmp`, `run_ptrNe_cmp`), and then by address. -/

/-- A pointer that may be used is not dead. -/
theorem Ptr.dead_of_usable {m : Mem} {p : Ptr} (h : Usable m p) : p.dead m = false := by
  cases p with
  | null => rfl
  | fn _ => rfl
  | mem b o =>
    obtain ⟨obj, hb, hl⟩ := h
    simp [Ptr.dead, hb, hl]
  | noprov => exact h.elim
  | invalid => exact h.elim

/-- A pointer into an object of `m` is dead exactly when the object's lifetime ended. -/
theorem Ptr.dead_mem {m : Mem} {b : Nat} {o : Int} {obj : Obj} (h : m[b]? = some obj) :
    (Ptr.mem b o).dead m = !obj.live := by
  simp [Ptr.dead, h]

/-- A dead pointer points into an object of `m` whose lifetime ended. -/
theorem Ptr.dead_exists {m : Mem} {p : Ptr} (h : p.dead m = true) :
    ∃ b o obj, p = .mem b o ∧ m[b]? = some obj ∧ obj.live = false := by
  cases p with
  | mem b o =>
    rcases hb : m[b]? with _ | obj
    · simp [Ptr.dead, hb] at h
    · simp only [Ptr.dead, hb, Bool.not_eq_true'] at h
      exact ⟨b, o, obj, rfl, hb, h⟩
  | null => simp [Ptr.dead] at h
  | fn _ => simp [Ptr.dead] at h
  | noprov => simp [Ptr.dead] at h
  | invalid => simp [Ptr.dead] at h

/-- A pointer that `==` and `!=` accept in `E`: one that may be used, or, under the quirk
`cmpDeadPtr`, any pointer into an object of `m`, dead or alive. -/
def Comparable (E : Env) (m : Mem) (p : Ptr) : Prop :=
  Usable m p ∨
    (E.quirks.cmpDeadPtr = true ∧ ∃ b o obj, p = .mem b o ∧ m[b]? = some obj)

theorem Comparable.of_usable {E : Env} {m : Mem} {p : Ptr} (h : Usable m p) : Comparable E m p :=
  Or.inl h

/-- Under the quirk `cmpDeadPtr`, a pointer into an object that exists may be compared, dead or
alive. -/
theorem Comparable.of_quirk {E : Env} {m : Mem} {b : Nat} {o : Int} {obj : Obj}
    (hq : E.quirks.cmpDeadPtr = true) (h : m[b]? = some obj) : Comparable E m (.mem b o) :=
  Or.inr ⟨hq, b, o, obj, rfl, h⟩

theorem run_cmpOperand {E : Env} {m : Mem} {p : Ptr} (h : Comparable E m p) :
    (cmpOperand E p).run m = .ok ((), m) := by
  rcases h with h | ⟨hq, b, o, obj, rfl, hb⟩
  · cases p with
    | null => rfl
    | fn _ => rfl
    | mem b o =>
      obtain ⟨obj, hb, hl⟩ := h
      simp [cmpOperand, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, StateT.pure, Except.pure, hb, hl]
    | noprov => exact h.elim
    | invalid => exact h.elim
  · simp [cmpOperand, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, hb, hq]

theorem run_ptrEq_cmp {E : Env} {m : Mem} {p q : Ptr} (hp : Comparable E m p)
    (hq : Comparable E m q) :
    (ptrEq E p q).run m = .ok (Bits.ofBool (ptrSame E m p q), m) := by
  unfold ptrEq
  rw [run_bind, run_cmpOperand hp]
  dsimp only
  rw [run_bind, run_cmpOperand hq]
  rfl

theorem run_ptrNe_cmp {E : Env} {m : Mem} {p q : Ptr} (hp : Comparable E m p)
    (hq : Comparable E m q) :
    (ptrNe E p q).run m = .ok (Bits.ofBool (!ptrSame E m p q), m) := by
  unfold ptrNe
  rw [run_bind, run_cmpOperand hp]
  dsimp only
  rw [run_bind, run_cmpOperand hq]
  rfl

/-- Two pointers that may be used are equal as they are (provenance and offset), whatever the
quirks. -/
theorem ptrSame_usable (E : Env) {m : Mem} {p q : Ptr} (hp : Usable m p) (hq : Usable m q) :
    ptrSame E m p q = (p == q) := by
  simp [ptrSame, Ptr.dead_of_usable hp, Ptr.dead_of_usable hq]

/-- With a dead pointer on the left, `==` compares the addresses (null and a function have none,
so they are unequal to it). -/
theorem ptrSame_dead_left (E : Env) {m : Mem} {p : Ptr} (q : Ptr) (h : p.dead m = true) :
    ptrSame E m p q = p.sameAddr E m q := by
  simp [ptrSame, h]

/-- The comparison of a dead pointer with a pointer into an object of `m`, under `cmpDeadPtr`:
the addresses decide. -/
theorem ptrSame_dead_addr (E : Env) {m : Mem} {p q : Ptr} (hp : p.dead m = true) {x y : Int}
    (hx : p.addr? E m = some x) (hy : q.addr? E m = some y) : ptrSame E m p q = (x == y) := by
  rw [ptrSame_dead_left E q hp]
  simp [Ptr.sameAddr, hx, hy]

theorem run_ptrEq {E : Env} {m : Mem} {p q : Ptr} (hp : Usable m p) (hq : Usable m q) :
    (ptrEq E p q).run m = .ok (Bits.ofBool (p == q), m) := by
  rw [run_ptrEq_cmp (Comparable.of_usable hp) (Comparable.of_usable hq), ptrSame_usable E hp hq]

theorem run_ptrNe {E : Env} {m : Mem} {p q : Ptr} (hp : Usable m p) (hq : Usable m q) :
    (ptrNe E p q).run m = .ok (Bits.ofBool (p != q), m) := by
  rw [run_ptrNe_cmp (Comparable.of_usable hp) (Comparable.of_usable hq), ptrSame_usable E hp hq]
  rfl

/-! With the quirk off, everything above is the strict semantics: a pointer may be compared exactly
when it may be used (`Comparable.iff_usable`), and a comparison with one that may not stops with
UB (`ptrEq_strict`, `ptrNe_strict`). -/

/-- With the quirk off, a pointer may be compared exactly when it may be used. -/
theorem Comparable.iff_usable {E : Env} {m : Mem} {p : Ptr} (h : E.quirks.cmpDeadPtr = false) :
    Comparable E m p ↔ Usable m p := by
  constructor
  · rintro (hu | ⟨hq, _⟩)
    · exact hu
    · rw [h] at hq; cases hq
  · exact Comparable.of_usable

/-- With the quirk off, an operand of `==` or `!=` that may not be used stops the run with UB, as
it did before the quirks existed. -/
theorem cmpOperand_strict {E : Env} (h : E.quirks.cmpDeadPtr = false) {m : Mem} {p : Ptr}
    (hn : ¬ Usable m p) : ∃ msg, (cmpOperand E p).run m = .error (.ub msg) := by
  cases p with
  | null => exact absurd trivial hn
  | fn _ => exact absurd trivial hn
  | noprov => exact ⟨_, rfl⟩
  | invalid => exact ⟨_, rfl⟩
  | mem b o =>
    rcases hb : m[b]? with _ | obj
    · refine ⟨"comparison of a pointer to no object", ?_⟩
      simp [cmpOperand, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure, hb, ub, throw, throwThe, MonadExceptOf.throw, StateT.lift]
    · by_cases hl : obj.live = true
      · exact absurd ⟨obj, hb, hl⟩ hn
      · have hl' : obj.live = false := by simpa using hl
        refine ⟨"comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2; \
          defined under quirk cmpDeadPtr)", ?_⟩
        simp [cmpOperand, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
          Except.bind, pure, Except.pure, hb, hl', h, ub, throw, throwThe, MonadExceptOf.throw,
          StateT.lift]

/-- **With the quirk off, `==` and `!=` are the strict ones**: a comparison in which either
operand may not be used stops with UB, in every `Env` whose quirk `cmpDeadPtr` is off. -/
theorem ptrEq_strict {E : Env} (h : E.quirks.cmpDeadPtr = false) {m : Mem} {p q : Ptr}
    (hn : ¬ (Usable m p ∧ Usable m q)) : ∃ msg, (ptrEq E p q).run m = .error (.ub msg) := by
  by_cases hp : Usable m p
  · have hq : ¬ Usable m q := fun hq => hn ⟨hp, hq⟩
    obtain ⟨msg, hm⟩ := cmpOperand_strict h hq
    refine ⟨msg, ?_⟩
    unfold ptrEq
    rw [run_bind, run_cmpOperand (Comparable.of_usable hp)]
    dsimp only
    rw [run_bind, hm]
  · obtain ⟨msg, hm⟩ := cmpOperand_strict h hp
    refine ⟨msg, ?_⟩
    unfold ptrEq
    rw [run_bind, hm]

theorem ptrNe_strict {E : Env} (h : E.quirks.cmpDeadPtr = false) {m : Mem} {p q : Ptr}
    (hn : ¬ (Usable m p ∧ Usable m q)) : ∃ msg, (ptrNe E p q).run m = .error (.ub msg) := by
  by_cases hp : Usable m p
  · have hq : ¬ Usable m q := fun hq => hn ⟨hp, hq⟩
    obtain ⟨msg, hm⟩ := cmpOperand_strict h hq
    refine ⟨msg, ?_⟩
    unfold ptrNe
    rw [run_bind, run_cmpOperand (Comparable.of_usable hp)]
    dsimp only
    rw [run_bind, hm]
  · obtain ⟨msg, hm⟩ := cmpOperand_strict h hp
    refine ⟨msg, ?_⟩
    unfold ptrNe
    rw [run_bind, hm]

theorem run_ptrRel {m : Mem} {b : Nat} {x y : Int} (f : Int → Int → Bool)
    (hx : Usable m (.mem b x)) (hy : Usable m (.mem b y)) :
    (ptrRel f (.mem b x) (.mem b y)).run m = .ok (Bits.ofBool (f x y), m) := by
  simp only [ptrRel, run_bind, run_usable hx, run_usable hy, ↓reduceIte, run_pure]

theorem run_ptrLt {m : Mem} {b : Nat} {x y : Int}
    (hx : Usable m (.mem b x)) (hy : Usable m (.mem b y)) :
    (ptrLt (.mem b x) (.mem b y)).run m = .ok (Bits.ofBool (x < y), m) :=
  run_ptrRel (· < ·) hx hy

theorem run_ptrLe {m : Mem} {b : Nat} {x y : Int}
    (hx : Usable m (.mem b x)) (hy : Usable m (.mem b y)) :
    (ptrLe (.mem b x) (.mem b y)).run m = .ok (Bits.ofBool (x ≤ y), m) :=
  run_ptrRel (· ≤ ·) hx hy

theorem run_ptrtoint (E : Env) (w : Nat) {m : Mem} {b : Nat} {o : Int}
    (hp : Usable m (.mem b o)) (ho : 0 ≤ o) (he : o ≤ m[b]!.bytes.size)
    (hfit : E.addr m b + m[b]!.bytes.size < 2 ^ 64) :
    (ptrtoint E w (.mem b o)).run m =
      .ok (⟨BitVec.ofNat w (E.addr m b + o.toNat), BitVec.allOnes w, .addr b⟩, m) := by
  simp only [ptrtoint, run_bind, run_usable hp, run_get, run_pure, not_lt.mpr ho,
    gt_iff_lt, not_lt.mpr he, ge_iff_le, not_le.mpr hfit, or_self, ↓reduceIte]

theorem run_inttoptr {w : Nat} (a : Bits w) (m : Mem) :
    (inttoptr a).run m = .ok (.noprov, m) := rfl

/-! ## Calls and public results -/

theorem Val.run_asInt {w : Nat} (a : Bits w) (m : Mem) :
    (Val.asInt w (.int w a)).run m = .ok (a, m) := by
  simp only [Val.asInt, ↓reduceDIte, run_pure]

theorem Val.run_asPtr (p : Ptr) (m : Mem) :
    (Val.asPtr (.ptr p)).run m = .ok (p, m) := rfl

theorem Val.run_asF32 (a : Bits 32) (m : Mem) :
    (Val.asF32 (.f32 a)).run m = .ok (a, m) := rfl

theorem Val.run_asF64 (a : Bits 64) (m : Mem) :
    (Val.asF64 (.f64 a)).run m = .ok (a, m) := rfl

/-- Values that may leave the library are fully defined numbers or usable pointers, or void. -/
def ArgOk (m : Mem) : Val → Prop
  | .int _ b | .f32 b | .f64 b => b.mask = BitVec.allOnes _
  | .ptr p => Usable m p
  | _ => True

theorem Val.run_check {m : Mem} {v : Val} (what : String) (h : ArgOk m v) :
    (v.check what).run m = .ok ((), m) := by
  cases v with
  | int _ b | f32 b | f64 b => simp [ArgOk] at h; simp [Val.check, h]; rfl
  | ptr p => exact run_usable h _
  | void => rfl

theorem run_checkArg {m : Mem} {v : Val} (f : String) (h : ArgOk m v) :
    (v.checkArg f).run m = .ok ((), m) :=
  Val.run_check _ h

theorem run_handBackVal {m : Mem} {v : Val} (h : ArgOk m v) :
    (handBackVal v).run m = .ok ((), m) :=
  Val.run_check _ h

theorem run_handBack {p : Ptr} {n b o : Nat} {m : Mem} {obj : Obj}
    (ha : (access p n 1).run m = .ok ((b, o, obj), m))
    (hd : ∀ c ∈ readBytes obj.bytes o n,
      (∃ v, c = .val v) ∨ ∃ t i k v, c = .address t i k v) :
    (handBack p n).run m = .ok ((), m) := by
  simp only [handBack, run_bind, ha]
  split
  · rfl
  · rename_i h
    refine False.elim (h ?_)
    apply List.all_eq_true.mpr
    intro c hc
    rcases hd c hc with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem run_callExt {E : Env} {f : String} {args : List Val} {m : Mem}
    (h : ∀ a ∈ args, ArgOk m a) : (callExt E f args).run m = (E.call f args).run m := by
  unfold callExt
  suffices hs : ∀ (l : List Val), (∀ a ∈ l, ArgOk m a) →
      (l.forM (Val.checkArg f)).run m = .ok (PUnit.unit, m) by
    rw [run_bind, hs args h]
  intro l hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (Val.checkArg f a >>= fun _ => l.forM (Val.checkArg f)).run m = _
    rw [run_bind, run_checkArg f (hl a (List.mem_cons_self ..))]
    dsimp only
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem checkArg_ok {m m' : Mem} {v : Val} {f : String} {u : Unit}
    (h : (v.checkArg f).run m = .ok (u, m')) : ArgOk m v ∧ m' = m := by
  cases v with
  | int _ b | f32 b | f64 b =>
    unfold Val.checkArg Val.check at h
    dsimp only at h
    split_ifs at h with hm
    · rw [run_pure] at h
      cases h
      exact ⟨hm, rfl⟩
    · rw [run_ub] at h; cases h
  | ptr p => exact usable_ok h
  | void => cases h; exact ⟨trivial, rfl⟩

/-- A call of an external function that has no undefined behaviour had arguments `callExt` lets
through: the converse of `run_callExt`. -/
theorem callExt_args {E : Env} {f : String} {args : List Val} {m m' : Mem} {v : Val}
    (h : (callExt E f args).run m = .ok (v, m')) : ∀ a ∈ args, ArgOk m a := by
  unfold callExt at h
  rw [run_bind] at h
  suffices hs : ∀ (l : List Val) (m1 : Mem) (u : Unit),
      (l.forM (Val.checkArg f)).run m = .ok (u, m1) → m1 = m ∧ ∀ a ∈ l, ArgOk m a by
    rcases hr : (args.forM (Val.checkArg f)).run m with e | ⟨u, m1⟩
    · rw [hr] at h; cases h
    · exact (hs args m1 u hr).2
  intro l
  induction l with
  | nil =>
    intro m1 u h1
    change (pure PUnit.unit : M PUnit).run m = _ at h1
    rw [run_pure] at h1
    cases h1
    exact ⟨rfl, by simp⟩
  | cons a l ih =>
    intro m1 u h1
    change (Val.checkArg f a >>= fun _ => l.forM (Val.checkArg f)).run m = _ at h1
    rw [run_bind] at h1
    rcases hr : (Val.checkArg f a).run m with e | ⟨u0, m0⟩
    · rw [hr] at h1; cases h1
    · rw [hr] at h1
      obtain ⟨ha, rfl⟩ := checkArg_ok hr
      dsimp only at h1
      obtain ⟨rfl, hl⟩ := ih m1 u h1
      refine ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hl x hx

theorem run_callInd {E : Env} {f : String} {args : List Val} {m : Mem}
    (h : ∀ a ∈ args, ArgOk m a) : (callInd E (.fn f) args).run m = (E.call f args).run m :=
  run_callExt h

/-! ## Arithmetic -/

theorem run_add {w : Nat} {a b : BitVec w} {m : Mem} {nsw nuw : Bool}
    (h1 : nsw = true → ¬ BitVec.saddOverflow a b) (h2 : nuw = true → ¬ BitVec.uaddOverflow a b) :
    (add nsw nuw (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a + b), m) := by
  have e1 : (nsw = true ∧ BitVec.saddOverflow a b = true) ↔ False := by
    constructor
    · rintro ⟨h, h'⟩; exact h1 h (by simpa using h')
    · intro h; exact h.elim
  have e2 : (nuw = true ∧ BitVec.uaddOverflow a b = true) ↔ False := by
    constructor
    · rintro ⟨h, h'⟩; exact h2 h (by simpa using h')
    · intro h; exact h.elim
  simp [add, Bits.ofBitVec, e1, e2]
  rfl

theorem run_add_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.saddOverflow a b) :
    (add true false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a + b), m) :=
  run_add (by intro _; exact h) (by simp)

theorem run_sub {w : Nat} {a b : BitVec w} {m : Mem} {nsw nuw : Bool}
    (h1 : nsw = true → ¬ BitVec.ssubOverflow a b) (h2 : nuw = true → ¬ BitVec.usubOverflow a b) :
    (sub nsw nuw (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a - b), m) := by
  have e1 : (nsw = true ∧ BitVec.ssubOverflow a b = true) ↔ False := by
    constructor
    · rintro ⟨h, h'⟩; exact h1 h (by simpa using h')
    · intro h; exact h.elim
  have e2 : (nuw = true ∧ BitVec.usubOverflow a b = true) ↔ False := by
    constructor
    · rintro ⟨h, h'⟩; exact h2 h (by simpa using h')
    · intro h; exact h.elim
  simp [sub, Bits.ofBitVec, e1, e2]
  rfl

theorem run_sub_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.ssubOverflow a b) :
    (sub true false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a - b), m) :=
  run_sub (by intro _; exact h) (by simp)

theorem run_mul {w : Nat} {a b : BitVec w} {m : Mem} {nsw nuw : Bool}
    (h1 : nsw = true → ¬ BitVec.smulOverflow a b) (h2 : nuw = true → ¬ BitVec.umulOverflow a b) :
    (mul nsw nuw (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a * b), m) := by
  have e1 : (nsw = true ∧ BitVec.smulOverflow a b = true) ↔ False := by
    constructor
    · rintro ⟨h, h'⟩; exact h1 h (by simpa using h')
    · intro h; exact h.elim
  have e2 : (nuw = true ∧ BitVec.umulOverflow a b = true) ↔ False := by
    constructor
    · rintro ⟨h, h'⟩; exact h2 h (by simpa using h')
    · intro h; exact h.elim
  simp [mul, Bits.ofBitVec, e1, e2]
  rfl

theorem run_shl {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (shl false false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m =
      .ok (Bits.ofBitVec (a <<< b.toNat), m) := by
  simp [shl, Bits.defd, Bits.ofBitVec, show ¬ w ≤ b.toNat by omega]
  rfl

theorem run_lshr {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (lshr (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a >>> b.toNat), m) := by
  simp [lshr, Bits.defd, Bits.ofBitVec, show ¬ w ≤ b.toNat by omega]
  rfl

theorem run_ashr {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (ashr (Bits.ofBitVec a) (Bits.ofBitVec b)).run m =
      .ok (Bits.ofBitVec (a.sshiftRight b.toNat), m) := by
  simp [ashr, Bits.defd, Bits.ofBitVec, show ¬ w ≤ b.toNat by omega]
  rfl

theorem run_udiv {w : Nat} {a b : BitVec w} {m : Mem} (hb : b ≠ 0) :
    (udiv (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a / b), m) := by
  simp only [udiv, Bits.defd, Bits.ofBitVec, Bits.mixed, hb, ↓reduceIte, pure_bind,
    run_pure, decide_true]

theorem run_urem {w : Nat} {a b : BitVec w} {m : Mem} (hb : b ≠ 0) :
    (urem (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a % b), m) := by
  simp only [urem, Bits.defd, Bits.ofBitVec, Bits.mixed, hb, ↓reduceIte, pure_bind,
    run_pure, decide_true]

theorem run_sdiv {w : Nat} {a b : BitVec w} {m : Mem} (hb : b ≠ 0)
    (h : ¬ (a = BitVec.intMin w ∧ b = -1)) :
    (sdiv (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a.sdiv b), m) := by
  simp only [sdiv, Bits.defd, Bits.ofBitVec, Bits.mixed, hb, h, ↓reduceIte, pure_bind,
    run_pure, decide_true, true_and]

theorem run_srem {w : Nat} {a b : BitVec w} {m : Mem} (hb : b ≠ 0)
    (h : ¬ (a = BitVec.intMin w ∧ b = -1)) :
    (srem (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a.srem b), m) := by
  simp only [srem, Bits.defd, Bits.ofBitVec, Bits.mixed, hb, h, ↓reduceIte, pure_bind,
    run_pure, decide_true, true_and]

theorem run_fp32 (div : Bool) (op : Float32 → Float32 → Float32) {a b : Bits 32}
    {m : Mem} (ha : a.full = true) (hb : b.full = true) :
    (fp32 div op a b).run m =
      .ok (Bits.ofFloat32 (op (Float32.ofBits ⟨a.val⟩) (Float32.ofBits ⟨b.val⟩)), m) := by
  simp [fp32, ha, hb]
  rfl

theorem run_fp64 (div : Bool) (op : Float → Float → Float) {a b : Bits 64}
    {m : Mem} (ha : a.full = true) (hb : b.full = true) :
    (fp64 div op a b).run m =
      .ok (Bits.ofFloat (op (Float.ofBits ⟨a.val⟩) (Float.ofBits ⟨b.val⟩)), m) := by
  simp [fp64, ha, hb]
  rfl

/-! ## Byte views of integer arrays -/

/-- The bytes of an array of 8-bit values. -/
def enc8 (c : Array Nat) : Array Byte := c.map fun x => .val (BitVec.ofNat 8 x)

/-- The little-endian bytes of an array of 32-bit values. -/
def enc32 (c : Array Nat) : Array Byte :=
  Array.ofFn (n := 4 * c.size) fun i =>
    .val ((BitVec.ofNat 32 c[i.1 / 4]!).extractLsb' (8 * (i.1 % 4)) 8)

@[simp] theorem enc8_size (c : Array Nat) : (enc8 c).size = c.size := by simp [enc8]

@[simp] theorem enc32_size (c : Array Nat) : (enc32 c).size = 4 * c.size := by simp [enc32]

theorem get!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have : j < (a.setIfInBounds i v).size := by simpa using hj
  rw [Array.set!, getElem!_pos (a.setIfInBounds i v) j this, getElem!_pos a j hj,
    Array.getElem_setIfInBounds hj]

theorem ext! {α : Type} [Inhabited α] {a b : Array α} (hs : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b :=
  Array.ext hs (fun i h1 h2 => by
    have := h i h1; rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this)

theorem enc32_get! (c : Array Nat) (i : Nat) (hi : i < 4 * c.size) :
    (enc32 c)[i]! = .val ((BitVec.ofNat 32 c[i / 4]!).extractLsb' (8 * (i % 4)) 8) := by
  simp [enc32, getElem!_pos, hi]

theorem readBytes_one (a : Array Byte) (o : Nat) (h : o < a.size) :
    readBytes a o 1 = [a[o]!] := by
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro i h1 h2
    simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop, Array.getElem_toList] at h1 ⊢
    have : i = 0 := by simpa using h2
    subst this
    simp [getElem!_pos, h]

theorem readBytes_four (a : Array Byte) (o : Nat) (h : o + 4 ≤ a.size) :
    readBytes a o 4 = [a[o]!, a[o + 1]!, a[o + 2]!, a[o + 3]!] := by
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro i h1 h2
    simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop, Array.getElem_toList] at h1 ⊢
    have : i < 4 := by simpa using h2
    interval_cases i <;> simp [getElem!_pos, show o + 1 < a.size by omega,
      show o + 2 < a.size by omega, show o + 3 < a.size by omega, show o < a.size by omega]

/-- A byte load (`loadByte`: an `i8` load that is only copied) of a fully defined byte. -/
theorem run_loadByte {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {v : BitVec 8}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + 1 ≤ obj.bytes.size)
    (ha : o % align = 0) (hv : readBytes obj.bytes o.toNat 1 = [.val v]) :
    (loadByte (.mem b o) align).run m = .ok (.val v, m) := by
  unfold loadByte
  rw [run_bind, run_access h hl h0 (by exact_mod_cast hn) ha]
  have e : obj.bytes[o.toNat]! = .val v := by
    have := readBytes_one obj.bytes o.toNat (by omega)
    rw [hv] at this
    exact (List.cons.inj this).1.symm
  simp only [e, run_pure]

/-- Copying a fully defined byte has exactly the effect of an integer store. -/
@[bits_simp] theorem storeByte_val (v : BitVec 8) (p : Ptr) (a : Nat) :
    storeByte (.val v) p a = store (Bits.ofBitVec v) p a := by
  rw [store, bytes_ofBitVec]
  simp [storeByte, encode, List.range_succ]

theorem decode8_enc8 (c : Array Nat) (j : Nat) (h : j < c.size) :
    decode 8 (readBytes (enc8 c) j 1) = some (BitVec.ofNat 8 c[j]!) := by
  rw [readBytes_one _ _ (by simpa using h)]
  have key : BitVec.ofNat 8 (c[j] % 256) = BitVec.ofNat 8 c[j] := by
    apply BitVec.eq_of_toNat_eq; simp
  simp [decode, decodeNat, enc8, h, getElem!_pos, key]

theorem enc32_get (c : Array Nat) (j k : Nat) (h : j < c.size) (hk : k < 4) :
    (enc32 c)[4 * j + k]! = .val ((BitVec.ofNat 32 c[j]!).extractLsb' (8 * k) 8) := by
  have h1 : 4 * j + k < 4 * c.size := by omega
  have h2 : (4 * j + k) / 4 = j := by omega
  have h3 : (4 * j + k) % 4 = k := by omega
  simp [enc32, getElem!_pos, h1, h2, h3]

theorem decode32_enc32 (c : Array Nat) (j : Nat) (h : j < c.size) :
    decode 32 (readBytes (enc32 c) (4 * j) 4) = some (BitVec.ofNat 32 c[j]!) := by
  rw [readBytes_four _ _ (by simp; omega)]
  have e := fun k hk => enc32_get c j k h hk
  rw [show 4 * j = 4 * j + 0 by rfl, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega)]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem encode32 (v : BitVec 32) : encode 32 v =
    [.val (v.extractLsb' 0 8), .val (v.extractLsb' 8 8), .val (v.extractLsb' 16 8),
     .val (v.extractLsb' 24 8)] := by
  simp [encode, List.range_succ]

theorem writeBytes_four (a : Array Byte) (o : Nat) (b0 b1 b2 b3 : Byte) :
    writeBytes a o [b0, b1, b2, b3] =
      (((a.set! o b0).set! (o + 1) b1).set! (o + 2) b2).set! (o + 3) b3 := by
  simp [writeBytes]

theorem store32_enc32 (c : Array Nat) (j : Nat) (v : BitVec 32) (h : j < c.size) :
    writeBytes (enc32 c) (4 * j) (encode 32 v) = enc32 (c.set! j v.toNat) := by
  rw [encode32, writeBytes_four]
  apply ext!
  · simp
  · intro i hi
    have hi' : i < 4 * c.size := by simpa using hi
    rw [get!_set! _ _ _ _ (by simp; omega), get!_set! _ _ _ _ (by simp; omega),
      get!_set! _ _ _ _ (by simp; omega), get!_set! _ _ _ _ (by simp; omega),
      enc32_get! _ _ hi', enc32_get! _ _ (by simpa using hi')]
    by_cases hij : i / 4 = j
    · have hget : (c.set! j v.toNat)[i / 4]! = v.toNat := by
        rw [hij, get!_set! _ _ _ _ h]; simp
      rw [hget, show BitVec.ofNat 32 v.toNat = v by simp]
      obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ i = 4 * j + k := ⟨i % 4, by omega, by omega⟩
      interval_cases k <;> simp
    · have hget : (c.set! j v.toNat)[i / 4]! = c[i / 4]! := by
        rw [get!_set! _ _ _ _ (by omega), ite_neg (by omega)]
      rw [hget, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]

end Bzip2.Bridge

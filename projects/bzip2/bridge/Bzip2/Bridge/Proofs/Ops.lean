import Bzip2.Bridge.Semantics
import Mathlib.Tactic

/-!
# The C bridge: what each operation does when it has no undefined behaviour

One `run` lemma per operation of `Bzip2.Bridge.Semantics`, under the conditions that rule out
UB, the unfolding of `Step.run`, and the byte views of integer arrays (`enc8`, `enc32`) with
their load and store lemmas: these are what the refinement proofs of lifted functions rewrite
with.
-/

namespace Bzip2.Bridge

theorem run_pure {α : Type} (a : α) (m : Mem) : (pure a : M α).run m = .ok (a, m) := rfl

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : Mem) :
    (x >>= f).run m = (match x.run m with
      | .ok (a, m') => (f a).run m'
      | .error e => .error e) := by
  show (x m >>= fun p => f p.1 p.2) =
    (match x m with | .ok (a, m') => f a m' | .error e => .error e)
  rcases x m with e | ⟨a, m'⟩ <;> rfl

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

theorem run_load {w b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {v : BitVec w}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + w / 8 ≤ obj.bytes.size)
    (ha : o % align = 0) (hv : decode w (readBytes obj.bytes o.toNat (w / 8)) = some v) :
    (load w (.mem b o) align).run m = .ok (v, m) := by
  unfold load
  rw [run_bind, run_access h hl h0 (by exact_mod_cast hn) ha]
  simp only [hv]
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

theorem run_store {w b : Nat} {v : BitVec w} {o : Int} {align : Nat} {m : Mem} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (hw : obj.writable = true) (h0 : 0 ≤ o)
    (hn : o + w / 8 ≤ obj.bytes.size) (ha : o % align = 0) :
    (store v (.mem b o) align).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o.toNat (encode w v) }) := by
  unfold store
  exact run_storeBytes h hl hw h0 (by simpa [encode] using hn) ha

/-! ## Arithmetic -/

theorem run_add_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.saddOverflow a b) :
    (add true false a b).run m = .ok (a + b, m) := by
  simp [add, h]
  rfl

theorem run_shl {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (shl false false a b).run m = .ok (a <<< b.toNat, m) := by
  simp [shl, show ¬ w ≤ b.toNat by omega]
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

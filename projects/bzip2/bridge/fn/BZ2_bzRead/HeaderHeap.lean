import fn.BZ2_bzRead.ModelCalls
import fn.BZ2_bzRead.Proof
import fn.BZ2_bzBuffToBuffDecompress.DefaultMalloc

/-!
# The bridge's `malloc` meets the premise about the block arrays

`Pre.heap` asks for `Mallocs` in each memory in which the call calls `BZ2_bzDecompress` in the
stream's header. `heap_of_top` proves it for the bridge's `malloc` (`Ordinary`: `Libc.extAt` with a
default placement, the default stack, the model's stdio) from one bound on the caller's memory `m0`:
its objects end below `2 ^ 60` (`Mem.top`). Nothing is assumed of a later memory.

The number of passes in the header has no bound here, and each call of `BZ2_decompress` leaves a
dead object, its `pos` (`decompress.c:310`). They do not add up, by induction on `Reached`
(`Track`):

* every new object is dead while the header is being read (`Fresh`): the state has no block array,
  so the allocator returned no block (`Made.header`, `fn/BZ2_bzDecompress/PassEnv.lean`), and stdio
  makes no object (`Kept`, `ModelCalls.lean`);
* the caller's objects are live or dead as they were, at the same places, but for those after the
  C library's state, which grows as the file is read, by at most `growth` bytes (`old_objects`);
* `Placement.reuse` puts `pos` just above the live objects, so never above `ceiling`, however many
  dead ones there are (`Fresh.place`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Bridge.Stdio.Model (base stateObj)
open Bzip2.Bridge.Stdio.Codec (State)
open Bzip2.Oracle (Stream.Decompress.step)
open Bzip2.Oracle.Stdio (File Handle ReadState maxUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Frame GrowingFrame idx pcCode posObj Supplied Allocates)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (top_frame)

/-! ## The environment -/

/-- **An environment with the bridge's own `malloc`, `free` and stack**, and the model's stdio. The
library's functions in it may be anything: the theorems assume their `Spec`s. -/
structure Ordinary (E : Env) : Prop where
  heap : ∃ (place : Placement) (other : String → List Val → M Val),
    (place = Placement.fresh E.addrBase ∨ place = Placement.reuse E.addrBase) ∧
    ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt place other f args E.addrBase
  stack : E.stackPlace = Placement.reuse E.addrBase
  addrBase : E.addrBase < 2 ^ 60
  stdio : ModelStdio E

/-- A call of `malloc` that returns null has made nothing. -/
theorem Ordinary.null {E : Env} (h : Ordinary E) {n : BitVec 64} {m m' : Mem}
    (run : (E.call "malloc" [.int 64 (Bits.ofBitVec n)]).run m = .ok (.ptr .null, m')) :
    m' = m := by
  obtain ⟨place, other, -, hE⟩ := h.heap
  rw [hE _ _ (Or.inl rfl)] at run
  unfold Libc.extAt Libc.mallocAt at run
  simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
    Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, run_get] at run
  cases v : Placement.valid E.addrBase m n.toNat (place m n.toNat) with
  | true =>
    simp only [v] at run
    cases run
  | false =>
    simp only [v] at run
    cases run
    rfl

/-- Without a block returned, the memories of `Supplied` differ by stores only. -/
theorem Ordinary.supplied {E : Env} (h : Ordinary E) {L : BZ2_decompress.Layout}
    (name : L.allocName = "default_bzalloc") {m m' : Mem} {bs : List Nat}
    (s : Supplied E L m bs m') : bs = [] → Frame (fun _ _ => True) m m' := by
  induction s with
  | start => exact fun _ => Frame.refl _ _
  | store _ F ih => exact fun e => (ih e).trans (F.mono fun _ _ _ => trivial)
  | @alloc bs m₁ a n r _ _ ha ih =>
    intro e
    cases ht : r.target with
    | some d => rw [ht] at e; cases e
    | none =>
      rw [ht] at e
      have call := ha.call
      rw [ite_eq_left name] at call
      have p : r.ptr = .null := by simp [BZ2_bzDecompressInit.Allocation.ptr, ht]
      rw [p] at call
      rw [h.null call]
      exact ih e

/-! ## Addresses -/

theorem past_mono {a n b k D : Nat} (h : a + n ≤ b + k + 16 * D) :
    Mem.past a n ≤ Mem.past b k + 16 * D := by
  unfold Mem.past
  omega

/-- The top of the first `k` objects when one of them, `st`, has grown by up to `16 * D` bytes and
the others have not: the objects before `st` have not moved. -/
theorem top_grow {addrBase D st n : Nat} {m m1 : Mem} (hn : n ≤ m.size)
    (h : ∀ b < n, ∀ o, m[b]? = some o → ∃ o', m1[b]? = some o' ∧ o'.addr = o.addr ∧
      o'.bytes.size ≤ o.bytes.size + if b = st then 16 * D else 0) :
    ∀ k ≤ n, Mem.top addrBase m1 k ≤ Mem.top addrBase m k + if st < k then 16 * D else 0
  | 0, _ => by simp [Mem.top]
  | k + 1, hk => by
    have ih := top_grow (addrBase := addrBase) hn h k (by omega)
    have hb : m[k]? = some m[k] := Array.getElem?_eq_getElem (by omega)
    obtain ⟨o', h1, ha, hs⟩ := h k (by omega) _ hb
    simp only [Mem.top, hb, h1, ha]
    have le : Mem.past (m[k].addr.getD (Mem.top addrBase m1 k)) o'.bytes.size ≤
        Mem.past (m[k].addr.getD (Mem.top addrBase m k)) m[k].bytes.size +
          if st < k + 1 then 16 * D else 0 := by
      have zero : ∀ {x y : Nat}, x ≤ y → x ≤ y + 16 * 0 := fun h => h
      cases m[k].addr with
      | some ad =>
        simp only [Option.getD_some]
        split
        · exact past_mono (by split at hs <;> omega)
        · rw [ite_eq_right (by omega)] at hs
          exact past_mono (D := 0) (by omega)
      | none =>
        simp only [Option.getD_none]
        split
        · refine past_mono ?_
          split at hs
          · rw [ite_eq_right (by omega)] at ih
            omega
          · split at ih <;> omega
        · rw [ite_eq_right (by omega)] at hs ih
          exact past_mono (D := 0) (by omega)
    split at ih <;> split at le <;> split <;> omega

/-- How much the C library's state can grow while the file is read, rounded up. -/
def growth (h : Handle) : Nat := 16 * ((max h.file.pos h.file.data.size + 1) / 16 + 1)

/-- No live object ends above it, while the header is being read. -/
def ceiling (E : Env) (m0 : Mem) (h : Handle) : Nat :=
  Mem.top E.addrBase m0 m0.size + growth h

/-- Every object made since the caller's memory is dead, small, and not above `T`. -/
def Fresh (m0 : Mem) (T : Nat) (m : Mem) : Prop :=
  ∀ b o, m0.size ≤ b → m[b]? = some o →
    o.live = false ∧ o.bytes.size ≤ 6 ∧ ∃ ad, o.addr = some ad ∧ ad ≤ T

/-- The caller's objects, in a later memory. -/
def Olds (m0 : Mem) (h : Handle) (m : Mem) : Prop :=
  ∀ b < m0.size, ∀ o, m0[b]? = some o → ∃ o', m[b]? = some o' ∧ o'.addr = o.addr ∧
    o'.live = o.live ∧ o'.bytes.size ≤ o.bytes.size + if b = base + 4 then growth h else 0

section
variable {E : Env} {m0 m : Mem} {h : Handle}

theorem Olds.past (O : Olds m0 h m) {b : Nat} (lt : b < m0.size) {o : Obj}
    (ho : m[b]? = some o) : Mem.past (E.addr m b) o.bytes.size ≤ ceiling E m0 h := by
  have t := top_grow (addrBase := E.addrBase) (D := (max h.file.pos h.file.data.size + 1) / 16 + 1)
    (st := base + 4) (Nat.le_refl m0.size) (fun b lt o ho => by
      obtain ⟨o', h1, h2, -, h3⟩ := O b lt o ho
      exact ⟨o', h1, h2, h3⟩) (b + 1) (by omega)
  have p : Mem.past (E.addr m b) o.bytes.size ≤ Mem.top E.addrBase m (b + 1) :=
    Mem.past_le_top ho
  have mono := Mem.top_mono E.addrBase m0 (show b + 1 ≤ m0.size by omega)
  unfold ceiling growth
  split at t <;> omega

/-- **The next `pos` is not above the ceiling**, however many dead ones there are. -/
theorem Fresh.place (N : Fresh m0 (ceiling E m0 h) m) (O : Olds m0 h m) (n : Nat) :
    Placement.reuse E.addrBase m n ≤ ceiling E m0 h := by
  rw [Placement.reuse_eq]
  refine list_foldl_inv _ (fun t => t ≤ ceiling E m0 h) _ _ ?_ fun t b _ ht => ?_
  · exact (Mem.first_le_top E.addrBase m0 m0.size).trans (Nat.le_add_right _ _)
  · unfold reuseStep
    cases hb : m[b]? with
    | none => exact ht
    | some o =>
      dsimp only
      split
      · rename_i live
        rcases Nat.lt_or_ge b m0.size with lt | ge
        · exact max_le ht (O.past (E := E) lt hb)
        · rw [(N b o ge hb).1] at live
          cases live
      · exact ht

/-- So every object ends below `2 ^ 61`. -/
theorem Fresh.room (N : Fresh m0 (ceiling E m0 h) m) (O : Olds m0 h m)
    (low : ceiling E m0 h + 32 ≤ 2 ^ 61) :
    ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 61 := by
  intro b o hb
  rcases Nat.lt_or_ge b m0.size with lt | ge
  · have := O.past (E := E) lt hb
    have := Mem.past_gt (E.addr m b) o.bytes.size
    omega
  · obtain ⟨-, size, ad, e, le⟩ := N b o ge hb
    have : E.addr m b = ad := by simp [Env.addr, Mem.addrOf, hb, e]
    omega

end

/-! ## The induction -/

section
variable {E : Env} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState} {S0 : State} {k : Nat}
  {σ : ReadState} {m m' : Mem}

/-- The Oracle's decompressor is in the stream's header. -/
def Header (σ : ReadState) : Prop := σ.state.stage = .parsing ∧ idx σ.state.parser.pc ≤ 3

/-- The C library's state in the caller's memory, with the handle's file as its stream `k`. -/
structure Library (m0 : Mem) (a : Args) (h0 : Handle) (S0 : State) (k : Nat) : Prop where
  at_ : Model.At m0 S0
  stream : a.f = Model.stream k
  file : S0.streams[k]? = some (.read, h0.file)

/-- What holds of each memory of the loop, beside its invariant. -/
structure Track (E : Env) (m0 : Mem) (a : Args) (h0 : Handle) (s0 : OState) (S0 : State) (k : Nat)
    (σ : ReadState) (m : Mem) : Prop where
  inv : Inv Model.lib m0 a h0 s0 σ m
  state : ∃ p e, Model.At m (withFile S0 k .read (moved h0.file p e))
  fresh : Header σ → Fresh m0 (ceiling E m0 h0) m

theorem Library.lt (l : Library m0 a h0 S0 k) : base + 4 < m0.size :=
  Stdio.lt_size l.at_.state

theorem Library.exists (F : Fixed E Model.lib m0 a h0 s0) : ∃ S0 k, Library m0 a h0 S0 k := by
  obtain ⟨⟨Y, g, s, r, -⟩, -⟩ := F.pre.read h0 s0 F.reads.handle F.reads.strm
  obtain ⟨S, k, hS, hf, hk, -⟩ := r.close.file
  exact ⟨S, k, hS, hf, hk⟩

/-- **The caller's objects**: only the C library's state has grown, by no more than the file has. -/
theorem Track.olds (l : Library m0 a h0 S0 k) (t : Track E m0 a h0 s0 S0 k σ m) :
    Olds m0 h0 m := by
  intro b lt o ho
  obtain ⟨p, e, st⟩ := t.state
  have same : ∀ {x : Obj}, m0[b]? = some x → m[b]? = some x → ∃ o', m[b]? = some o' ∧
      o'.addr = o.addr ∧ o'.live = o.live ∧
      o'.bytes.size ≤ o.bytes.size + if b = base + 4 then growth h0 else 0 := fun h1 h2 => by
    rw [ho, Option.some.injEq] at h1
    subst h1
    exact ⟨o, h2, rfl, rfl, Nat.le_add_right _ _⟩
  by_cases own : base ≤ b ∧ b < base + 5
  · obtain rfl | rfl | rfl | rfl | rfl : b = base ∨ b = base + 1 ∨ b = base + 2 ∨ b = base + 3 ∨
        b = base + 4 := by omega
    · exact same l.at_.stdin st.stdin
    · exact same l.at_.stdout st.stdout
    · exact same l.at_.ctype st.ctype
    · exact same l.at_.table st.table
    · have e0 := l.at_.state
      rw [ho, Option.some.injEq] at e0
      subst e0
      refine ⟨_, st.state, rfl, rfl, ?_⟩
      -- the position is the Oracle's
      obtain ⟨S, j, hS, hf, hj, -⟩ := t.inv.file.1
      obtain rfl := Meets.at_unique hS st
      obtain rfl := stream_inj (hf.symm.trans l.stream)
      have ltk : j < S0.streams.length := (List.getElem?_eq_some_iff.mp l.file).1
      have hj' : (Dir.read, moved h0.file p e) = (Dir.read, σ.file) := by
        simpa [withFile, ltk] using hj
      have pos : p = σ.file.pos := congrArg (fun x => x.2.pos) hj'
      have le := t.inv.pos
      have size := state_size l.file p e
      have bit : e.toNat ≤ 1 := e.toNat_le
      rw [ite_eq_left rfl]
      unfold growth
      omega
  · obtain ⟨o', h1, sh, -⟩ := t.inv.step.keeps b 0 o ho own
    exact ⟨o', h1, sh.addr, sh.live, by rw [sh.size]; exact Nat.le_add_right _ _⟩

/-- The calls of stdio keep `Track`. -/
theorem Track.kept (l : Library m0 a h0 S0 k) (t : Track E m0 a h0 s0 S0 k σ m) {σ' : ReadState}
    (I : Inv Model.lib m0 a h0 s0 σ' m') (same : σ'.state = σ.state) (K : Kept a.f m m') :
    Track E m0 a h0 s0 S0 k σ' m' where
  inv := I
  state := by
    obtain ⟨p, e, st⟩ := t.state
    have ltk : k < S0.streams.length := (List.getElem?_eq_some_iff.mp l.file).1
    obtain ⟨p', e', st'⟩ := K.state _ k .read (moved h0.file p e) st l.stream
      (by simp [withFile, ltk])
    refine ⟨p', e', ?_⟩
    have eq : withFile (withFile S0 k .read (moved h0.file p e)) k .read
        (moved (moved h0.file p e) p' e') = withFile S0 k .read (moved h0.file p' e') := by
      simp [withFile, moved, List.set_set]
    rwa [eq] at st'
  fresh hd b o ge ho := by
    have hd' : Header σ := by unfold Header at hd ⊢; rwa [same] at hd
    have lt : b < m.size := K.size ▸ Stdio.lt_size ho
    have ne : b ≠ base + 4 := by have := l.lt; omega
    obtain ⟨o', h1, sh⟩ := K.shape b _ ne (Array.getElem?_eq_getElem lt)
    rw [ho, Option.some.injEq] at h1
    subst h1
    obtain ⟨live, size, ad, e, le⟩ := t.fresh hd' b _ ge (Array.getElem?_eq_getElem lt)
    exact ⟨sh.live.trans live, by rw [sh.size]; exact size, ad, sh.addr.trans e, le⟩

/-- Two pointers at one place are equal. -/
theorem at_ptr_inj {b o : Nat} {p q : Ptr} (h : At m b o (encodePtr p))
    (h' : At m b o (encodePtr q)) : p = q := by
  obtain ⟨x, hx, -, h1⟩ := h
  obtain ⟨y, hy, -, h2⟩ := h'
  rw [hx, Option.some.injEq] at hy
  subst hy
  have e := (h1 0 (by simp [encodePtr])).symm.trans (h2 0 (by simp [encodePtr]))
  simpa [encodePtr] using e

/-- The code in `s->state` says that the Oracle is in the header. -/
theorem Inv.header_of {L : Lib} (I : Inv L m0 a h0 s0 σ m) {db : Nat}
    (hd : InHeader a.hb db m) : Header σ := by
  obtain ⟨ptr, c, c1, c2, code⟩ := hd
  obtain ⟨Y, g, s, r, -⟩ := I.handle
  have es : s = σ.state := by
    have := r.strm
    simp only [held, Bzip2.Oracle.Stdio.Strm.decompress.injEq] at this
    exact this.symm
  subst es
  have pl := r.close.place
  have sl := (r.stream.base r.live).slot
  unfold BZ2_decompress.Layout.dp at sl
  rw [pl.sb, pl.s, pl.d] at sl
  have e := at_ptr_inj ptr sl
  simp only [Ptr.mem.injEq] at e
  obtain rfl := e.1
  have key : ∀ {v : BitVec 32}, At m Y.db (Y.d + 8) (encode 32 v) → v.toNat = c := fun h => by
    rw [pl.d, Nat.zero_add] at h
    rw [BZ2_bzDecompress.at_enc32_inj' h code, BitVec.toNat_ofNat]
    omega
  cases st : σ.state.stage with
  | parsing =>
    refine ⟨st, ?_⟩
    have := key (r.stream.parsing st).state
    have pc : (pcCode σ.state.parser.pc).toNat = 10 + idx σ.state.parser.pc := by
      cases σ.state.parser.pc <;> rfl
    omega
  | output =>
    have := key (r.stream.output st).state
    simp at this
    omega
  | idle =>
    have := key (r.stream.idle st).state
    simp at this
    omega
  | halted status => exact absurd st (r.live status)

/-- The premise in a memory of the loop. -/
theorem Track.mallocs (o : Ordinary E) (l : Library m0 a h0 S0 k)
    (low : ceiling E m0 h0 + 32 ≤ 2 ^ 61) (nf : a.alloc.failIn = none)
    (t : Track E m0 a h0 s0 S0 k σ m) (db : Nat) (hd : InHeader a.hb db m) :
    Mallocs E db m a.alloc := by
  obtain ⟨place, other, hplace, hE⟩ := o.heap
  refine Mallocs.of_heap (BZ2_bzBuffToBuffDecompress.heap_default hplace hE o.stack
    (Nat.lt_trans o.addrBase (by decide)) ?_) nf
  exact (t.fresh (t.inv.header_of hd)).room (t.olds l) low

/-- **A call of `BZ2_bzDecompress` that returns `BZ_OK`** keeps `Track`. -/
theorem Track.again (o : Ordinary E) (F : Fixed E Model.lib m0 a h0 s0)
    (l : Library m0 a h0 S0 k) (low : ceiling E m0 h0 + 32 ≤ 2 ^ 61)
    (nf : a.alloc.failIn = none) (t : Track E m0 a h0 s0 S0 k σ m)
    (A : Again E a.f a.hb m m') : ∃ σ', Track E m0 a h0 s0 S0 k σ' m' := by
  obtain ⟨c, f, -, -, -⟩ := A
  rename_i m1 r v
  obtain ⟨m2, c2, ends, ob, R2, C2, L2⟩ := decompress_run F t.inv (t.mallocs o l low nf)
  obtain ⟨code, rfl⟩ := int_inj (c2.symm.trans c)
  have s1 := status_zero.mp code
  have live := ends.live (Or.inl s1)
  have I2 : Inv Model.lib m0 a h0 s0 (called a.len.toNat σ σ.unused σ.file) m2 :=
    { toRest := R2
      handle := L2 live
      header := fun h1 h2 => by
        obtain ⟨h3, h4, h5⟩ := ends.header h1 h2
        exact h5.trans (t.inv.header h3 h4) }
  have t2 : Track E m0 a h0 s0 S0 k (called a.len.toNat σ σ.unused σ.file) m2 := by
    refine ⟨I2, ?_, fun hd b x ge hx => ?_⟩
    · obtain ⟨p, e, st⟩ := t.state
      exact ⟨p, e, Meets.at_agree st ob.agree⟩
    · obtain ⟨h3, h4, -⟩ := ends.header hd.1 hd.2
      have N := t.fresh ⟨h3, h4⟩
      rcases Nat.lt_or_ge b m.size with lt | new
      · -- an object that was there before the call
        obtain ⟨W, P⟩ := ob.old
        obtain ⟨y, hy, lv, -, -, sz, ad, -⟩ := P b _ (Array.getElem?_eq_getElem lt)
        rw [hx, Option.some.injEq] at hy
        subst hy
        obtain ⟨q1, q2, ad', q3, q4⟩ := N b _ ge (Array.getElem?_eq_getElem lt)
        exact ⟨lv.trans q1, by rw [sz]; exact q2, ad', ad.trans q3, q4⟩
      · -- `pos`
        obtain ⟨X, X', name, made⟩ := ob.made
        obtain ⟨Y, g, s, rd, -⟩ := I2.handle
        have es : s = (called a.len.toNat σ σ.unused σ.file).state := by
          have := rd.strm
          simp only [held, Bzip2.Oracle.Stdio.Strm.decompress.injEq] at this
          exact this.symm
        subst es
        obtain ⟨n1, n2, n3⟩ := (rd.stream.parsing hd.1).inv.toInvCommon.noArrays hd.2
        have none : ∀ b, ¬ BZ2_decompress.ArrayObj X'
            (called a.len.toNat σ σ.unused σ.file).state.parser b := by
          rintro b (⟨-, c | c⟩ | ⟨-, c⟩)
          · exact absurd (n1.symm.trans c) Bool.false_ne_true
          · exact absurd (n2.symm.trans c) Bool.false_ne_true
          · exact absurd (n3.symm.trans c) Bool.false_ne_true
        obtain ⟨m3, sup, all⟩ := made.header none
        obtain ⟨up, x3, h3, a3, z3, -⟩ := all b x new hx
        have G := o.supplied (L := { X with pb := m.size }) name sup rfl
        have lt3 := Stdio.lt_size h3
        rw [G.size, Array.size_push] at lt3
        obtain rfl : b = m.size := by omega
        obtain ⟨y, hy, -, -, -, sy, ay, -⟩ := G.obj m.size _ Array.getElem?_push_size
        rw [h3, Option.some.injEq] at hy
        subst hy
        refine ⟨?_, ?_, _, a3.symm.trans ay, ?_⟩
        · cases e : x.live with
          | false => rfl
          | true => exact absurd (up e) (Nat.lt_irrefl _)
        · rw [← z3, sy]
          simp [posObj]
        · rw [o.stack]
          exact N.place (t.olds l) 6
  obtain ⟨file2, open2⟩ := I2.file
  obtain ⟨v3, m4, c3, e3, file3, S3, O3⟩ := F.feof Model.lib F.hc.feof a.f σ.file
    m2 (StackRoom.of_same (by have := F.room; unfold StackRoom at this ⊢; omega) I2.step.stack)
    file2 open2
  obtain ⟨-, rfl⟩ := int_inj (c3.symm.trans f)
  exact ⟨_, t2.kept l (I2.quiet F S3 O3 file3 (atEof_same _)) rfl (kept_myfeof o.stdio c3)⟩

theorem Track.refill (o : Ordinary E) (F : Fixed E Model.lib m0 a h0 s0)
    (l : Library m0 a h0 S0 k) (t : Track E m0 a h0 s0 S0 k σ m)
    (R : Refill E a.f a.hb m m') : ∃ σ', Track E m0 a h0 s0 S0 k σ' m' := by
  rcases refill_run F t.inv (Bits.ofBitVec a.len) with ⟨_, _, no, -⟩ | ⟨u, F', m1, -, -, I, R1, -⟩
  · exact absurd R (no m')
  · obtain rfl := R1.unique R
    obtain ⟨-, -, own⟩ := t.inv.reg
    exact ⟨_, t.kept l I rfl (kept_refill o.stdio (own 0) R)⟩

/-- `Track` at the head of the first pass. -/
theorem Track.start (F : Fixed E Model.lib m0 a h0 s0) (l : Library m0 a h0 S0 k) :
    Track E m0 a h0 s0 S0 k (start a h0 s0) (begun a m0) := by
  obtain ⟨-, own, -, -⟩ := handle_reg F.pre F.reads.handle
  have K : Kept a.f m0 (begun a m0) := by
    have put : ∀ m o bs, Kept a.f m (BZ2_hbCreateDecodeTables.putBytes m a.hb o bs) :=
      fun m o bs => .of_frame (BZ2_decompress.frame_put m a.hb o bs) fun b k w c => by
        obtain ⟨rfl, -⟩ := w
        exact own 0 c
    exact (((Kept.of_frame (BZ2_bzReadOpen.setErr_frame m0 a.err 0) fun b k w =>
      (err_apart F.pre w).2.1).trans (put _ _ _)).trans (put _ _ _)).trans (put _ _ _)
  refine ⟨begun_inv F, K.state S0 k .read h0.file l.at_ l.stream l.file, fun _ b o ge ho => ?_⟩
  have := Stdio.lt_size ho
  rw [K.size] at this
  omega

/-- **The bridge's `malloc` meets `Pre.heap`**, for a call that comes to the loop, from a bound on
the caller's memory: its objects end below `2 ^ 60`. The Oracle's allocator is one that lets no
allocation fail. -/
theorem heap_of_top (o : Ordinary E) (hc : Callees E Model.lib)
    (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) (hs : StackRoom E m0 16)
    (pre : Given E Model.lib m0 a) (nf : a.alloc.failIn = none)
    (top : Mem.top E.addrBase m0 m0.size ≤ 2 ^ 60) :
    (∃ h s, a.Reads h s) → ∀ m1 db, Reached E a m0 m1 → InHeader a.hb db m1 →
      Mallocs E db m1 a.alloc := by
  rintro ⟨h, s, reads⟩ m1 db R hd
  have F : Fixed E Model.lib m0 a h s := ⟨hc, feof, dec, hs, pre, reads⟩
  obtain ⟨S0, k, l⟩ := Library.exists F
  have low : ceiling E m0 h + 32 ≤ 2 ^ 61 := by
    have size := (pre.loop h s reads).size
    have mx : (BitVec.intMax 32).toNat = 2147483647 := by decide
    rw [mx] at size
    unfold ceiling growth
    omega
  have all : ∀ m1, Reached E a m0 m1 → ∃ σ, Track E m0 a h s S0 k σ m1 := by
    intro m1 R
    induction R with
    | first R => exact (Track.start F l).refill o F l R
    | next _ A R ih =>
      obtain ⟨σ, t⟩ := ih
      obtain ⟨σ', t'⟩ := t.again o F l low nf A
      exact t'.refill o F l R
  obtain ⟨σ, t⟩ := all m1 R
  exact t.mallocs o l low nf db hd

/-- **All of `Pre`**, for such an environment: nothing is assumed of the allocator but which it
is. -/
theorem pre_of_top (o : Ordinary E) (hc : Callees E Model.lib)
    (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) (hs : StackRoom E m0 16)
    (pre : Given E Model.lib m0 a) (nf : a.alloc.failIn = none)
    (top : Mem.top E.addrBase m0 m0.size ≤ 2 ^ 60) : Pre E Model.lib m0 a :=
  ⟨pre, heap_of_top o hc feof dec hs pre nf top⟩

end

end Bzip2.Bridge.Fn.BZ2_bzRead

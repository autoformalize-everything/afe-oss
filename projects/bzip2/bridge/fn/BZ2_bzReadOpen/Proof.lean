import fn.BZ2_bzReadOpen.Answers
import fn.BZ2_bzReadOpen.Rests

/-!
# `BZ2_bzReadOpen` refines `Stdio.readOpen` (`bzlib.c:1090-1142`)

`refines` puts the parts together. The function has two halves. Up to the return of `ferror`
(`bzlib.c:1101-1110`) the caller's memory `m` becomes `m1`, the memory that the C library leaves.
From there on the function changes `*bzerror` and objects of its own only (`Writes`), and
`finish` turns that into what `Post` says of the caller and the C library.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region)
open Bzip2.Oracle.Stdio (File Code maxUnused readOpen Reply)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame GrowingFrame enc32_length putList)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (initialState modeBits badVerbosity)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (callbacks Later block)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive HeapObject)

/-- Fuel for every call: a constant number of blocks, and two for each of at most 5000 bytes. -/
def fuelBound : Nat := 10040

/-- **From the memory `m1` that the C library left**: what the function then does keeps the
library's state, and with what came before it is one step from the caller's memory. -/
theorem finish {E : Env} {L : Lib} (hc : Callees E L) {e : Option (Nat × Nat)}
    {m m1 m' : Mem} {f : Ptr} (small : ∀ b k, errBytes e b k → b < m.size)
    (apart : ∀ b k, errBytes e b k → ¬ L.Own m b k)
    (S : L.Step (errBytes e) m m1) (O : L.Others f m m1)
    (G : GrowingFrame (Writes e m1.size) m1 m') :
    L.Step (errBytes e) m m' ∧ L.Others f m m' ∧ L.Own m' = L.Own m1 ∧
      ∀ d g F, L.Holds d g F m1 → L.Holds d g F m' := by
  have ap1 : ∀ b k, errBytes e b k → ¬ L.Own m1 b k := fun b k w =>
    S.apart (small b k w) (apart b k w)
  obtain ⟨S', own, holds⟩ := stream_step hc S.ready ap1 G
  exact ⟨(S.trans S').mono fun _ _ w => w.elim id id,
    fun d g F ne h => holds d g F (O d g F ne h), own, holds⟩

/-- A failed call leaves no live object of its own. -/
theorem post_failed {E : Env} {L : Lib} {m m' : Mem} {a : Args} {R : Reply Unit} {c : Code}
    {n : Nat} (h1 : R.code = some c) (h2 : R.handle = none) (h3 : R.file = a.oracleFile)
    (live : R.alloc.live = a.alloc.live)
    (code : ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c)))
    (file : ∀ F, a.oracleFile = some F → L.Holds .read a.file F m')
    (S : L.Step (errBytes a.err) m m') (O : L.Others a.file m m')
    (begins : Begins E m a n) (dead : ∀ b, n ≤ b → ¬ Alive m' b) :
    Post E L m a R .null m' where
  code := ⟨c, h1, code⟩
  null := fun _ => rfl
  handleIn := fun h e => by rw [h2] at e; cases e
  file := fun F e => file F (h3.symm.trans e)
  others := O
  step := S
  allocs := ⟨n, [], begins, List.nodup_nil, live.symm,
    fun _ hb => absurd hb List.not_mem_nil,
    fun b hb => ⟨fun h => absurd h (dead b hb), fun h => absurd h List.not_mem_nil⟩⟩

theorem not_alive_of_ge {m : Mem} {b : Nat} (h : m.size ≤ b) : ¬ Alive m b := fun ⟨o, ho, _⟩ => by
  rw [Array.getElem?_eq_none h] at ho
  cases ho

/-- Ending another object changes nothing here. -/
theorem at_set {m : Mem} {b c o : Nat} {bs : List Byte} {x : Obj} (h : At m b o bs) (ne : b ≠ c) :
    At (m.set! c x) b o bs := by
  obtain ⟨y, hy, r⟩ := h
  refine ⟨y, ?_, r⟩
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm ne), hy]

/-- `ferror` and the test of its result (`bzlib.c:1110`). -/
theorem goes_ferror {E : Env} {m m1 : Mem} {arg file : Ptr} {v s : Bits 32} {u : Ptr}
    {nu : Bits 32} {r : BitVec 32}
    (run : (callExt E "ferror" [.ptr file]).run m = .ok (.int 32 r, m1)) :
    Goes E 1 (.bb41 arg file v s u nu) m
      (if r != 0 then .bb44 arg else .bb52 arg file v s u nu) m1 := by
  have ne : Bits.ne (Bits.ofBitVec r) (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool (r != 0) := by
    simp only [bits_simp]
  refine Goes.one ?_
  show (bb41 E arg file v s u nu).run m = _
  unfold bb41
  rw [run_bind, run_bind, run]
  cases c : (r != 0) <;>
    simp only [Val.asInt, ↓reduceDIte, run_pure, run_bind, ne, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte]

/-- `malloc(sizeof(bzFile))` and the test of its result (`bzlib.c:1113-1114`). -/
theorem goes_malloc {E : Env} {m m1 : Mem} {arg file : Ptr} {v s : Bits 32} {u : Ptr}
    {nu : Bits 32} {p : Ptr} (up : Usable m1 p)
    (run : (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 5104))]).run m =
      .ok (.ptr p, m1)) :
    Goes E 1 (.bb52 arg file v s u nu) m
      (if p == .null then .bb56 arg p else .bb64 arg file v s u nu p) m1 := by
  have ok : ∀ v ∈ [Val.int 64 (Bits.ofBitVec (BitVec.ofNat 64 5104))], ArgOk m v := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    rfl
  refine Goes.one ?_
  show (bb52 E arg file v s u nu).run m = _
  unfold bb52
  rw [run_bind, run_bind, show (5104 : BitVec 64) = BitVec.ofNat 64 5104 from rfl, run_callExt ok,
    run]
  cases c : (p == .null) <;>
    simp only [Val.asPtr, run_pure, run_bind, run_eq_null E up, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte]

/-- The new handle is a `ReadRep` of the Oracle's. -/
theorem Built.rep {L : Lib} {hb db n : Nat} {f : Ptr} {v : BitVec 32} {small : Bool}
    {u u' : ByteArray} {F : File} {m : Mem} (b : Built hb db f v small n u m) (ne : db ≠ hb)
    (hn : n ≤ 5000) (size : u'.size = n) (same : ∀ k < n, u'.get! k = u.get! k)
    (file : L.Holds .read f F m) (opened : F.closed = false)
    (own : ∀ k, ¬ L.Own m hb k ∧ ¬ L.Own m db k) :
    ReadIn L hb f v (fun b _ => b = hb ∨ b = db)
      { file := F, strm := .decompress (initialState small), unused := u', lastErr := .ok } m := by
  have pl := layout_place hb db
  refine ⟨layout hb db, ghost v, initialState small, ?_, fun b k h => ?_⟩
  case refine_2 =>
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  exact
    { strm := rfl
      live := fun status c => by cases c
      close :=
        { place := pl
          object := b.object
          handle := b.handle
          file := file
          opened := opened
          writing := b.writing
          lastErr := b.lastErr
          initialised := b.initialised
          stream := b.stream.closeable
          bzfree := b.bzfree
          opaque_ := b.opaque_
          state := b.state
          distinct := .initial small ne
          apart := fun c k h => by
            rcases h with rfl | rfl | h
            · exact (own k).1
            · exact (own k).2
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h }
      stream := b.stream
      parser := Bzip2.Proofs.StreamInvariance.Resume.parserOk_init small
      verbosity := rfl
      unread := ⟨0, n, by dsimp only; omega, hn, b.bufN, b.nextIn, by
          dsimp only
          rw [size]
          exact b.availIn, fun k hk => by
          dsimp only at hk ⊢
          rw [same k (by omega)]
          exact b.bytes k (by omega)⟩
      credit := by
        have c : BZ2_bzDecompress.credit (ghost v).currBlockNo (initialState small) = 32 := rfl
        have : maxUnused = 5000 := rfl
        dsimp only
        omega }

/-- **Every return of `BZ2_bzReadOpen`**, for the C library's clauses that it uses and the
initializer's `Spec`. -/
theorem refines (E : Env) (L : Lib) (hc : Callees E L)
    (spec : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit")) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre E L m a) :
    ∃ p m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.file
        (Bits.ofBitVec a.verbosity) (Bits.ofBitVec a.small) a.unused
        (Bits.ofBitVec a.nUnused)).run m = .ok (p, m')) ∧
      Post E L m a (readOpen a.oracleFile a.verbosity.toInt a.small.toInt a.bytes a.nUnused.toInt
        a.alloc) p m' := by
  have eok : ErrOk a.err m.size m := fun b o h =>
    let ⟨r, al, _⟩ := pre.err b o h
    ⟨r, al, BZ2_bzDecompress.lt_of_reg r⟩
  have esmall : ∀ b k, errBytes a.err b k → b < m.size := by
    intro b k w
    cases e : a.err with
    | none => rw [e] at w; exact w.elim
    | some q =>
      rw [e] at w
      rw [show b = q.1 from w.1]
      exact (eok q.1 q.2 e).2.2
  have eapart : ∀ b k, errBytes a.err b k → ¬ L.Own m b k := by
    intro b k w
    cases e : a.err with
    | none => rw [e] at w; exact w.elim
    | some q =>
      rw [e] at w
      obtain ⟨w0, w1, w2⟩ := w
      rw [w0]
      exact (pre.err q.1 q.2 e).2.2 k w1 w2
  -- `BZ_SETERR(BZ_OK)` and the checks
  have F0 := setErr_frame m a.err 0
  have start := goes_start (E := E) eok a.file (Bits.ofBitVec a.verbosity)
    (Bits.ofBitVec a.small) a.unused (Bits.ofBitVec a.nUnused)
  have ferr := pre.heap
  obtain ⟨S0, own0, holds0⟩ := stream_step hc pre.ready eapart
    (F0.growing.mono fun _ _ w => Or.inl w)
  have eok0 := eok.frame F0.growing
  have ufile : Usable m a.file := by
    cases e : a.oracleFile with
    | none => rw [pre.null_file e]; exact usable_null m
    | some F =>
      obtain ⟨h1, h2⟩ := pre.file F e
      exact (hc.holds_usable h1 h2).1
  have uunused : Usable m a.unused := by
    cases e : a.bytes with
    | none => rw [pre.null_unused e]; exact usable_null m
    | some u => exact (pre.unused u e).1
  have checks := goes_checks (E := E) (errPtr a.err) a.file a.verbosity a.small a.unused a.nUnused
    (F0.usable ufile) (F0.usable uunused)
  have src0 : ∀ {b o bs}, At m b o bs → (∀ k, o ≤ k → k < o + bs.length → ¬ errBytes a.err b k) →
      At (setErr m a.err 0) b o bs := fun ha h => F0.at_ ha h
  have size0 := F0.size
  have begins : ∀ r m1, (callExt E "ferror" [.ptr a.file]).run (setErr m a.err 0) = .ok (r, m1) →
      Begins E m a m1.size := fun r m1 h => Or.inr ⟨r, m1, h, rfl⟩
  have first : ∀ r m1, (callExt E "ferror" [.ptr a.file]).run (setErr m a.err 0) = .ok (r, m1) →
      m.size ≤ m1.size → ∀ n, Begins E m a n → n ≤ m1.size := by
    rintro r m1 h le n (rfl | ⟨r', m', hr, rfl⟩)
    · exact le
    · cases h.symm.trans hr
      exact Nat.le_refl _
  generalize setErr m a.err 0 = m0 at *
  -- the parameter error
  have param : bad a.file a.verbosity a.small a.unused a.nUnused = true →
      ∀ R : Reply Unit, R.code = some .paramError → R.handle = none → R.file = a.oracleFile →
        R.alloc = a.alloc → ∃ p m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err)
          a.file (Bits.ofBitVec a.verbosity) (Bits.ofBitVec a.small) a.unused
          (Bits.ofBitVec a.nUnused)).run m = .ok (p, m')) ∧ Post E L m a R p m' := by
    intro hb R h1 h2 h3 h4
    rw [hb, ite_eq_left rfl] at checks
    obtain ⟨k, hk, run⟩ := ((start.trans checks).trans (goes_param eok0)).ret
    have F1 := setErr_frame m0 a.err (BitVec.ofInt 32 (-2))
    obtain ⟨S, O, -, holds⟩ := finish hc esmall eapart S0
      (fun d g G _ h => holds0 d g G h) (F1.growing.mono fun _ _ w => Or.inl w)
    refine ⟨.null, _, ⟨k, by unfold fuelBound; omega, run⟩,
      post_failed (n := m.size) h1 h2 h3 (by rw [h4]) (fun b o e => setErr_at eok0 _ b o e)
        (fun F e => holds _ _ _ (holds0 _ _ _ (pre.file F e).1)) S O (Or.inl rfl)
        fun b hb => not_alive_of_ge (by rw [F1.size, size0]; exact hb)⟩
  cases hF : a.oracleFile with
  | none =>
    refine param ?_ _ rfl rfl hF.symm rfl
    rw [pre.null_file hF]
    simp [bad]
  | some F =>
  obtain ⟨hfile, opened⟩ := pre.file F hF
  have badeq := bad_eq a.verbosity a.small a.nUnused (hc.holds_usable hfile opened).2
    pre.null_unused fun u h => (pre.unused u h).2
  cases rej : Rejects a.verbosity.toInt a.small.toInt a.bytes a.nUnused.toInt with
  | true =>
    rw [readOpen_rejects rej]
    exact param (badeq.trans rej) _ rfl rfl hF.symm rfl
  | false =>
  clear param
  rw [badeq, rej, ite_eq_right Bool.false_ne_true] at checks
  -- `ferror`
  obtain ⟨r, m1, hrun, hr, hh, hstep, hoth⟩ := hc.ferror .read a.file F m0
    (holds0 _ _ _ hfile) opened
  have S1 : L.Step (errBytes a.err) m m1 := (S0.trans hstep).mono fun _ _ w => w.elim id False.elim
  have O1 : L.Others a.file m m1 := fun d g G ne h => hoth d g G ne (holds0 _ _ _ h)
  have eok1 : ErrOk a.err m.size m1 := by
    intro b o e
    obtain ⟨r0, al, lt⟩ := eok0 b o e
    exact ⟨step_reg hstep r0 (by omega) (by rw [own0]; exact (pre.err b o e).2.2), al, lt⟩
  have room1 := hs.of_same S1.stack
  have begins1 := begins _ _ hrun
  have g1 := (start.trans checks).trans (goes_ferror hrun)
  have le1 : m.size ≤ m1.size := S1.size_le
  -- an error indicator
  by_cases r0 : r = 0
  swap
  · have fe : F.ferror = true := hr.mp r0
    rw [readOpen_error rej fe]
    rw [show (r != 0) = true by simpa using r0, ite_eq_left rfl] at g1
    obtain ⟨k, hk, run⟩ := (g1.trans (goes_io eok1)).ret
    have F1 := setErr_frame m1 a.err (BitVec.ofInt 32 (-6))
    obtain ⟨S, O, -, holds⟩ := finish hc esmall eapart S1 O1
      (F1.growing.mono fun _ _ w => Or.inl w)
    exact ⟨.null, _, ⟨k, by unfold fuelBound; omega, run⟩,
      post_failed (n := m1.size) (c := .ioError) rfl rfl hF.symm rfl
        (fun b o e => setErr_at eok1 _ b o e)
        (fun F' e => by rw [hF] at e; cases e; exact holds _ _ _ hh) S O begins1
        fun b hb => not_alive_of_ge (by rw [F1.size]; exact hb)⟩
  have fe : F.ferror = false := by
    cases c : F.ferror with
    | false => rfl
    | true => exact absurd r0 (hr.mpr c)
  subst r0
  rw [show ((0 : BitVec 32) != 0) = false from rfl, ite_eq_right Bool.false_ne_true] at g1
  -- `malloc(sizeof(bzFile))`
  have mallocs := ferr (fun F' e => by rw [hF] at e; cases e; exact fe) _ _ hrun
  have at1 := mallocs.file
  unfold Attempt at at1
  cases t : a.alloc.take with
  | none =>
    rw [readOpen_file rej fe t]
    rw [t] at at1
    have g2 := g1.trans (goes_malloc (usable_null m1) at1)
    rw [show (Ptr.null == Ptr.null) = true from rfl, ite_eq_left rfl] at g2
    obtain ⟨k, hk, run⟩ := (g2.trans (goes_mem eok1)).ret
    have F1 := setErr_frame m1 a.err (BitVec.ofInt 32 (-3))
    obtain ⟨S, O, -, holds⟩ := finish hc esmall eapart S1 O1
      (F1.growing.mono fun _ _ w => Or.inl w)
    exact ⟨.null, _, ⟨k, by unfold fuelBound; omega, run⟩,
      post_failed (n := m1.size) (c := .memError) rfl rfl hF.symm rfl
        (fun b o e => setErr_at eok1 _ b o e)
        (fun F' e => by rw [hF] at e; cases e; exact holds _ _ _ hh) S O begins1
        fun b hb => not_alive_of_ge (by rw [F1.size]; exact hb)⟩
  | some a1 =>
  rw [t] at at1
  obtain ⟨x, at1⟩ := at1
  obtain ⟨hv, hsm, n0, n5, nn⟩ := accepted rej
  have hm2 : (m1.push (block 5104 x))[m1.size]? = some (block 5104 x) := Array.getElem?_push_size
  have g2 := g1.trans (goes_malloc (usable_mem hm2 rfl) at1)
  rw [mem_eq, ite_eq_right Bool.false_ne_true] at g2
  have G2 := growing_push (Writes a.err m1.size) m1 (block 5104 x) (by simp [block])
  have fo : FileObject m1.size (m1.push (block 5104 x)) :=
    ⟨block 5104 x, hm2, rfl, rfl, rfl, by simp [block]⟩
  have later2 : Later E m1 (m1.push (block 5104 x)) := Later.refl.heap (by omega)
    (by unfold BZ2_bzBuffToBuffDecompress.maxBlock; omega) at1
  have size2 : (m1.push (block 5104 x)).size = m1.size + 1 := Array.size_push ..
  have state3 : ∃ x', (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 5104))]).run m1 =
      .ok (.ptr (.mem m1.size 0), m1.push (block 5104 x')) ∧
      callbacks.installed (putList (fieldWrites m1.size a.file)
        (setErr (m1.push (block 5104 x)) a.err 0)) (strm m1.size) = atState m1 a.err a.file x' :=
    ⟨x, at1, rfl⟩
  generalize m1.push (block 5104 x) = m2 at *
  -- the fields
  have eok2 := eok1.frame G2
  have F2 := setErr_frame m2 a.err 0
  have g3 := g2.trans (goes_fields eok2 fo a.file _ _ _ _)
  have F3 := fieldWrites_frame (setErr m2 a.err 0) m1.size a.file
  have op3 := opened_fields (fo.frame F2.growing) a.file (a.bytes.getD .empty)
  have err3 : ∀ b o, a.err = some (b, o) → At (putList (fieldWrites m1.size a.file)
      (setErr m2 a.err 0)) b o (encode 32 (0 : BitVec 32)) := fun b o e =>
    F3.at_ (setErr_at eok2 0 b o e) fun k _ _ w => by have := (eok2 b o e).2.2; omega
  have F23 : Frame (Writes a.err m1.size) m2
      (putList (fieldWrites m1.size a.file) (setErr m2 a.err 0)) :=
    (F2.mono fun _ _ w => Or.inl w).trans (F3.mono fun _ _ w => Or.inr (Nat.le_of_eq w.symm))
  generalize putList (fieldWrites m1.size a.file) (setErr m2 a.err 0) = m3 at *
  -- the copy
  have hn : a.nUnused.toInt = (a.nUnused.toNat : Int) := by
    have := a.nUnused.isLt
    rw [BitVec.toInt_eq_toNat_cond] at n0 ⊢
    split at n0 <;> rename_i c
    · rw [ite_eq_left c]
    · omega
  have copy : ∃ m4, Goes E 10001 (.bb82 a.unused (Bits.ofBitVec a.nUnused) (errPtr a.err)
        (Bits.ofBitVec a.verbosity) (Bits.ofBitVec a.small) (.mem m1.size 0)) m3
      (.bb96 (errPtr a.err) (Bits.ofBitVec a.verbosity) (Bits.ofBitVec a.small)
        (.mem m1.size 0)) m4 ∧
      Opened m1.size a.file a.nUnused.toNat (a.bytes.getD .empty) m4 ∧
      Frame (fun b _ => b = m1.size) m3 m4 ∧ (a.nUnused = 0 → m4 = m3) := by
    rcases Nat.eq_zero_or_pos a.nUnused.toNat with z | pos
    · have z' : a.nUnused = 0 := BitVec.eq_of_toNat_eq z
      rw [z]
      rw [z']
      exact ⟨m3, (goes_copied m3 _ _ _ _ _).mono (by omega), op3, Frame.refl _ _,
        fun _ => rfl⟩
    · cases hu : a.bytes with
      | none => have := nn hu; omega
      | some u =>
        obtain ⟨hp, -, ⟨y, hy, ly⟩, bytes⟩ := pre.copied u hu (by omega) n5
        have ublt : a.ub < m.size := (Array.getElem?_eq_some_iff.mp hy).1
        have ne : a.ub ≠ m1.size := by omega
        have src : ∀ i < a.nUnused.toNat, At m1 a.ub (a.uo + i) [.val (u.get! i).toBitVec] := by
          intro i hi
          obtain ⟨h1, h2, h3⟩ := bytes i hi
          have one : ∀ k, a.uo + i ≤ k → k < a.uo + i + [Byte.val (u.get! i).toBitVec].length →
              k = a.uo + i := fun k k1 k2 => by rw [List.length_singleton] at k2; omega
          exact step_at hstep (src0 h1 fun k k1 k2 => by rw [one k k1 k2]; exact h3)
            (by simp) fun k k1 k2 => by rw [one k k1 k2, own0]; exact h2
        have src3 : ∀ i < a.nUnused.toNat,
            At m3 a.ub (a.uo + i) [.val (u.get! i).toBitVec] := by
          intro i hi
          have one : ∀ k, a.uo + i ≤ k → k < a.uo + i + [Byte.val (u.get! i).toBitVec].length →
              ¬ Writes a.err m1.size a.ub k := fun k k1 k2 w => by
            rw [List.length_singleton] at k2
            obtain rfl : k = a.uo + i := by omega
            rcases w with w | w
            · exact (bytes i hi).2.2 w
            · omega
          exact F23.at_ (G2.at_ (src i hi) one) one
        have live3 : ∃ x, m3[a.ub]? = some x ∧ x.live = true := by
          obtain ⟨y1, hy1, sh, -⟩ := S1.keeps a.ub a.uo y hy
            (by have := (bytes 0 pos).2.1; rwa [Nat.add_zero] at this)
          obtain ⟨y2, hy2, l2, _⟩ := (G2.trans F23.growing).obj _ _ hy1
          exact ⟨y2, hy2, l2.trans (sh.live.trans ly)⟩
        rw [hu, Option.getD_some] at op3
        obtain ⟨m4, g, o4, F4⟩ := goes_copy (E := E) (errPtr a.err) (Bits.ofBitVec a.verbosity)
          (Bits.ofBitVec a.small) ne a.nUnused.toNat 0 m3 (by omega) op3 live3
          fun i _ hi => src3 i (by omega)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show a.uo + 0 = a.uo from rfl, ← hp] at g
        rw [Nat.zero_add] at o4
        exact ⟨m4, g.mono (by omega), o4, F4, fun z => by rw [z] at pos; cases pos⟩
  obtain ⟨m4, g4, op4, F4, none4⟩ := copy
  have g4 := g3.trans g4
  have hn5 : a.nUnused.toNat ≤ 5000 := by omega
  have F24 : Frame (Writes a.err m1.size) m2 m4 :=
    F23.trans (F4.mono fun _ _ w => Or.inr (Nat.le_of_eq w.symm))
  have err4 : ∀ b o, a.err = some (b, o) → At m4 b o (encode 32 (0 : BitVec 32)) := fun b o e =>
    F4.at_ (err3 b o e) fun k _ _ w => by have := (eok2 b o e).2.2; omega
  have G4 := G2.trans F24.growing
  have eok4 := eok1.frame G4
  have size4 : m4.size = m1.size + 1 := F24.size.trans size2
  have room4 := room1.of_same G4.same
  -- `BZ2_bzDecompressInit`
  have one := mallocs.state _ a1 ⟨(later2.frame (F24.mono fun _ _ _ => trivial)).frame
    ((installed_frame m4 m1.size).mono fun _ _ _ => trivial), fun z => by
      rw [none4 z]
      exact state3.imp fun _ h => h⟩ t
  have live1 := take_live t
  cases t1 : a1.take with
  | none =>
    rw [readOpen_state rej fe t t1]
    obtain ⟨m5, y, F5, hy, hk, at5, g5⟩ := goes_init_fails spec eok4 op4 room4 hv
      (a.small.toInt == 1) t1 one mallocs.free
    rw [← hsm] at g5
    obtain ⟨k, hk', run⟩ := (g4.trans g5).ret
    have G5 : GrowingFrame (Writes a.err m1.size) m1 m5 :=
      G4.trans (F5.growing.mono fun b k w => w.imp id fun w => Nat.le_of_eq w.symm)
    obtain ⟨S, O, -, holds⟩ := finish hc esmall eapart S1 O1
      (growing_free G5 hy hk (Nat.le_refl _))
    refine ⟨.null, _, ⟨k, by unfold fuelBound; omega, run⟩,
      post_failed (n := m1.size) (c := .memError) rfl rfl hF.symm ?_
        (fun b o e => at_set (at5 b o e (by have := (eok4 b o e).2.2; omega))
          (by have := (eok4 b o e).2.2; omega))
        (fun F' e => by rw [hF] at e; cases e; exact holds _ _ _ hh) S O begins1 ?_⟩
    · show a1.live - 1 = _
      omega
    · rintro b hb ⟨z, hz, lz⟩
      have lt := (Array.getElem?_eq_some_iff.mp hz).1
      have : m5.size = m1.size + 1 := F5.size.trans size4
      have e : b = m1.size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at lt
        omega
      rw [e, Stdio.getElem?_set! _ _ (by omega), ite_eq_left rfl] at hz
      cases hz
      cases lz
  | some a2 =>
    rw [readOpen_ok rej fe t t1]
    obtain ⟨m5, g5, built, wrote, size5, G5⟩ := goes_init_ok spec (errPtr a.err) op4 hn5 room4 hv
      (a.small.toInt == 1) t1 one
    rw [← hsm] at g5
    obtain ⟨k, hk', run⟩ := (g4.trans g5).ret
    have G6 : GrowingFrame (Writes a.err m1.size) m1 m5 :=
      G4.trans (G5.mono fun b k w => Or.inr (by omega))
    obtain ⟨S, O, own, holds⟩ := finish hc esmall eapart S1 O1 G6
    have hsize : a.nUnused.toNat ≤ (a.bytes.getD .empty).size := by
      cases hu : a.bytes with
      | none => have := nn hu; omega
      | some u =>
        rcases Nat.eq_zero_or_pos a.nUnused.toNat with z | pos
        · omega
        · exact (pre.copied u hu (by omega) n5).2.1
    have ext := extract_bytes (a.bytes.getD .empty) hsize
    have tn : a.nUnused.toInt.toNat = a.nUnused.toNat := by omega
    have noown : ∀ b, m1.size ≤ b → ∀ k, ¬ L.Own m5 b k := fun b hb k h => by
      rw [own] at h
      have := hc.own_lt S1.ready h
      omega
    refine ⟨.mem m1.size 0, m5, ⟨k, by unfold fuelBound; omega, run⟩, ?_⟩
    exact
      { code := ⟨.ok, rfl, fun b o e => G5.at_ (err4 b o e) fun k _ _ w => by
          have := (eok4 b o e).2.2
          omega⟩
        null := fun h => by cases h
        handleIn := fun h e => by
          cases e
          rw [tn]
          have own5 : ∀ k, ¬ L.Own m5 m1.size k ∧ ¬ L.Own m5 m4.size k := fun k =>
            ⟨noown _ (Nat.le_refl _) k, noown _ (by omega) k⟩
          refine ⟨m1.size, le1, first _ _ hrun le1, rfl, ?_, m4.size, by omega, ?_, ?_, own5,
            fun m6 eh ed hf own6 => ((built.congr wrote (by omega) eh ed).rep (by omega) hn5
              ext.1 ext.2 hf opened own6).rep⟩
          · obtain ⟨Y, g, s, at_, mine⟩ := built.rep (by omega) hn5 ext.1 ext.2
              (holds _ _ _ hh) opened own5
            exact ⟨Y, g, s, at_, fun b k c => by rcases mine b k c with rfl | rfl <;> omega⟩
          · obtain ⟨o, ho, hl, -⟩ := built.object
            exact ⟨o, ho, hl⟩
          · obtain ⟨-, o, ho, hl, -⟩ := built.state
            exact ⟨o, ho, hl⟩
        file := fun F' e => by cases e; exact holds _ _ _ hh
        others := O
        step := S
        allocs := by
          refine ⟨m1.size, [m1.size, m4.size], begins1, by simp; omega, ?_, ?_, fun b hb => ?_⟩
          · have := take_live t1
            show a.alloc.live + 2 = a2.live
            omega
          · intro b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨z, hz, -⟩
              have := (Array.getElem?_eq_some_iff.mp hz).1
              omega
            · rintro (rfl | rfl)
              · obtain ⟨o, ho, hl, -⟩ := built.object
                exact ⟨o, ho, hl⟩
              · obtain ⟨-, o, ho, hl, -⟩ := built.state
                exact ⟨o, ho, hl⟩ }

end Bzip2.Bridge.Fn.BZ2_bzReadOpen

import Bzip2.Bridge.Stdio.Model

/-!
# The contract can be met

`contract`: the environment of `Stdio/Model.lean` meets every clause of `Contract`.
`hostIs_start`: for every host of the oracle there is a memory in which it is the one the calls
see.
-/

namespace Bzip2.Bridge.Stdio.Meets

open Bzip2.Oracle.Stdio (File Host)
open Codec (State)
open Model

/-! ## The state in memory -/

theorem at_unique {m : Mem} {S S' : State} (h : At m S) (h' : At m S') : S = S' := by
  have he := h.state.symm.trans h'.state
  have := congrArg readState (Option.some.inj he)
  rw [readState_stateObj, readState_stateObj] at this
  exact Option.some.inj this

theorem usable_stream {m : Mem} {S : State} (h : At m S) (k : Nat) : Usable m (stream k) :=
  ⟨_, h.state, rfl⟩

theorem find_stream {m : Mem} {S : State} {k : Nat} {d : Dir} {F : File} (h : At m S)
    (hk : S.streams[k]? = some (d, F)) : find m (stream k) = some (S, k, d, F) := by
  simp [find, stream, h.state, readState_stateObj, hk]

/-- A change to the state object. -/
theorem at_set {m : Mem} {S S' : State} (h : At m S) (h2 : 2 ≤ S'.streams.length) :
    At (m.set! (base + 4) (stateObj S')) S' := by
  have hs := lt_size h.state
  constructor
  all_goals first
    | exact h2
    | rw [getElem?_set! _ _ hs]
  · rw [ite_neg (by omega), h.stdin]
  · rw [ite_neg (by omega), h.stdout]
  · rw [ite_neg (by omega), h.ctype]
  · rw [ite_neg (by omega), h.table]
  · rw [ite_pos rfl]

/-- The live stack objects are the same after an object is replaced by one of its kind of use. -/
theorem same_set {m : Mem} {b : Nat} {x y : Obj} (hx : m[b]? = some x)
    (h : Shape x y ∨ x.kind = .global ∧ y.kind = .global) : Mem.Same m (m.set! b y) := by
  refine ⟨by simp, fun c => ?_⟩
  unfold Mem.stackSize
  rw [getElem?_set! _ _ (lt_size hx)]
  by_cases hc : c = b
  · subst hc
    rw [ite_pos rfl, hx]
    rcases h with ⟨hs, hk, hl, -, -⟩ | ⟨h1, h2⟩
    · simp [hs, hk, hl]
    · simp [h1, h2]
  · rw [ite_neg hc]

/-- A change to the state object is all inside the footprint. -/
theorem step_set {m : Mem} {S S' : State} (h : At m S) (h2 : 2 ≤ S'.streams.length) :
    lib.Step .none m (m.set! (base + 4) (stateObj S')) where
  ready := ⟨S', at_set h h2⟩
  size_le := by simp
  keeps b i o ho ha := by
    have hb : b ≠ base + 4 := fun he => ha ⟨by omega, by omega⟩
    exact ⟨o, by rw [getElem?_set! _ _ (lt_size h.state), ite_neg hb, ho], Shape.refl o,
      fun _ => rfl⟩
  own _ _ ho := .inl ho
  stack := same_set h.state (.inr ⟨rfl, rfl⟩)
  std _ _ hs := ⟨⟨S', at_set h h2⟩, hs.2⟩

/-- A call on one stream changes that stream's file and no other. -/
theorem onFile_run {m : Mem} {d : Dir} {f : Ptr} {F : File} (op : File → Val × File)
    (h : lib.Holds d f F m) (ho : F.closed = false) (hs : (op F).2.std = F.std) :
    ∃ m', (onFile f op).run m = .ok ((op F).1, m') ∧ lib.Holds d f (op F).2 m' ∧
      lib.Step .none m m' ∧ lib.Others f m m' := by
  obtain ⟨S, k, hS, rfl, hk, hstd⟩ := h
  have h2 : 2 ≤ (S.streams.set k (d, (op F).2)).length := by simpa using hS.two
  have hlt : k < S.streams.length := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨Model.store m S k d (op F).2, ?_, ⟨_, k, at_set hS h2, rfl, ?_, fun _ => ?_⟩,
    step_set hS h2, ?_⟩
  · unfold onFile
    rw [run_bind, run_get]
    dsimp only
    rw [find_stream hS hk]
    rfl
  · simp [hlt]
  · rw [hs]; exact hstd ho
  · rintro e g G hg ⟨S', j, hS', rfl, hj, hstd'⟩
    obtain rfl := at_unique hS hS'
    have hne : k ≠ j := fun he => hg (by rw [he])
    exact ⟨_, j, at_set hS h2, rfl, by simp [hne, hj], hstd'⟩

/-! ## The frame -/

theorem agree_owned {m m' : Mem} (h : AgreeOn (lib.Own m) m m') {b : Nat} {o : Obj}
    (ho : m[b]? = some o) (hb : base ≤ b ∧ b < base + 5) : m'[b]? = some o := by
  obtain ⟨o', h', hs, -⟩ := h.bytes b 0 o ho hb
  rw [h', hs.eq fun i => ?_]
  obtain ⟨o₂, h₂, -, he⟩ := h.bytes b i o ho hb
  rw [h'] at h₂
  cases h₂
  exact he

theorem at_agree {m m' : Mem} {S : State} (hS : At m S) (h : AgreeOn (lib.Own m) m m') :
    At m' S where
  stdin := agree_owned h hS.stdin (by omega)
  stdout := agree_owned h hS.stdout (by omega)
  ctype := agree_owned h hS.ctype (by omega)
  table := agree_owned h hS.table (by omega)
  state := agree_owned h hS.state (by omega)
  two := hS.two

theorem quiet_agree {m m' : Mem} (h : AgreeOn (lib.Own m) m m') : lib.Quiet m m' where
  holds := by
    rintro d f F ⟨S, k, hS, hf⟩
    exact ⟨S, k, at_agree hS h, hf⟩
  opens := by
    rintro src d r ⟨S, hS, hr⟩
    exact ⟨S, at_agree hS h, hr⟩

/-! ## Writing to the caller's bytes -/

theorem poke_eq {m : Mem} {b o : Nat} {x : Obj} (bs : List (BitVec 8)) (hx : m[b]? = some x) :
    poke m b o bs = m.set! b { x with bytes := writeBytes x.bytes o (bs.map .val) } := by
  simp only [poke, hx]

theorem poke_nil (m : Mem) (b o : Nat) : poke m b o [] = m := by
  unfold poke
  split
  · rename_i x hx
    refine Array.ext_getElem? fun i => ?_
    rw [getElem?_set! _ _ (lt_size hx)]
    by_cases hi : i = b
    · subst hi; rw [ite_pos rfl, hx]; rfl
    · rw [ite_neg hi]
  · rfl

/-- What writing outside the footprint does. -/
theorem poke_run {m : Mem} {S : State} {b o : Nat} {x : Obj} (bs : List (BitVec 8))
    (hS : At m S) (hb : lib.Buf m b o bs.length x) :
    ∃ x', (poke m b o bs)[b]? = some x' ∧ BytesAt x' o bs ∧ lib.Quiet m (poke m b o bs) ∧
      lib.Step (.range b o bs.length) m (poke m b o bs) := by
  have hfit : o + (bs.map Byte.val).length ≤ x.bytes.size := by simpa using hb.fits
  have hag := AgreeOn.write (R := lib.Own m) hb.object_at hfit (by simpa using hb.apart)
  have hsh : Shape x { x with bytes := writeBytes x.bytes o (bs.map .val) } :=
    ⟨StackNeutral.writeBytes_size _ _ _, rfl, rfl, rfl, rfl⟩
  rw [poke_eq bs hb.object_at]
  refine ⟨_, by rw [getElem?_set! _ _ (lt_size hb.object_at), ite_pos rfl], fun i hi => ?_,
    quiet_agree hag, ⟨S, at_agree hS hag⟩, hag.size_le, fun c i y hy _ => ?_, fun _ _ h => .inl h,
    same_set hb.object_at (.inl hsh), fun _ _ hs => ⟨⟨S, at_agree hS hag⟩, hs.2⟩⟩
  · rw [getElem?_writeBytes _ _ _ _ hfit, ite_pos (by simp; omega)]
    simp [hi]
  · rw [getElem?_set! _ _ (lt_size hb.object_at)]
    by_cases hc : c = b
    · subst hc
      rw [hb.object_at] at hy
      cases hy
      refine ⟨_, ite_pos rfl, hsh, fun hn => ?_⟩
      rw [getElem?_writeBytes _ _ _ _ hfit, ite_neg fun h => hn ⟨rfl, by simpa using h⟩]
    · exact ⟨y, by rw [ite_neg hc, hy], Shape.refl y, fun _ => rfl⟩

/-! ## Strings and buffers -/

theorem strOf_drop (l : List Byte) : ∀ (s : List (BitVec 8)) (o : Nat), (∀ c ∈ s, c ≠ 0) →
    (∀ i (h : i < (s ++ [0]).length), l[o + i]? = some (.val (s ++ [0])[i])) →
    strOf (l.drop o) = s := by
  intro s
  induction s with
  | nil =>
    intro o _ h
    have h0 := h 0 (by simp)
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h0
    rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    simp only [Nat.add_zero] at he
    simp [he, strOf]
  | cons c s ih =>
    intro o hz h
    have h0 := h 0 (by simp)
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h0
    rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    simp only [Nat.add_zero] at he
    have hc : c ≠ 0 := hz c (by simp)
    rw [he]
    simp only [List.cons_append, List.getElem_cons_zero, strOf, hc, ite_false]
    rw [ih (o + 1) (fun c hc => hz c (by simp [hc])) fun i hi => ?_]
    have := h (i + 1) (by simpa using hi)
    rw [show o + 1 + i = o + (i + 1) by omega, this]
    simp

theorem strAt_eq {m : Mem} {b o : Nat} {x : Obj} {s : List (BitVec 8)}
    (h : lib.CStr m b o x s) : strAt m b o = s := by
  simp only [strAt, h.buf.object_at]
  exact strOf_drop _ s o h.nonzero fun i hi => by simpa using h.bytes i hi

theorem peek_eq {m : Mem} {b o n : Nat} {x : Obj} {bs : ByteArray} (hx : m[b]? = some x)
    (hn : bs.size = n) (hd : DefinedAt x o (bytesOf bs)) : peek m b o n = bs := by
  subst hn
  simp only [peek, hx]
  obtain ⟨a⟩ := bs
  congr 1
  refine Array.ext (by simp [ByteArray.size]) fun i h1 h2 => ?_
  have := hd i (by simpa [bytesOf] using h2)
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, this]
  simp [bytesOf]

theorem usable_buf {m : Mem} {b o n : Nat} {x : Obj} (h : lib.Buf m b o n x) (k : Int) :
    Usable m (.mem b k) := ⟨x, h.object_at, h.live⟩

/-! ## The files -/

theorem fgetc_std (F : File) : F.fgetc.2.std = F.std := by
  unfold File.fgetc; split <;> rfl

theorem fgetc_closed (F : File) : F.fgetc.2.closed = F.closed := by
  unfold File.fgetc; split <;> rfl

theorem ungetc_std (F : File) (c : UInt8) : (F.ungetc c).std = F.std := by
  unfold File.ungetc; split <;> rfl

theorem fwrite_std (F : File) (bs : ByteArray) : (F.fwrite bs).2.std = F.std := by
  unfold File.fwrite; split
  · rfl
  · split <;> rfl

theorem fflush_std (F : File) : F.fflush.std = F.std := by
  unfold File.fflush; split <;> rfl

theorem fread_le (F : File) (n : Nat) : (F.fread n).1.size ≤ n := by
  simp only [File.fread, ByteArray.size_extract]; omega

/-! ## The calls -/

theorem holds_usable {m : Mem} {d : Dir} {f : Ptr} {F : File} (h : lib.Holds d f F m) :
    Usable m f := by
  obtain ⟨S, k, hS, rfl, -⟩ := h
  exact usable_stream hS k

/-- A call whose only argument is the stream. -/
theorem file_call {m : Mem} {d : Dir} {f : Ptr} {F : File} (name : String)
    (op : File → Val × File) (hc : env.call name [.ptr f] = onFile f op)
    (h : lib.Holds d f F m) (ho : F.closed = false) (hs : (op F).2.std = F.std) :
    ∃ m', (callExt env name [.ptr f]).run m = .ok ((op F).1, m') ∧ lib.Holds d f (op F).2 m' ∧
      lib.Step .none m m' ∧ lib.Others f m m' := by
  rw [run_callExt (by simpa [ArgOk] using holds_usable h), hc]
  exact onFile_run op h ho hs

theorem ferror : lib.Ferror fun args => callExt env "ferror" args := by
  intro d f F m h ho
  obtain ⟨m', hr, hh, hs, hot⟩ := file_call "ferror" _ rfl h ho rfl
  refine ⟨_, m', hr, ?_, hh, hs, hot⟩
  cases F.ferror <;> simp

theorem fgetc : lib.Fgetc fun args => callExt env "fgetc" args := fun _ F _ h ho =>
  file_call "fgetc" (fun F => (.int 32 (Lib.charOrEof F.fgetc.1), F.fgetc.2)) rfl h ho
    (fgetc_std F)

theorem fflush : lib.Fflush fun args => callExt env "fflush" args := fun _ F _ h ho =>
  ⟨_, file_call "fflush" (fun F => (.int 32 (0 : BitVec 32), F.fflush)) rfl h ho (fflush_std F)⟩

theorem fclose : lib.Fclose fun args => callExt env "fclose" args := fun _ _ _ _ h ho _ =>
  ⟨_, file_call "fclose" (fun F => (.int 32 (0 : BitVec 32), F.fclose)) rfl h ho rfl⟩

theorem ungetc : lib.Ungetc (fun args => callExt env "fgetc" args)
    fun args => callExt env "ungetc" args := by
  intro f F c m m₁ h ho hc hr
  obtain ⟨m', hr', hh, -⟩ := fgetc f F m h ho
  rw [hc, hr] at hr'
  cases hr'
  have hv : UInt8.ofBitVec ((Lib.charOrEof (some c)).setWidth 8) = c := by
    apply UInt8.toBitVec_inj.mp
    simp [Lib.charOrEof]
  obtain ⟨m', hr', hh', hs, hot⟩ := onFile_run (fun F => (.int 32 (Lib.charOrEof (some c)),
    F.ungetc (UInt8.ofBitVec ((Lib.charOrEof (some c)).setWidth 8)))) hh
    (by rw [fgetc_closed, ho]) (ungetc_std _ _)
  rw [hv] at hh'
  refine ⟨Bits.ofBitVec (Lib.charOrEof (some c)), m', ?_, hh', hs, hot⟩
  show StateT.run _ _ = _
  rw [run_callExt (by simpa [ArgOk, Bits.ofBitVec] using holds_usable hh)]
  exact hr'

theorem fwrite : lib.Fwrite fun args => callExt env "fwrite" args := by
  intro f F b o x n bs m h ho hb hn hd
  obtain ⟨m', hr, hh, hs, hot⟩ := onFile_run
    (fun F => (.int 64 (BitVec.ofNat 64 (F.fwrite bs).1), (F.fwrite bs).2)) h ho (fwrite_std F bs)
  refine ⟨m', ?_, hh, hs, hot⟩
  show StateT.run _ _ = _
  rw [run_callExt (by simpa [ArgOk, Bits.ofBitVec] using ⟨usable_buf hb o, holds_usable h⟩)]
  have hp : peek m b (o : Int).toNat n.toNat = bs := peek_eq hb.object_at hn hd
  show (Model.fwrite b o n f).run m = _
  unfold Model.fwrite
  rw [run_bind, run_get]
  simp only [Bits.ofBitVec, hp]
  exact hr

theorem fread : lib.Fread fun args => callExt env "fread" args := by
  intro f F b o x n m h ho hb hw
  have hu := usable_buf hb o
  have huf := holds_usable h
  have hle := fread_le F n.toNat
  obtain ⟨m₁, hr, hh, hs, hot⟩ := onFile_run (fun F => (.void, (F.fread n.toNat).2)) h ho rfl
  have hlen : (bytesOf (F.fread n.toNat).1).length = (F.fread n.toNat).1.size :=
    length_bytesOf _
  have hrun : (callExt env "fread" [.ptr (.mem b (o : Int)), .int 64 (1 : BitVec 64), .int 64 n,
      .ptr f]).run m = .ok (.int 64 (BitVec.ofNat 64 (F.fread n.toNat).1.size),
        poke m₁ b o (bytesOf (F.fread n.toNat).1)) := by
    rw [run_callExt (by simpa [ArgOk, Bits.ofBitVec] using ⟨hu, huf⟩)]
    obtain ⟨S, k, hS, rfl, hk, -⟩ := h
    have hf := find_stream hS hk
    unfold onFile at hr
    rw [run_bind, run_get] at hr
    simp only [hf] at hr
    cases hr
    show (Model.fread b o n (stream k)).run m = _
    unfold Model.fread
    rw [run_bind, run_get]
    simp only [hf]
    rfl
  have hkeep : ∀ y, lib.Buf m₁ b o (bytesOf (F.fread n.toNat).1).length y →
      ∃ (m' : Mem) (x' : Obj), (callExt env "fread" [.ptr (.mem b (o : Int)),
        .int 64 (1 : BitVec 64), .int 64 n, .ptr f]).run m =
          .ok (.int 64 (BitVec.ofNat 64 (F.fread n.toNat).1.size), m') ∧
        m'[b]? = some x' ∧ BytesAt x' o (bytesOf (F.fread n.toNat).1) ∧
        lib.Holds .read f (F.fread n.toNat).2 m' ∧
        lib.Step (.range b o (F.fread n.toNat).1.size) m m' ∧ lib.Others f m m' := by
    intro y hy
    obtain ⟨S, hS⟩ := hs.ready
    obtain ⟨x', hx', hbytes, hq, hst⟩ := poke_run _ hS hy
    refine ⟨_, x', hrun, hx', hbytes, hq.holds _ _ _ hh, ?_, fun d g G hg hG =>
      hq.holds _ _ _ (hot d g G hg hG)⟩
    rw [hlen] at hst
    exact (hs.trans hst).mono fun _ _ hw => hw.elim False.elim id
  by_cases h0 : (F.fread n.toNat).1.size = 0
  · have hnil : bytesOf (F.fread n.toNat).1 = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
    have hlt : b < m₁.size := Nat.lt_of_lt_of_le (lt_size hb.object_at) hs.size_le
    rw [hnil, poke_nil] at hrun
    refine ⟨m₁, m₁[b], hrun, by simp [hlt], by simp [hnil, BytesAt], hh,
      hs.mono fun _ _ hw => hw.elim, hot⟩
  · have hbo : ¬ (base ≤ b ∧ b < base + 5) := hb.apart o (Nat.le_refl o) (by omega)
    have hx : m₁[b]? = some x := hs.object hb.object_at (fun _ => hbo) fun _ hw => hw
    exact hkeep x ⟨hx, hb.live, by have := hb.fits; omega, fun _ _ _ => hbo⟩

/-- `fopen` and `fdopen` answer with `State.next`. -/
theorem openNext_run {m : Mem} {src : Source} {d : Dir} {r : Option File}
    (h : lib.Opens src d r m) : ∃ (p : Ptr) (m' : Mem),
      (openNext d.mode).run m = .ok (.ptr p, m') ∧ lib.Opened d p m m' r ∧
      lib.Step .none m m' := by
  obtain ⟨S, hS, hr, hcl⟩ := h
  have hread : (m[base + 4]?.bind readState) = some S := by
    simp [hS.state, readState_stateObj]
  have hrefl : AgreeOn (lib.Own m) m m := ⟨Nat.le_refl _, fun _ _ o ho _ => ⟨o, ho, .refl o, rfl⟩⟩
  unfold openNext
  rw [run_bind, run_get]
  simp only [hread]
  cases r with
  | none =>
    simp only [hr]
    exact ⟨.null, m, rfl, ⟨rfl, quiet_agree hrefl⟩, ⟨S, hS⟩, Nat.le_refl _,
      fun _ _ o ho _ => ⟨o, ho, .refl o, fun _ => rfl⟩, fun _ _ h => .inl h, .refl m,
      fun _ _ h => h⟩
  | some F =>
    simp only [hr]
    have hd : (if d.mode = Dir.mode .write then Dir.write else .read) = d := by
      cases d <;> decide
    rw [hd]
    have h2 : 2 ≤ (S.streams ++ [(d, { F with std := false })]).length := by
      have := hS.two; simp; omega
    refine ⟨_, _, rfl, ⟨⟨_, _, at_set hS h2, rfl, by simp, fun _ => ?_⟩, ?_, ?_⟩, step_set hS h2⟩
    · have := hS.two
      simp only [Bool.false_eq_true, false_iff]; omega
    · rintro e g G - ⟨S', j, hS', rfl, hj, hstd⟩
      obtain rfl := at_unique hS hS'
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      exact ⟨_, j, at_set hS h2, rfl, by simp [List.getElem?_append_left hlt, hj], hstd⟩
    · rintro e g G ⟨S', j, hS', rfl, hj, -⟩ - he
      obtain rfl := at_unique hS hS'
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      simp only [stream, Ptr.mem.injEq, true_and] at he
      omega

theorem fopen : lib.Fopen fun args => callExt env "fopen" args := by
  intro b o x name b₁ o₁ x₁ d r m hp hm h
  obtain ⟨p, m', hr, ho⟩ := openNext_run h
  refine ⟨p, m', ?_, ho⟩
  show StateT.run _ _ = _
  rw [run_callExt (by simpa [ArgOk] using ⟨usable_buf hp.buf o, usable_buf hm.buf o₁⟩)]
  show (get >>= fun m => openNext (strAt m b₁ (o₁ : Int).toNat) : M Val).run m = _
  rw [run_bind, run_get]
  simpa only [Int.toNat_natCast, strAt_eq hm] using hr

theorem fdopen : lib.Fdopen fun args => callExt env "fdopen" args := by
  intro fd b₁ o₁ x₁ d r m hm h
  obtain ⟨p, m', hr, ho⟩ := openNext_run h
  refine ⟨p, m', ?_, ho⟩
  show StateT.run _ _ = _
  rw [run_callExt (by simpa [ArgOk, Bits.ofBitVec] using usable_buf hm.buf o₁)]
  show (get >>= fun m => openNext (strAt m b₁ (o₁ : Int).toNat) : M Val).run m = _
  rw [run_bind, run_get]
  simpa only [Int.toNat_natCast, strAt_eq hm] using hr

theorem strcat : lib.Strcat fun args => callExt env "strcat" args := by
  rintro b o x s b₁ o₁ x₁ t m ⟨S, hS⟩ hs ht hb - -
  have hbuf : lib.Buf m b (o + s.length) (t ++ [0]).length x :=
    ⟨hb.object_at, hb.live, by have := hb.fits; simp; omega,
      fun i h1 h2 => hb.apart i (by omega) (by simp at h2; omega)⟩
  obtain ⟨x', hx', hbytes, hq, hst⟩ := poke_run _ hS hbuf
  refine ⟨_, x', ?_, hx', hbytes, hq, by simpa using hst⟩
  show StateT.run _ _ = _
  rw [run_callExt (by simpa [ArgOk] using ⟨usable_buf hs.buf o, usable_buf ht.buf o₁⟩)]
  show (Model.strcat b o b₁ o₁).run m = _
  simp only [Model.strcat, Int.toNat_natCast]
  rw [← strAt_eq hs, ← strAt_eq ht]
  rfl

theorem quiet_refl (m : Mem) : lib.Quiet m m := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem step_refl {m : Mem} (h : lib.Ready m) : lib.Step .none m m :=
  ⟨h, Nat.le_refl _, fun _ _ o ho _ => ⟨o, ho, .refl o, fun _ => rfl⟩, fun _ _ h => .inl h,
    .refl m, fun _ _ h => h⟩

theorem strcmp : lib.Strcmp fun args => callExt env "strcmp" args := by
  intro b o x s b₁ o₁ x₁ t m hr hs ht
  refine ⟨if s = t then 0 else 1, m, ?_, by split <;> simp_all, quiet_refl m, step_refl hr⟩
  show StateT.run _ _ = _
  rw [run_callExt (by simpa [ArgOk] using ⟨usable_buf hs.buf o, usable_buf ht.buf o₁⟩)]
  show (Model.strcmp b o b₁ o₁).run m = _
  simp only [Model.strcmp, Int.toNat_natCast]
  rw [run_bind, run_get]
  simp only [strAt_eq hs, strAt_eq ht]
  rfl

theorem loadPtr_owned {m : Mem} {b : Nat} {p : Ptr}
    (h : m[b]? = some (owned (encodePtr p))) : (loadPtr (.mem b 0) 8).run m = .ok (p, m) :=
  run_loadPtr h rfl (by simp) (by simp [owned, encodePtr]) (by simp)
    (by simp [owned, encodePtr, readBytes, decodePtr, List.range, List.range.loop])

theorem table_size : table.bytes.size = 512 := by decide +kernel

theorem table_read : ∀ c : Fin 256,
    decode 16 (readBytes table.bytes (c.val * 2) 2) = some (digitBit c) := by decide +kernel

theorem ctypeB : lib.CtypeB fun args => callExt env "__ctype_b_loc" args := by
  rintro m ⟨S, hS⟩
  refine ⟨.mem (base + 2) 0, .mem (base + 3) 0, m, ?_, loadPtr_owned hS.ctype, fun c hc => ?_,
    quiet_refl m, step_refl ⟨S, hS⟩⟩
  · show StateT.run _ _ = _
    rw [run_callExt (by simp)]
    rfl
  · refine ⟨.mem (base + 3) ((c : Int) * 2), digitBit c, ?_, ?_, ?_⟩
    · rw [run_gep hS.table rfl (by simp [inbounds, table_size]; omega)]
      simp
    · refine run_load hS.table rfl (by omega) (by rw [table_size]; omega) (by omega) ?_
      have := table_read ⟨c, hc⟩
      rwa [show ((c : Int) * 2).toNat = c * 2 by omega]
    · unfold digitBit
      split <;> simp_all

/-! ## The contract -/

theorem names : ∀ g ∈ Globals.all, g.name ≠ "stdin" ∧ g.name ≠ "stdout" := by decide +kernel

theorem find_std {n : String} (h : ∀ g ∈ Globals.all, g.name ≠ n) :
    globalAddr Globals.all stdVar n = stdVar n := by
  unfold globalAddr
  rw [List.findIdx?_eq_none_iff.mpr (by simpa using h)]

/-- **The contract can be met.** -/
theorem contract : Contract env lib where
  holds_ready := by rintro d f F m ⟨S, k, hS, -⟩; exact ⟨S, hS⟩
  opens_ready := by rintro src d r m ⟨S, hS, -⟩; exact ⟨S, hS⟩
  holds_usable := by
    intro d f F m h _
    refine ⟨holds_usable h, ?_⟩
    obtain ⟨S, k, -, rfl, -⟩ := h
    simp [stream]
  opens_open := by rintro src d F m ⟨S, -, -, h⟩; exact h F rfl
  std_iff := by
    rintro d f F m ⟨S, k, hS, rfl, -, h⟩ ho
    rw [h ho]
    constructor
    · intro hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨.read, ⟨S, hS⟩, rfl⟩
      · exact ⟨.write, ⟨S, hS⟩, rfl⟩
    · rintro ⟨e, -, he⟩
      simp only [stream, Ptr.mem.injEq, true_and] at he
      cases e <;> simp only [stdIndex] at he <;> omega
  std_load := by
    rintro d f m ⟨⟨S, hS⟩, rfl⟩
    refine ⟨?_, usable_stream hS _⟩
    cases d
    · show (loadPtr (globalAddr Globals.all stdVar "stdin") 8).run m = _
      rw [find_std fun g hg => (names g hg).1]
      exact loadPtr_owned hS.stdin
    · show (loadPtr (globalAddr Globals.all stdVar "stdout") 8).run m = _
      rw [find_std fun g hg => (names g hg).2]
      exact loadPtr_owned hS.stdout
  own_lt := by
    rintro m b i ⟨S, hS⟩ ⟨-, hb⟩
    have := lt_size hS.state
    omega
  own_globals := by
    rintro m b o - g hg h i ⟨hb, -⟩
    have he : env.glob g.name = globalAddr Globals.all stdVar g.name := rfl
    rw [he, globalAddr] at h
    cases hf : Globals.all.findIdx? (·.name == g.name) with
    | none => simpa using (List.findIdx?_eq_none_iff.mp hf) g hg
    | some j =>
      have := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      simp only [hf, Ptr.mem.injEq] at h
      unfold base at hb
      omega
  frame := by
    rintro m m' ⟨S, hS⟩ h
    exact ⟨⟨S, at_agree hS h⟩, rfl, quiet_agree h, fun d f hs => ⟨⟨S, at_agree hS h⟩, hs.2⟩⟩
  ferror := ferror
  fgetc := fgetc
  ungetc := ungetc
  fread := fread
  fwrite := fwrite
  fflush := fflush
  fclose := fclose
  fopen := fopen
  fdopen := fdopen
  strcat := strcat
  strcmp := strcmp
  ctypeB := ctypeB

/-! ## A memory to start from -/

/-- The state of the host `H`: its standard files, and the one that can be opened. -/
def hostState (H : Host) : State where
  next := H.opened
  streams := [(.read, { H.stdin with std := true }), (.write, { H.stdout with std := true })]

/-- The globals of libbz2 and then the C library's objects, for the host `H`. -/
def start (H : Host) : Mem :=
  globalMem Globals.all stdVar ++ #[owned (encodePtr (stream 0)), owned (encodePtr (stream 1)),
    owned (encodePtr (.mem (base + 3) 0)), table, stateObj (hostState H)]

theorem at_start (H : Host) : At (start H) (hostState H) := by
  have hz : (globalMem Globals.all stdVar).size = base := by simp [globalMem, base]
  have get (k : Nat) : (start H)[base + k]? = #[owned (encodePtr (stream 0)),
      owned (encodePtr (stream 1)), owned (encodePtr (.mem (base + 3) 0)), table,
      stateObj (hostState H)][k]? := by
    rw [start, Array.getElem?_append_right (by omega), hz, Nat.add_sub_cancel_left]
  exact ⟨get 0, get 1, get 2, get 3, get 4, Nat.le_refl 2⟩

/-- Every host of the oracle is met in some memory, whatever its files hold and whatever is
opened, unless the file to open is already closed. -/
theorem hostIs_start (H : Host) (h : ∀ F, H.opened = some F → F.closed = false) (src : Source)
    (d : Dir) : lib.HostIs H src d (start H) := by
  have hS := at_start H
  exact ⟨stream 0, stream 1, by simp [stream], ⟨⟨_, hS⟩, rfl⟩, ⟨⟨_, hS⟩, rfl⟩,
    ⟨_, 0, hS, rfl, rfl, fun _ => by simp⟩, ⟨_, 1, hS, rfl, rfl, fun _ => by simp⟩,
    ⟨_, hS, rfl, h⟩⟩

end Bzip2.Bridge.Stdio.Meets

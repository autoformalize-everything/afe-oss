import fn.bzopen_or_bzdopen.Memory

/-!
# `bzopen_or_bzdopen` up to the inner open (`bzlib.c:1420-1437`)

* `cat`: one call of `strcat` on `mode2`, which has room for it.
* `goes_mode`: after the loop, `mode2` is the string `"rb"` or `"wb"`, by the last `r` or `w`.
* `goes_open`: from the head of the loop to the test of `fp` (`bzlib.c:1437`), in step with
  `opening`, with what is open then (`Chosen`).
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape AgreeOn BytesAt Dir)
open Bzip2.Oracle.Stdio (File Mode parseMode emptyPath)

variable {E : Env} {L : Lib}

theorem step_refl {m : Mem} (h : L.Ready m) : L.Step .none m m where
  ready := h
  size_le := Nat.le_refl _
  keeps _ _ o ho _ := ⟨o, ho, .refl o, fun _ => rfl⟩
  own _ _ h := .inl h
  stack := .refl m
  std _ _ h := h

theorem quiet_refl (m : Mem) : L.Quiet m m := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem quiet_trans {m m' m'' : Mem} (h : L.Quiet m m') (h' : L.Quiet m' m'') : L.Quiet m m'' :=
  ⟨fun d f F hh => h'.holds d f F (h.holds d f F hh),
    fun s d r hh => h'.opens s d r (h.opens s d r hh)⟩

/-- A pointer to the start of a live object is a pointer into it. -/
theorem gep_start {m : Mem} {b : Nat} {x : Obj} (hx : m[b]? = some x) (hl : x.live = true) :
    (gep (.mem b 0) []).run m = .ok (.mem b 0, m) := by
  rw [run_gep hx hl (by simp [inbounds])]
  rfl

/-- The pointer `p` is to the C string `s`, in one of the first `n` objects of `m`. -/
def Points (L : Lib) (n : Nat) (m : Mem) (p : Ptr) (s : List (BitVec 8)) : Prop :=
  ∃ (b o : Nat) (x : Obj), p = .mem b (o : Int) ∧ b < n ∧ L.CStr m b o x s

/-- A literal is a C string of the caller's. -/
theorem Literal.points (hc : Callees E L) {m : Mem} (ready : L.Ready m) {g : Global}
    (hg : g ∈ Globals.all) {s : List (BitVec 8)} (nz : ∀ c ∈ s, c ≠ 0)
    (h : Literal E m g.name s) : Points L m.size m (E.glob g.name) s := by
  obtain ⟨b, o, x, hp, hx, hl, hs, hb⟩ := h
  exact ⟨b, o, x, hp, Stdio.lt_size hx,
    ⟨hx, hl, hs, fun i _ _ => hc.own_globals ready g hg hp i⟩, hb, nz⟩

/-- It is still there when the entry block has run. -/
theorem Points.entered (hc : Callees E L) {m m1 : Mem} (ready : L.Ready m) (h : Entered m m1)
    {p : Ptr} {s : List (BitVec 8)} (hs : Points L m.size m p s) : Points L m.size m1 p s := by
  obtain ⟨b, o, x, hp, lt, hx⟩ := hs
  obtain ⟨-, own, -⟩ := hc.frame ready (h.agree _)
  exact ⟨b, o, x, hp, lt, ⟨(h.old b lt).trans hx.buf.object_at, hx.buf.live, hx.buf.fits,
    fun i h1 h2 => by rw [own]; exact hx.buf.apart i h1 h2⟩, hx.bytes, hx.nonzero⟩

/-- What the calls so far have done to the memory `m1` that the entry block left: nothing to an
object of the caller's. `n` is the number of these. -/
structure Upto (L : Lib) (n : Nat) (m1 m' : Mem) : Prop where
  step : L.Step (fun b _ => n ≤ b) m1 m'
  quiet : L.Quiet m1 m'

theorem Upto.next {n : Nat} {m1 m2 m3 : Mem} (h : Upto L n m1 m2) {W : Region}
    (hW : ∀ b i, W b i → n ≤ b) (st : L.Step W m2 m3) (q : L.Quiet m2 m3) : Upto L n m1 m3 :=
  ⟨(h.step.trans st).mono fun b i c => c.elim id (hW b i), quiet_trans h.quiet q⟩

/-- A string of the caller's is still there. -/
theorem Upto.cstr {n : Nat} {m1 m' : Mem} (h : Upto L n m1 m') {b o : Nat} {x : Obj}
    {s : List (BitVec 8)} (hb : b < n) (hs : L.CStr m1 b o x s) : ∃ x', L.CStr m' b o x' s := by
  obtain ⟨x', h', -⟩ := cstr_step hs h.step fun i _ _ c => by omega
  exact ⟨x', h'⟩

/-- `mode2`, which holds the string `s`. -/
structure Mode2 (L : Lib) (m : Mem) (b : Nat) (s : List (BitVec 8)) : Prop where
  str : ∃ x, L.CStr m b 0 x s ∧ x.writable = true ∧ x.bytes.size = 10
  apart : ∀ i, ¬ L.Own m b i

theorem Mode2.step {m m' : Mem} {b : Nat} {s : List (BitVec 8)} (h : Mode2 L m b s)
    (st : L.Step .none m m') : Mode2 L m' b s := by
  obtain ⟨⟨x, hx, hw, hs⟩, ap⟩ := h
  obtain ⟨x', hx', sh⟩ := cstr_step hx st fun _ _ _ c => c
  exact ⟨⟨x', hx', sh.writable.trans hw, sh.size.trans hs⟩,
    fun i => st.apart (Stdio.lt_size hx.buf.object_at) (ap i)⟩

/-- `strcat(mode2, t)`. `mode2` has room for it. -/
theorem cat (hc : L.Strcat fun args => callExt E "strcat" args) {m : Mem} {b : Nat}
    {s t : List (BitVec 8)} (ready : L.Ready m) (h : Mode2 L m b s) {b₁ o₁ : Nat} {x₁ : Obj}
    (ht : L.CStr m b₁ o₁ x₁ t) (ne : b₁ ≠ b) (fit : s.length + t.length + 1 ≤ 10) :
    ∃ m', (callExt E "strcat" [.ptr (.mem b 0), .ptr (.mem b₁ (o₁ : Int))]).run m =
        .ok (.ptr (.mem b 0), m') ∧ Mode2 L m' b (s ++ t) ∧ L.Quiet m m' ∧
      L.Step (.range b (0 + s.length) (t.length + 1)) m m' := by
  obtain ⟨⟨x, hx, hw, hs⟩, ap⟩ := h
  have hb := hx.buf.object_at
  obtain ⟨m', x', run, hx', bytes, q, st⟩ := hc b 0 x s b₁ o₁ x₁ t m ready hx ht
    ⟨hb, hx.buf.live, by omega, fun i _ _ => ap i⟩ hw (fun e => absurd e ne)
  obtain ⟨y, hy, sh, -⟩ := st.keeps b 0 x hb (ap 0)
  rw [hx', Option.some.injEq] at hy
  subst hy
  have ap' : ∀ i, ¬ L.Own m' b i := fun i => st.apart (Stdio.lt_size hb) (ap i)
  refine ⟨m', by simpa using run, ⟨⟨x', ⟨⟨hx', sh.live.trans hx.buf.live, ?_,
    fun i _ _ => ap' i⟩, fun i hi => ?_, fun c hc => ?_⟩, sh.writable.trans hw,
    sh.size.trans hs⟩, ap'⟩, q, st⟩
  · rw [sh.size, List.length_append]; omega
  · by_cases lt : i < s.length
    · obtain ⟨y, hy, -, e⟩ := st.keeps b (0 + i) x hb (ap _)
      rw [hx', Option.some.injEq] at hy
      subst hy
      rw [e fun w => by have : 0 + s.length ≤ 0 + i := w.2.1; omega, hx.bytes i (by simp; omega)]
      simp only [List.append_assoc, List.getElem_append_left lt]
    · have hi' : i - s.length < (t ++ [0]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
        omega
      have e := bytes (i - s.length) hi'
      rw [show 0 + s.length + (i - s.length) = 0 + i by omega] at e
      have e' : (s ++ t ++ [0])[i] = (t ++ [0])[i - s.length] := by
        simp only [List.append_assoc]
        exact List.getElem_append_right (by omega)
      rw [e, e']
  · rcases List.mem_append.mp hc with c | c
    · exact hx.nonzero _ c
    · exact ht.nonzero _ c

theorem flag_ne (b : Bool) : (flag b != 0) = b := by cases b <;> rfl

theorem flag_mode (a : Args) (n : Nat) : scanned a n a.parsed =
    .bb46 a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0) (.mem (n + 1) 0)
      (.mem (n + 2) 0) (Bits.ofBitVec (flag a.parsed.writing))
      (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
      (Bits.ofBitVec (flag a.parsed.small)) := rfl

/-- **`bzlib.c:1420-1421`**: the two calls of `strcat` make `mode2` the string `"rb"` or `"wb"`,
in the 10 bytes it has. Then the test of `open_mode`. -/
theorem goes_mode (hc : Callees E L) (a : Args) {n : Nat} {m1 m2 : Mem} (U : Upto L n m1 m2)
    (h2 : Mode2 L m2 (n + 2) [])
    (w : Points L n m1 (E.glob "bzlib.c:.str.6") [119])
    (r : Points L n m1 (E.glob "bzlib.c:.str.7") [114])
    (c : Points L n m1 (E.glob "bzlib.c:.str.8") [98]) :
    ∃ m3, Goes E 1 (scanned a n a.parsed) m2
        (if a.openMode = 0 then
          .bb55 a.pathPtr (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0)
            (Bits.ofBitVec (flag a.parsed.writing))
            (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
            (Bits.ofBitVec (flag a.parsed.small))
        else .bb72 (Bits.ofBitVec a.fd) (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0)
            (Bits.ofBitVec (flag a.parsed.writing))
            (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
            (Bits.ofBitVec (flag a.parsed.small))) m3 ∧
      (∀ k : M Ptr, (do
          let _ ← callExt E "strcat" [.ptr (.mem (n + 2) 0), .ptr (letter E a.parsed.writing)]
          let _ ← callExt E "strcat" [.ptr (.mem (n + 2) 0), .ptr (E.glob "bzlib.c:.str.8")]
          k).run m2 = k.run m3) ∧
      Mode2 L m3 (n + 2) a.dir.mode ∧ Upto L n m1 m3 := by
  obtain ⟨b, o, hp, lt, x, hs⟩ : ∃ b o : Nat, letter E a.parsed.writing = .mem b (o : Int) ∧ b < n ∧
      ∃ x, L.CStr m2 b o x [if a.parsed.writing then 119 else 114] := by
    unfold letter
    cases a.parsed.writing
    · obtain ⟨b, o, x, hp, lt, hs⟩ := r
      exact ⟨b, o, hp, lt, U.cstr lt hs⟩
    · obtain ⟨b, o, x, hp, lt, hs⟩ := w
      exact ⟨b, o, hp, lt, U.cstr lt hs⟩
  have hw : ∀ i j b k, Region.range (n + 2) i j b k → n ≤ b := fun i j b k h => by
    have := h.1; omega
  obtain ⟨m', run1, h1, q1, s1⟩ := cat hc.strcat U.step.ready h2 hs (by omega) (by simp)
  have U1 := U.next (hw _ _) s1 q1
  obtain ⟨b', o', x', hp', lt', hs'⟩ := c
  obtain ⟨x', hs'⟩ := U1.cstr lt' hs'
  obtain ⟨m3, run2, h3, q2, s2⟩ := cat hc.strcat s1.ready h1 hs' (by omega) (by simp)
  have U2 := U1.next (hw _ _) s2 q2
  obtain ⟨⟨y2, hy2, -⟩, -⟩ := h2
  obtain ⟨⟨y3, hy3, -⟩, -⟩ := h1
  have g2 := gep_start hy2.buf.object_at hy2.buf.live
  have g3 := gep_start hy3.buf.object_at hy3.buf.live
  refine ⟨m3, Goes.one ?_, fun k => ?_, ?_, U2⟩
  · have sel : (if a.parsed.writing then E.glob "bzlib.c:.str.6" else E.glob "bzlib.c:.str.7") =
        letter E a.parsed.writing := rfl
    simp only [flag_mode, step, bb46, run_bind, g2, g3, bits_simp, flag_ne, run_select_ptr, sel,
      hp, hp', run1, run2, Val.run_asPtr, Bits.run_branch]
    by_cases z : a.openMode = 0
    · simp only [z, beq_self_eq_true, ↓reduceIte, run_pure]
    · simp only [beq_eq_false_iff_ne.mpr z, z, Bool.false_eq_true, ↓reduceIte, run_pure]
  · rw [hp, hp', run_bind, run1]
    dsimp only
    rw [run_bind, run2]
  · have e : a.dir.mode = ([] ++ [if a.parsed.writing then 119 else 114]) ++ [98] := by
      unfold Args.dir
      cases a.parsed.writing <;> rfl
    rw [e]
    exact h3

/-! ## The stream -/

/-- `stdin` and `stdout`, which `bzlib.c:1425` reads both. -/
theorem goes_std (hc : Callees E L) (a : Args) {m : Mem} {i o : Ptr} (hi : L.Std .read i m)
    (ho : L.Std .write o m) {f : Ptr} (hf : L.Std a.dir f m) (p q : Ptr) (x y : Bits 32) :
    Goes E 1 (.bb60 p q (Bits.ofBitVec (flag a.parsed.writing)) x y) m
        (.bb75 f p q (Bits.ofBitVec (flag a.parsed.writing)) x y) m ∧
      (loadPtr (E.glob a.dir.stdName) 8).run m = .ok (f, m) := by
  have li := (hc.std_load hi).1
  have lo := (hc.std_load ho).1
  have lf := (hc.std_load hf).1
  refine ⟨Goes.one ?_, lf⟩
  have e : f = if a.parsed.writing then o else i := by
    unfold Args.dir at lf
    revert lf
    cases a.parsed.writing <;> intro lf
    · exact (congrArg Prod.fst (Except.ok.inj (lf.symm.trans li)))
    · exact (congrArg Prod.fst (Except.ok.inj (lf.symm.trans lo)))
  simp only [Dir.stdName] at li lo
  simp only [step, bb60, run_bind, li, lo, bits_simp, flag_ne, run_select_ptr, run_pure, e]

/-- What is open when `fp` is tested (`bzlib.c:1437`), for the memory `m` before the call. -/
structure Chosen (L : Lib) (a : Args) (m m1 : Mem) (f : Ptr) (m' : Mem) : Prop where
  step : L.Step (fun b _ => m.size ≤ b) m1 m'
  none : a.file = none → f = .null ∧ ∀ d g G, L.Holds d g G m → L.Holds d g G m'
  some : ∀ F, a.file = some F → L.Holds a.dir f F m' ∧ F.closed = false ∧ F.std = a.std ∧
    L.Others f m m' ∧
    if a.std then L.Std a.dir f m
    else ∀ d g G, L.Holds d g G m → G.closed = false → g ≠ f

/-- **`bzlib.c:1405-1421`**: from the head of the loop to the test of `open_mode`. Then `mode2`
is `"rb"` or `"wb"`, with its 0 in the 10 bytes it has. -/
theorem goes_building (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat}
    {m : Mem} {a : Args} {s : List (BitVec 8)} (hs : a.mode = some s)
    (pre : Pre E L ok place m a) {m1 : Mem} (en : Entered m m1) :
    ∃ m3, Goes E (5 * s.length + 2) (head a m.size {} a.modePtr) m1
        (if a.openMode = 0 then
          .bb55 a.pathPtr (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
            (Bits.ofBitVec (flag a.parsed.writing))
            (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
            (Bits.ofBitVec (flag a.parsed.small))
        else .bb72 (Bits.ofBitVec a.fd) (.mem m.size 0) (.mem (m.size + 1) 0)
            (.mem (m.size + 2) 0) (Bits.ofBitVec (flag a.parsed.writing))
            (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
            (Bits.ofBitVec (flag a.parsed.small))) m3 ∧
      (∀ k : M Ptr, (do
        scan E s
        let _ ← callExt E "strcat" [.ptr (.mem (m.size + 2) 0), .ptr (letter E a.parsed.writing)]
        let _ ← callExt E "strcat" [.ptr (.mem (m.size + 2) 0), .ptr (E.glob "bzlib.c:.str.8")]
        k).run m1 = k.run m3) ∧
      Mode2 L m3 (m.size + 2) a.dir.mode ∧ Upto L m.size m1 m3 := by
  have mn : a.mode ≠ none := by rw [hs]; exact Option.some_ne_none _
  have fr := hc.frame pre.ready (en.agree _)
  obtain ⟨ready1, own1, holds1, std1⟩ := fr
  have lit {g : Global} (hg : g ∈ Globals.all) {t : List (BitVec 8)} (nz : ∀ c ∈ t, c ≠ 0)
      (h : Literal E m g.name t) : Points L m.size m1 (E.glob g.name) t :=
    (h.points hc pre.ready hg nz).entered hc pre.ready en
  have lw := lit (g := Globals.bzlib__str_6) (by simp [Globals.all]) (by decide) (pre.w mn)
  have lr := lit (g := Globals.bzlib__str_7) (by simp [Globals.all]) (by decide) (pre.r mn)
  have lb := lit (g := Globals.bzlib__str_8) (by simp [Globals.all]) (by decide) (pre.b mn)
  -- The loop.
  have hmode := pre.mode
  rw [hs] at hmode
  obtain ⟨b, o, x, hp, hx⟩ := hmode
  have parsed : s.foldl modeStep {} = a.parsed := by
    unfold Args.parsed
    rw [hs, Option.getD_some, parseMode_text hx.nonzero]
  obtain ⟨b', o', x', hp', lt', hx'⟩ :=
    Points.entered hc pre.ready en ⟨b, o, x, rfl, Stdio.lt_size hx.buf.object_at, hx⟩
  obtain ⟨m2, g2, s2, q2, st2⟩ := goes_loop hc.ctypeB a m.size s {} ready1 hx'
  rw [← hp', ← hp, parsed] at g2
  have U2 : Upto L m.size m1 m2 := ⟨st2.mono fun _ _ c => c.elim, q2⟩
  have mode2 : Mode2 L m1 (m.size + 2) [] := by
    obtain ⟨y, hy, hl, hw, -, size, zero⟩ := en.mode2
    have ap : ∀ i, ¬ L.Own m1 (m.size + 2) i := fun i c => by
      rw [own1] at c
      have := hc.own_lt pre.ready c
      omega
    refine ⟨⟨y, ⟨⟨hy, hl, by rw [size]; decide, fun i _ _ => ap i⟩, fun i hi => ?_,
      fun c hc => absurd hc List.not_mem_nil⟩, hw, size⟩, ap⟩
    have : i = 0 := by simpa using hi
    subst this
    exact zero 0 (by decide)
  obtain ⟨m3, g3, s3, h3, U3⟩ := goes_mode hc a U2 (mode2.step st2) lw lr lb
  exact ⟨m3, g2.trans g3, fun k => by rw [run_bind, s2]; exact s3 k, h3, U3⟩

/-- From the head of the loop to the test of `fp`. -/
theorem goes_open (hc : Callees E L) {ok : Mem → Nat → Bool} {place : Mem → Nat → Nat} {m : Mem}
    {a : Args} {s : List (BitVec 8)} (hs : a.mode = some s) (pre : Pre E L ok place m a)
    {m1 : Mem} (en : Entered m m1) :
    ∃ f m', Goes E (5 * s.length + 5) (head a m.size {} a.modePtr) m1
        (.bb75 f (.mem m.size 0) (.mem (m.size + 1) 0) (Bits.ofBitVec (flag a.parsed.writing))
          (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
          (Bits.ofBitVec (flag a.parsed.small))) m' ∧
      (do scan E s
          let _ ← callExt E "strcat" [.ptr (.mem (m.size + 2) 0), .ptr (letter E a.parsed.writing)]
          let _ ← callExt E "strcat" [.ptr (.mem (m.size + 2) 0), .ptr (E.glob "bzlib.c:.str.8")]
          choosing E a (.mem (m.size + 2) 0)).run m1 = .ok (f, m') ∧
      Chosen L a m m1 f m' := by
  have mn : a.mode ≠ none := by rw [hs]; exact Option.some_ne_none _
  obtain ⟨ready1, own1, holds1, std1⟩ := hc.frame pre.ready (en.agree _)
  have opens1 := hc.frame_opens pre.ready (en.agree _) (fun b x => en.stack b x)
  have le := (Literal.points (g := Globals.bzlib__str_9) hc pre.ready (by simp [Globals.all])
    (by simp) (pre.empty mn)).entered hc pre.ready en
  obtain ⟨m3, g, run3, h3, U3⟩ := goes_building hc hs pre en
  obtain ⟨⟨y, hy, -⟩, -⟩ := h3
  have gy := gep_start hy.buf.object_at hy.buf.live
  have hy' : L.CStr m3 (m.size + 2) 0 y a.dir.mode := hy
  -- What the answer of `fopen` or `fdopen` says.
  have opened {m3 : Mem} (U3 : Upto L m.size m1 m3) {f : Ptr} {m' : Mem} (ns : a.std = false)
      (op : L.Opened a.dir f m3 m' a.host.opened) (st : L.Step .none m3 m') :
      Chosen L a m m1 f m' := by
    have file : a.file = a.host.opened.map ({ · with std := false }) := by
      unfold Args.file
      rw [ns, ite_eq_right Bool.false_ne_true]
    refine ⟨(U3.step.trans st).mono fun _ _ c => c.elim id False.elim, fun e => ?_,
      fun F e => ?_⟩
    · rw [file, Option.map_eq_none_iff] at e
      rw [e] at op
      exact ⟨op.1, fun d g G h => op.2 d g G (U3.quiet.holds _ _ _ (holds1 _ _ _ h))⟩
    · rw [file, Option.map_eq_some_iff] at e
      obtain ⟨F0, e0, rfl⟩ := e
      rw [e0] at op
      have o0 := pre.opens mn ns
      rw [e0] at o0
      refine ⟨op.1, show F0.closed = false from hc.opens_open o0, ns.symm,
        fun d g G ne h => op.2.1 d g G ne (U3.quiet.holds _ _ _ (holds1 _ _ _ h)), ?_⟩
      rw [ns, ite_eq_right Bool.false_ne_true]
      exact fun d g G h => op.2.2 d g G (U3.quiet.holds _ _ _ (holds1 _ _ _ h))
  -- And `stdin` or `stdout`.
  have standard (hstd : a.std = true) {m' : Mem} (U : Upto L m.size m1 m') (p q : Ptr)
      (x y : Bits 32) : ∃ f, Goes E 1
          (.bb60 p q (Bits.ofBitVec (flag a.parsed.writing)) x y) m'
          (.bb75 f p q (Bits.ofBitVec (flag a.parsed.writing)) x y) m' ∧
        (loadPtr (E.glob a.dir.stdName) 8).run m' = .ok (f, m') ∧ Chosen L a m m1 f m' := by
    obtain ⟨⟨i, hi⟩, w, hw⟩ := pre.std mn
    have file : a.file = some
        { (if a.parsed.writing then a.host.stdout else a.host.stdin) with std := true } := by
      unfold Args.file
      rw [hstd, ite_eq_left rfl]
    obtain ⟨open_, f, hf, hold⟩ := pre.stream mn hstd _ file
    have go {d : Dir} {f : Ptr} (h : L.Std d f m) := U.step.std _ _ (std1 _ _ h)
    obtain ⟨g, r⟩ := goes_std hc a (go hi) (go hw) (go hf) p q x y
    refine ⟨f, g, r, U.step, fun e => ?_, fun F e => ?_⟩
    · rw [file] at e; cases e
    · rw [file] at e; cases e
      refine ⟨U.quiet.holds _ _ _ (holds1 _ _ _ hold), open_, hstd.symm,
        fun d g G _ h => U.quiet.holds _ _ _ (holds1 _ _ _ h), ?_⟩
      rw [hstd, ite_eq_left rfl]
      exact hf
  by_cases z : a.openMode = 0
  · have hpath := pre.path mn z
    rw [ite_eq_left z] at g
    have test : a.std = decide (a.path = none ∨ a.path = some []) := by
      unfold Args.std
      rw [z, emptyPath_text]
      · rfl
      · intro t e
        rw [e] at hpath
        obtain ⟨_, _, _, _, h⟩ := hpath
        exact h.nonzero
    cases pa : a.path with
    | none =>
      rw [pa] at hpath test
      have np : a.pathPtr = .null := hpath
      obtain ⟨f, g4, r4, ch⟩ := standard (by simpa using test) U3 (.mem m.size 0)
        (.mem (m.size + 1) 0) (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
        (Bits.ofBitVec (flag a.parsed.small))
      refine ⟨f, m3, ((g.trans (n' := 1) (Goes.one (m' := m3) ?_)).trans g4).mono (by omega), ?_,
        ch⟩
      · simp only [step, bb55, run_bind, np,
          run_ptrEq (show Usable m3 .null from trivial) (show Usable m3 .null from trivial),
          beq_self_eq_true, Bits.run_branch, ↓reduceIte, run_pure]
      · rw [run3]
        simp only [choosing, z, ↓reduceIte, pa, r4]
    | some name =>
      rw [pa] at hpath test
      obtain ⟨bp, op, xp, pp, hxp⟩ := hpath
      obtain ⟨b1, o1, x1, e1, lt1, hx1⟩ := Points.entered hc pre.ready en
        ⟨bp, op, xp, rfl, Stdio.lt_size hxp.buf.object_at, hxp⟩
      rw [e1] at pp
      obtain ⟨x3, hx3⟩ := U3.cstr lt1 hx1
      obtain ⟨b2, o2, x2, e2, lt2, hx2⟩ := le
      obtain ⟨x2, hx2⟩ := U3.cstr lt2 hx2
      obtain ⟨r, m4, run4, eq4, q4, st4⟩ := hc.strcmp b1 o1 x3 name b2 o2 x2 [] m3 U3.step.ready
        hx3 hx2
      have U4 := U3.next (fun _ _ c => c.elim) st4 q4
      have e2 : E.glob "bzlib.c:.str.9" = .mem b2 (o2 : Int) := e2
      have g5 := g.trans (n' := 1) (Goes.one (l' := .bb57 a.pathPtr (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (Bits.ofBitVec (flag a.parsed.writing))
          (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
          (Bits.ofBitVec (flag a.parsed.small))) (m' := m3) (by
        have us : Usable m3 (.mem b1 (o1 : Int)) := ⟨x3, hx3.buf.object_at, hx3.buf.live⟩
        have ne : ((Ptr.mem b1 (o1 : Int)) == .null) = false := by
          rw [beq_eq_false_iff_ne]; exact Ptr.noConfusion
        simp only [step, bb55, run_bind, pp, run_ptrEq us (show Usable m3 .null from trivial),
          ne, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]))
      by_cases hn : name = []
      · have r0 : r = 0 := eq4.mpr hn
        obtain ⟨f, g6, r6, ch⟩ := standard (by rw [test]; simp [hn]) U4 (.mem m.size 0)
          (.mem (m.size + 1) 0) (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
          (Bits.ofBitVec (flag a.parsed.small))
        refine ⟨f, m4, ((g5.trans (n' := 1) (Goes.one (m' := m4) ?_)).trans g6).mono (by omega),
          ?_, ch⟩
        · simp only [step, bb57, run_bind, pp, e2, run4, Val.run_asInt, bits_simp, r0,
            beq_self_eq_true, Bits.run_branch, ↓reduceIte, run_pure]
        · rw [run3]
          simp only [choosing, z, ↓reduceIte, pa, hn, run_bind, pp, e2, run4, r6]
      · have r0 : r ≠ 0 := fun c => hn (eq4.mp c)
        have ns : a.std = false := by rw [test]; simp [hn]
        have op := pre.opens mn ns
        have so : a.source = .path name := by
          unfold Args.source
          rw [ite_eq_left z, pa]; rfl
        rw [so] at op
        obtain ⟨xp4, hp4⟩ := U4.cstr lt1 hx1
        obtain ⟨y4, hy4, -⟩ := cstr_step hy' st4 fun _ _ _ c => c
        have gy4 := gep_start hy4.buf.object_at hy4.buf.live
        obtain ⟨f, m5, run5, op5, st5⟩ := hc.fopen b1 o1 xp4 name (m.size + 2) 0 y4 a.dir
          a.host.opened m4 hp4 hy4 (U4.quiet.opens _ _ _ (opens1 _ _ _ op))
        refine ⟨f, m5, ((g5.trans (n' := 1) (Goes.one (m' := m4) (l' := .bb68 a.pathPtr
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
          (Bits.ofBitVec (flag a.parsed.writing))
          (Bits.ofBitVec (BitVec.ofNat 32 a.parsed.blockSize100k))
          (Bits.ofBitVec (flag a.parsed.small))) ?_)).trans (n' := 1) (Goes.one ?_)).mono
            (by omega), ?_, opened U4 ns op5 st5⟩
        · simp only [step, bb57, run_bind, pp, e2, run4, Val.run_asInt, bits_simp,
            beq_eq_false_iff_ne.mpr r0, Bool.false_eq_true, Bits.run_branch, ↓reduceIte, run_pure]
        · simp only [step, bb68, run_bind, gy4, pp, Int.natCast_zero] at run5 ⊢
          simp only [run5, Val.run_asPtr, run_pure]
        · rw [run3]
          simp only [Int.natCast_zero] at run5
          simp only [choosing, z, ↓reduceIte, pa, hn, run_bind, pp, e2, run4, run5, Val.run_asPtr]
  · rw [ite_eq_right z] at g
    have ns : a.std = false := by
      unfold Args.std
      rw [beq_eq_false_iff_ne.mpr z, Bool.false_and]
    have op := pre.opens mn ns
    have so : a.source = .fd a.fd := by
      unfold Args.source
      rw [ite_eq_right z]
    rw [so] at op
    obtain ⟨f, m5, run5, op5, st5⟩ := hc.fdopen a.fd (m.size + 2) 0 y a.dir a.host.opened m3 hy'
      (U3.quiet.opens _ _ _ (opens1 _ _ _ op))
    simp only [Int.natCast_zero] at run5
    refine ⟨f, m5, (g.trans (n' := 1) (Goes.one ?_)).mono (by omega), ?_, opened U3 ns op5 st5⟩
    · simp only [step, bb72, run_bind, gy, run5, Val.run_asPtr, run_pure]
    · rw [run3]
      simp only [choosing, z, ↓reduceIte, run_bind, run5, Val.run_asPtr]

end Bzip2.Bridge.Fn.bzopen_or_bzdopen

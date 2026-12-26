import fn.BZ2_bzDecompress.PassParser
import fn.unRLE_obuf_to_output_FAST.Spec
import fn.unRLE_obuf_to_output_SMALL.Spec

/-!
# `BZ2_bzDecompress`: the output call

* `output_call`: in the output stage, the call of `unRLE_obuf_to_output_SMALL` or `_FAST`
  (`bzlib.c:820-822`, through their `Spec`s) returns whether the Oracle finds the block corrupt,
  and leaves the memory holding the Oracle's state after `Output.run`, with the bytes it reports
  in the buffer and `next_out`, `avail_out`, `total_out` advanced.
* `output_run`: from the loop's first block `bb15`, that call and its three outcomes
  (`bzlib.c:819-840`): corrupt and the CRC mismatch return `BZ_DATA_ERROR`, more to write
  returns `BZ_OK`, and a finished block with the right CRC reaches `bb92` (`bzlib.c:841`) in the
  parsing stage.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Frame GrowingFrame Preserves
  Bytes Disj cap idx boolByte enc32_length encodePtr_length run_load32 run_load8 run_gep1
  Related)

/-- `next_out` after `n` bytes, from `nextOut` at byte `oo` of `ob`. -/
def advance (nextOut : Ptr) (ob oo n : Nat) : Ptr :=
  if n = 0 then nextOut else .mem ob ((oo + n : Nat) : Int)

/-- The bytes of an output, as they are in memory. -/
def bytesOf (out : ByteArray) : List Byte := out.data.toList.map fun x => .val x.toBitVec

@[simp] theorem bytesOf_length (out : ByteArray) : (bytesOf out).length = out.size := by
  simp only [bytesOf, List.length_map, Array.length_toList]
  rfl

/-- What the caller sees of a call of an output function, for the run `r` of the Oracle's
`Output.run` with room `A`: `next_out`, `avail_out`, `total_out` and the reported bytes. -/
structure Written (L : Layout) (nextOut : Ptr) (ob oo A : Nat) (r : Output.Result) (m m' : Mem) :
    Prop where
  room : r.bytes.size + r.avail = A
  next : At m' L.sb (L.s + 24) (encodePtr (advance nextOut ob oo r.bytes.size))
  avail : At m' L.sb (L.s + 32) (encode 32 (BitVec.ofNat 32 r.avail))
  total : ∀ lo hi : BitVec 32, At m L.sb (L.s + 36) (encode 32 lo) →
    At m L.sb (L.s + 40) (encode 32 hi) →
    At m' L.sb (L.s + 36) (encode 32 (lo + BitVec.ofNat 32 r.bytes.size)) ∧
    At m' L.sb (L.s + 40)
      (encode 32 (hi + BitVec.ofNat 32 ((lo.toNat + r.bytes.size) / 2 ^ 32)))
  bytes : r.bytes.size ≠ 0 → At m' ob oo (bytesOf r.bytes)

/-! ## The two modes -/

section fast
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

theorem written_fast {glob : String → Ptr} {m : Mem} {U : Lay} {o : Output.State} {A : Nat}
    {lo hi : BitVec 32} (h : Hyps glob m U o A lo hi) (fits : Fits o A) {L : Layout}
    {nextOut : Ptr} {ob oo : Nat} (sb : U.sb = L.db) (so : U.so = L.d) (zb : U.zb = L.sb)
    (zo : U.zo = L.s) (next : U.nextOut = nextOut) (buf : 0 < A → U.ob = ob ∧ U.oo = oo)
    (total : ∀ lo' hi' : BitVec 32, At m L.sb (L.s + 36) (encode 32 lo') →
      At m L.sb (L.s + 40) (encode 32 hi') → lo' = lo ∧ hi' = hi) :
    Frame (OutWrites L ob oo A) m (unRLE_obuf_to_output_FAST.after m U o A lo hi) ∧
    Written L nextOut ob oo A (Bzip2.Oracle.Stream.Decompress.Output.run false o A) m
      (unRLE_obuf_to_output_FAST.after m U o A lo hi) := by
  have lay := h.lay
  set r := Bzip2.Oracle.Stream.Decompress.Output.run false o A with hr
  set d := dS r.state with hd
  set z := zOut U lo hi r.bytes.size r.avail with hz
  set out := (unRLE_obuf_to_output_FAST.written o A).data.toList with hout
  have em : unRLE_obuf_to_output_FAST.after m U o A lo hi =
      cur m U (dsOf o.randomised d) (zsF z) out := rfl
  have room : r.bytes.size + r.avail = A := fits.2
  have fz : ∀ k v, (k, v) ∈ zsF z → 24 ≤ k → k + v.length ≤ 44 →
      At (unRLE_obuf_to_output_FAST.after m U o A lo hi) L.sb (L.s + k) v := fun k v hm h1 h2 => by
    rw [em, ← zb, ← zo]
    exact fast_field_z lay (zsF_disj z) hm h1 h2
  have big : r.bytes.size ≠ 0 → 0 < A := fun c => by omega
  refine
    ⟨?_, { room := room, next := ?_, avail := ?_, total := fun lo' hi' h1 h2 => ?_,
           bytes := fun c => ?_ }⟩
  · rw [em]
    refine fast_frame lay (fun f hf k h1 h2 => Or.inl ?_) (fun b k ⟨e, h1, h2⟩ => ?_)
      (fun b k ⟨e, h1, h2⟩ => ?_)
    · have h1 : L.d + f.1 ≤ k := so ▸ h1
      have h2 : k < L.d + f.1 + f.2.length := so ▸ h2
      rw [sb]
      unfold OutBytes Bytes
      cases hrnd : o.randomised <;> rw [hrnd] at hf <;>
        simp only [dsOf, fastDs, randDs, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hf <;>
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at h1 h2 <;> (try rw [enc32_length] at h2) <;>
        (try rw [List.length_singleton] at h2) <;> omega
    · have e : b = L.sb := e.trans zb
      have h1 : L.s + 24 ≤ k := zo ▸ h1
      have h2 : k < L.s + 44 := zo ▸ h2
      subst e
      by_cases c : k < L.s + 36
      · exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, by omega, by omega⟩))))))
    · have lim := h.room
      have pos : 0 < A := by omega
      obtain ⟨eb, eo⟩ := buf pos
      refine Or.inr (Or.inr ⟨e.trans eb, by omega, by omega⟩)
  · have f := fz 24 (encodePtr z.next) (by simp [zsF]) (by omega) (by simp [])
    have e : z.next = advance nextOut ob oo r.bytes.size := by
      show np U r.bytes.size = _
      unfold np advance
      split
      · exact next
      · rename_i c
        obtain ⟨eb, eo⟩ := buf (big c)
        rw [eb, eo]
    rwa [e] at f
  · exact fz 32 _ (by simp [zsF, hz, zOut]) (by omega) (by simp)
  · obtain ⟨rfl, rfl⟩ := total lo' hi' h1 h2
    exact ⟨fz 36 _ (by simp [zsF, hz, zOut]) (by omega) (by simp),
      fz 40 _ (by simp [zsF, hz, zOut]) (by omega) (by simp)⟩
  · have pos := big c
    obtain ⟨eb, eo⟩ := buf pos
    have same : unRLE_obuf_to_output_FAST.written o A = r.bytes := by
      unfold unRLE_obuf_to_output_FAST.written
      split
      · rename_i bad
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at bad
        obtain ⟨rnd, corrupt⟩ := bad
        refine absurd ?_ c
        have run : r = Bzip2.Oracle.Stream.Decompress.Output.run false o A := hr
        unfold Bzip2.Oracle.Stream.Decompress.Output.run at run corrupt
        simp only [rnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at run corrupt
        split at run
        · rw [run]
          rfl
        · rename_i no
          rw [apply_ite Bzip2.Oracle.Stream.Decompress.Output.Result.corrupt] at corrupt
          simp only [no] at corrupt
          exact absurd corrupt (by simp)
      · rfl
    have lim := h.room
    have limit : U.oo < U.limit := by omega
    obtain ⟨x, hx, hb⟩ := after_output h pos fits
    rw [same, eo] at hb
    rw [eb] at hx
    have size : oo + r.bytes.size ≤ x.bytes.size := by
      have h1 := h.lay.b_obj limit
      have h2 := h.lay.b_size limit
      rw [eb] at h1
      have old : (unRLE_obuf_to_output_FAST.after m U o A lo hi)[ob]? = some
          { U.obuf with
            bytes := curBytes U (dsOf o.randomised d) (zsF z) out ob U.obuf.bytes } := by
        rw [em]
        exact cur_obj h1 _ _ _ _
      rw [old, Option.some.injEq] at hx
      rw [← hx]
      show _ ≤ (curBytes _ _ _ _ _ _).size
      unfold curBytes
      rw [Array.size_mapIdx]
      omega
    have e : bytesOf r.bytes = outBytes r.bytes.data.toList := rfl
    rw [e]
    exact at_of_readBytes hx size hb

end fast

section small
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

theorem written_small {glob : String → Ptr} {m : Mem} {U : Lay} {o : Output.State} {A : Nat}
    {lo hi : BitVec 32} (h : Hyps glob m U o A lo hi) (fits : Fits o A) {L : Layout}
    {nextOut : Ptr} {ob oo : Nat} (sb : U.sb = L.db) (so : U.so = L.d) (zb : U.zb = L.sb)
    (zo : U.zo = L.s) (next : U.nextOut = nextOut) (buf : 0 < A → U.ob = ob ∧ U.oo = oo)
    (total : ∀ lo' hi' : BitVec 32, At m L.sb (L.s + 36) (encode 32 lo') →
      At m L.sb (L.s + 40) (encode 32 hi') → lo' = lo ∧ hi' = hi) :
    Frame (OutWrites L ob oo A) m (unRLE_obuf_to_output_SMALL.after m U o A lo hi) ∧
    Written L nextOut ob oo A (Bzip2.Oracle.Stream.Decompress.Output.run true o A) m
      (unRLE_obuf_to_output_SMALL.after m U o A lo hi) := by
  have lay := h.lay
  set r := Bzip2.Oracle.Stream.Decompress.Output.run true o A with hr
  set d := dS r.state with hd
  set z := zOut U lo hi r.bytes.size r.avail with hz
  set out := r.bytes.data.toList with hout
  have em : unRLE_obuf_to_output_SMALL.after m U o A lo hi =
      cur m U (dsOf o.randomised d) (zsF z) out := rfl
  have room : r.bytes.size + r.avail = A := fits
  have fz : ∀ k v, (k, v) ∈ zsF z → 24 ≤ k → k + v.length ≤ 44 →
      At (unRLE_obuf_to_output_SMALL.after m U o A lo hi) L.sb (L.s + k) v := fun k v hm h1 h2 => by
    rw [em, ← zb, ← zo]
    exact small_field_z lay (zsF_disj z) hm h1 h2
  have big : r.bytes.size ≠ 0 → 0 < A := fun c => by omega
  refine
    ⟨?_, { room := room, next := ?_, avail := ?_, total := fun lo' hi' h1 h2 => ?_,
           bytes := fun c => ?_ }⟩
  · rw [em]
    refine small_frame lay (fun f hf k h1 h2 => Or.inl ?_) (fun b k ⟨e, h1, h2⟩ => ?_)
      (fun b k ⟨e, h1, h2⟩ => ?_)
    · have h1 : L.d + f.1 ≤ k := so ▸ h1
      have h2 : k < L.d + f.1 + f.2.length := so ▸ h2
      rw [sb]
      unfold OutBytes Bytes
      cases hrnd : o.randomised <;> rw [hrnd] at hf <;>
        simp only [dsOf, fastDs, randDs, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hf <;>
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at h1 h2 <;> (try rw [enc32_length] at h2) <;>
        (try rw [List.length_singleton] at h2) <;> omega
    · have e : b = L.sb := e.trans zb
      have h1 : L.s + 24 ≤ k := zo ▸ h1
      have h2 : k < L.s + 44 := zo ▸ h2
      subst e
      by_cases c : k < L.s + 36
      · exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, by omega, by omega⟩))))))
    · have lim := h.room
      have pos : 0 < A := by omega
      obtain ⟨eb, eo⟩ := buf pos
      refine Or.inr (Or.inr ⟨e.trans eb, by omega, by omega⟩)
  · have f := fz 24 (encodePtr z.next) (by simp [zsF]) (by omega) (by simp [])
    have e : z.next = advance nextOut ob oo r.bytes.size := by
      show np U r.bytes.size = _
      unfold np advance
      split
      · exact next
      · rename_i c
        obtain ⟨eb, eo⟩ := buf (big c)
        rw [eb, eo]
    rwa [e] at f
  · exact fz 32 _ (by simp [zsF, hz, zOut]) (by omega) (by simp)
  · obtain ⟨rfl, rfl⟩ := total lo' hi' h1 h2
    exact ⟨fz 36 _ (by simp [zsF, hz, zOut]) (by omega) (by simp),
      fz 40 _ (by simp [zsF, hz, zOut]) (by omega) (by simp)⟩
  · have pos := big c
    obtain ⟨eb, eo⟩ := buf pos
    have lim := h.room
    have limit : U.oo < U.limit := by omega
    have obj := h.lay.b_obj limit
    have size := h.lay.b_size limit
    have len : (outBytes out).length = r.bytes.size := by
      rw [outBytes_length, hout, Array.length_toList]
      rfl
    have new := cur_obj obj U (dsOf o.randomised d) (zsF z) out
    rw [← em, eb] at new
    have e : bytesOf r.bytes = outBytes out := rfl
    have fin : oo + r.bytes.size ≤ U.obuf.bytes.size := by omega
    refine ⟨_, new, ?_, fun j hj => ?_⟩
    · rw [e, len]
      show _ ≤ (curBytes _ _ _ _ _ _).size
      unfold curBytes
      rw [Array.size_mapIdx]
      exact fin
    · rw [e] at hj ⊢
      rw [len] at hj
      have inb : U.inBuffer ob (oo + j) := ⟨eb.symm, by omega, by omega⟩
      have lt : oo + j < (curBytes U (dsOf o.randomised d) (zsF z) out ob U.obuf.bytes).size := by
        unfold curBytes
        rw [Array.size_mapIdx]
        omega
      have val : (curBytes U (dsOf o.randomised d) (zsF z) out ob U.obuf.bytes)[oo + j]! =
          (outBytes out)[j]! := by
        have inb' : U.inBuffer U.ob (oo + j) := ⟨rfl, by omega, by omega⟩
        rw [← eb, curBytes_get _ _ _ _ _ _ _ (by omega), curByte,
          ite_neg (fun hs => h.lay.s_b _ _ hs inb'), ite_neg (fun hz => h.lay.z_b _ _ hz inb'),
          ite_pos inb', writeBytes_get! _ _ _ _ (by omega), ite_pos (by omega), eo,
          Nat.add_sub_cancel_left]
      have lt' : j < (outBytes out).length := by rw [len]; exact hj
      have e1 := getElem!_pos (curBytes U (dsOf o.randomised d) (zsF z) out ob U.obuf.bytes)
        (oo + j) lt
      have e2 : (outBytes out)[j]! = (outBytes out)[j]'lt' := getElem!_pos (outBytes out) j lt'
      rw [e1, e2] at val
      rw [Array.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt']
      exact congrArg some val

end small

/-! ## The call -/

section
variable {E : Env} {L : Layout} {g : Ghost} {s : OState} {m : Mem}

/-- The function `bzlib.c:820-822` calls. -/
def outputName (small : Bool) : String :=
  if small then "unRLE_obuf_to_output_SMALL" else "unRLE_obuf_to_output_FAST"

/-- **The output call** (`bzlib.c:819-822`): it returns whether the Oracle's `Output.run` finds
the block corrupt, the memory holds the state after it (`emitted`: halted if corrupt), and it
has written what `Written` says. -/
theorem output_call
    (fast : unRLE_obuf_to_output_FAST.Spec E (E.call "unRLE_obuf_to_output_FAST"))
    (small : unRLE_obuf_to_output_SMALL.Spec E (E.call "unRLE_obuf_to_output_SMALL"))
    (h : Handle L g s m) (stage : s.stage = .output) (room : StackRoom E m 0)
    {nextOut : Ptr} {ob oo A : Nat} (sink : Sink L s.parser nextOut ob oo A m)
    (tables : Tables32 E.glob L s.parser ob A m) :
    let r := Output.run s.parser.small s.out A
    ∃ m', (E.call (outputName s.parser.small) [.ptr (.mem L.db (L.d : Int))]).run m =
        .ok (.int 8 (if r.corrupt then 1 else 0), m') ∧
      Handle L g (emitted s r) m' ∧ Frame (OutWrites L ob oo A) m m' ∧
      Written L nextOut ob oo A r m m' := by
  intro r
  obtain ⟨W, wn, wo, woo⟩ := sink.window tables s.out.randomised
  -- `total_out` is what the output call read
  have totals : ∀ (lo hi : BitVec 32), At m L.sb (L.s + 36) (encode 32 lo) →
      At m L.sb (L.s + 40) (encode 32 hi) → ∀ lo' hi' : BitVec 32,
      At m L.sb (L.s + 36) (encode 32 lo') → At m L.sb (L.s + 40) (encode 32 hi') →
      lo' = lo ∧ hi' = hi := fun lo hi h1 h2 lo' hi' h3 h4 =>
    ⟨at_enc32_inj' h3 h1, at_enc32_inj' h4 h2⟩
  have read : ∀ {mm : Mem} {o : Obj} {k : Nat} {v : BitVec 32}, mm[L.sb]? = some o →
      readBytes o.bytes k 4 = encode 32 v → L.s + 44 ≤ o.bytes.size → k + 4 ≤ L.s + 44 →
      At mm L.sb k (encode 32 v) := fun ho e size le => at_of_readBytes ho (by omega) e
  cases mode : s.parser.small with
  | false =>
    obtain ⟨U, lo, hi, sb, so, zb, zo, next, buf, hyps, handle⟩ := h.output_fast stage mode W
    have pre : unRLE_obuf_to_output_FAST.Pre E.glob [.ptr (.mem L.db (L.d : Int))] m :=
      ⟨U, s.out, A, lo, hi, by rw [sb, so]; rfl, hyps⟩
    obtain ⟨v, m', run, post⟩ := fast _ m room pre
    obtain ⟨fits, rfl, rfl⟩ := post U s.out A lo hi (by rw [sb, so]; rfl) hyps
    have er : r = Output.run false s.out A := by simp only [r, mode]
    rw [er]
    have w := written_fast hyps fits (L := L) (nextOut := nextOut) (ob := ob) (oo := oo) sb so zb
      zo (next.trans wn) (fun c => by rw [← wo, ← woo]; exact buf c) (totals lo hi ?_ ?_)
    · exact ⟨_, run, handle, w.1, w.2⟩
    · rw [← zb, ← zo]
      exact at_of_readBytes hyps.lay.z_obj (by have := hyps.lay.z_size; omega) hyps.lo
    · rw [← zb, ← zo]
      exact at_of_readBytes hyps.lay.z_obj (by have := hyps.lay.z_size; omega) hyps.hi
  | true =>
    obtain ⟨U, lo, hi, mo, sb, so, zb, zo, next, buf, hyps, eb, ea, ec, _, handle⟩ :=
      h.output_small stage mode W
    have pre : unRLE_obuf_to_output_SMALL.Pre E.glob [.ptr (.mem L.db (L.d : Int))] m :=
      ⟨U, mo, A, lo, hi, by rw [sb, so]; rfl, hyps⟩
    obtain ⟨v, m', run, post⟩ := small _ m room pre
    obtain ⟨fits, rfl, rfl⟩ := post U mo A lo hi (by rw [sb, so]; rfl) hyps
    have er : r = Output.run true s.out A := by simp only [r, mode]
    rw [er, ec]
    refine ⟨_, run, handle, ?_⟩
    have ⟨f, w⟩ := written_small hyps fits (L := L) (nextOut := nextOut) (ob := ob) (oo := oo)
      sb so zb zo (next.trans wn) (fun c => by rw [← wo, ← woo]; exact buf c) (totals lo hi
        (by rw [← zb, ← zo]
            exact at_of_readBytes hyps.lay.z_obj (by have := hyps.lay.z_size; omega) hyps.lo)
        (by rw [← zb, ← zo]
            exact at_of_readBytes hyps.lay.z_obj (by have := hyps.lay.z_size; omega) hyps.hi))
    exact ⟨f,
      { room := by rw [eb, ea]; exact w.room
        next := by rw [eb]; exact w.next
        avail := by rw [ea]; exact w.avail
        total := by rw [eb]; exact w.total
        bytes := by rw [eb]; exact w.bytes }⟩

/-! ## The finished block -/

/-- The fields the C tests after the call (`bzlib.c:824`) are the Oracle's, in either mode. -/
theorem Tables.fields {small : Bool} {mo o : Output.State} (h : Tables L small mo o m) :
    o.nblock = mo.nblock ∧ o.walk.used = mo.walk.used ∧ o.stateOutLen = mo.stateOutLen := by
  unfold Tables at h
  cases small with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h.1]
    exact ⟨rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨blk, q, rel, _⟩ := h
    have f := rel.fields
    exact ⟨f.2.1, f.2.2.1, f.2.2.2.2.2.1⟩

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = (a == b) := by
  by_cases h : a = b
  · subst h
    rw [beq_self_eq_true, beq_self_eq_true]
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro c
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

/-- The bytes an output stage may change: the `DState`, the stream's `next_out`, `avail_out` and
`total_out` (bytes 24 to 43), and the output buffer. -/
def StageWrites (L : Layout) (ob oo A : Nat) : Nat → Nat → Prop := fun b k =>
  Bytes L.db L.d 64144 b k ∨ Bytes L.sb (L.s + 24) 20 b k ∨ Bytes ob oo A b k

theorem StageWrites.pass {L : Layout} {p : PState} {ob oo A b k : Nat}
    (h : StageWrites L ob oo A b k) : PassWrites L p ob oo A b k := by
  rcases h with c | c | c
  · exact Or.inl c
  · exact Or.inr (Or.inl ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr c)))

/-- What a frame of an output call leaves of the decompressor and the caller. -/
theorem OutWrites.stage {L : Layout} {ob oo A b k : Nat} (h : OutWrites L ob oo A b k) :
    StageWrites L ob oo A b k := by
  have d : ∀ o n, o + n ≤ 64144 → Bytes L.db (L.d + o) n b k → StageWrites L ob oo A b k :=
    fun o n le c => Or.inl ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩
  have z : ∀ o n, 24 ≤ o → o + n ≤ 44 → Bytes L.sb (L.s + o) n b k → StageWrites L ob oo A b k :=
    fun o n h0 h1 c => Or.inr (Or.inl ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩)
  rcases h with (c | c | c | c | c | c | c) | c | c
  · exact d 12 1 (by omega) c
  · exact d 16 4 (by omega) c
  · exact d 24 8 (by omega) c
  · exact d 60 8 (by omega) c
  · exact d 1092 4 (by omega) c
  · exact d 3184 4 (by omega) c
  · exact z 36 8 (by omega) (by omega) c
  · exact z 24 12 (by omega) (by omega) c
  · exact Or.inr (Or.inr c)

/-- **The output stage of a pass** (`bzlib.c:819-840`), from `bb15`. `s'` is the Oracle's state
after the pass, and `m'` holds it, with the same layout:

* `Handle L g' s' m'`, the caller's view of the run (`Written`), and a memory that differs from
  `m` only in the `DState`, the output window's stream fields and the buffer (`StageWrites`);
* a return (`pass` gives `.inl`): the status of `pass`;
* a finished block with the right CRC (`.inr`): at `bb92` in the parsing stage, from where
  `parser_run` goes on. -/
theorem output_run
    (fast : unRLE_obuf_to_output_FAST.Spec E (E.call "unRLE_obuf_to_output_FAST"))
    (small : unRLE_obuf_to_output_SMALL.Spec E (E.call "unRLE_obuf_to_output_SMALL"))
    (h : Handle L g s m) (stage : s.stage = .output) (quiet : g.verbosity.toInt < 2)
    (room : StackRoom E m 0)
    {nextOut : Ptr} {ob oo A : Nat} (sink : Sink L s.parser nextOut ob oo A m)
    (tables : Tables32 E.glob L s.parser ob A m) :
    let r := Output.run s.parser.small s.out A
    ∃ (g' : Ghost) (s' : OState) (m' : Mem),
      g'.verbosity = g.verbosity ∧ g'.currBlockNo = g.currBlockNo ∧
      Handle L g' s' m' ∧ Moved L L s.parser s'.parser m ∧
      Frame (StageWrites L ob oo A) m m' ∧ Written L nextOut ob oo A r m m' ∧
      ∀ produced : ByteArray,
        match pass s A produced with
        | .inl (status, s1, produced1) =>
            s1 = s' ∧ produced1 = produced ++ r.bytes ∧
            ∃ k ≤ 11, ∀ fuel, (Step.run (step E) (fuel + k) (.bb15 (.mem L.db (L.d : Int)))).run
              m = .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), m')
        | .inr (s1, avail1, produced1) =>
            s1 = s' ∧ avail1 = r.avail ∧ produced1 = produced ++ r.bytes ∧ s'.stage = .parsing ∧
            s'.parser.pc = .blkhdr1 ∧
            ∀ fuel, (Step.run (step E) (fuel + 11) (.bb15 (.mem L.db (L.d : Int)))).run m =
              (Step.run (step E) fuel (.bb92 (.mem L.db (L.d : Int)))).run m' := by
  intro r
  have P := h.output stage
  have base := P.base
  have ds := base.ds
  obtain ⟨m1, call, handle, F1, W⟩ := output_call fast small h stage room sink tables
  have F1 : Frame (StageWrites L ob oo A) m m1 := ⟨F1.size, Preserves.mono_old F1.obj
    fun _ _ _ c => OutWrites.stage c⟩
  change Handle L g (emitted s r) m1 at handle
  change Written L nextOut ob oo A r m m1 at W
  change (E.call (outputName s.parser.small) [.ptr (.mem L.db (L.d : Int))]).run m =
    .ok (.int 8 (if r.corrupt then 1 else 0), m1) at call
  have dreg : Reg m L.db L.d 64144 := base.dreg
  have dal := base.dalign
  have dreg1 : Reg m1 L.db L.d 64144 := by
    have := handle.closeable.dreg
    exact this
  have gp : ∀ mm, Reg mm L.db L.d 64144 → ∀ o : Int, 0 ≤ o → o ≤ 64144 →
      (gep (.mem L.db (L.d : Int)) [o]).run mm = .ok (.mem L.db ((L.d : Int) + o), mm) :=
    fun mm hm o h0 h1 => run_gep1 hm o (by omega) (by omega) (by omega) (by omega)
  have l32 : ∀ mm, Reg mm L.db L.d 64144 → ∀ (o a : Nat) (v : BitVec 32),
      At mm L.db (L.d + o) (encode 32 v) → (L.d + o) % a = 0 →
      (load 32 (.mem L.db ((L.d : Int) + (o : Int))) a).run mm = .ok (Bits.ofBitVec v, mm) :=
    fun mm hr o a v hat ha => run_load32 hr (k := L.d + o) (by push_cast; rfl) hat ha
  -- to `bb32`, with the call's verdict
  have l8 : (load 32 (.mem L.db ((L.d : Int) + 8)) 8).run m =
      .ok (Bits.ofBitVec (2 : BitVec 32), m) := l32 m dreg 8 8 _ P.state (by omega)
  have mode : (load 8 (.mem L.db ((L.d : Int) + 44)) 4).run m =
      .ok (Bits.ofBitVec (if s.parser.small then 1 else 0 : BitVec 8), m) := by
    obtain ⟨obj, hb, hl, _, size⟩ := dreg
    obtain ⟨obj', hb', _, hr⟩ := base.small.bytes
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    simp only [List.length_singleton] at hr
    refine run_load hb hl (by omega) (by omega) (by omega) ?_
    rw [show ((L.d : Int) + 44).toNat = L.d + 44 by omega, hr]
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val _
  have asInt : ∀ mm (v : Bits 8), (Val.asInt 8 (.int 8 v)).run mm = .ok (v, mm) := fun mm v => by
    simp only [Val.asInt, ↓reduceDIte, run_pure]
  have to32 : ∀ fuel, (Step.run (step E) (fuel + 4) (.bb15 (.mem L.db (L.d : Int)))).run m =
      (Step.run (step E) fuel (.bb32 (if r.corrupt then 1 else 0)
        (.mem L.db (L.d : Int)))).run m1 := by
    intro fuel
    have n1 : ((2 : BitVec 32) == (1 : BitVec 32)) = false := by decide
    have n2 : ((2 : BitVec 32) == (2 : BitVec 32)) = true := by decide
    unfold outputName at call
    cases hs : s.parser.small with
    | false =>
      rw [hs] at call mode
      simp only [Bool.false_eq_true, ↓reduceIte] at call mode
      have n3 : ((0 : BitVec 8) != (0 : BitVec 8)) = false := by decide
      simp only [run_step_succ, step, bb15, bb20, bb24, bb30, run_bind, run_pure, bits_simp,
        gp m dreg 8 (by omega) (by omega), l8, n1, n2, Bits.run_branch, Bool.false_eq_true,
        ↓reduceIte, gp m dreg 44 (by omega) (by omega), mode, n3, call, asInt, Bits.phi]
    | true =>
      rw [hs] at call mode
      simp only [↓reduceIte] at call mode
      have n3 : ((1 : BitVec 8) != (0 : BitVec 8)) = true := by decide
      simp only [run_step_succ, step, bb15, bb20, bb24, bb28, run_bind, run_pure, bits_simp,
        gp m dreg 8 (by omega) (by omega), l8, n1, n2, Bits.run_branch, Bool.false_eq_true,
        ↓reduceIte, gp m dreg 44 (by omega) (by omega), mode, n3, call, asInt, Bits.phi]
  have moved : ∀ q : PState, q.hasTt = s.parser.hasTt → q.hasLl16 = s.parser.hasLl16 →
      q.hasLl4 = s.parser.hasLl4 → q.blockSize100k = s.parser.blockSize100k →
      Moved L L s.parser q m := fun q a b c d => Moved.refl L s.parser q m a b c d
  cases corrupt : r.corrupt with
  | true =>
    have es : emitted s r = State.halt { s with out := r.state } .dataError := by
      simp only [emitted, corrupt, ↓reduceIte]
    rw [es] at handle
    refine ⟨g, _, m1, rfl, rfl, handle, moved _ rfl rfl rfl rfl, F1, W, fun produced => ?_⟩
    have ep : pass s A produced =
        .inl (.dataError, State.halt { s with out := r.state } .dataError,
          produced ++ r.bytes) := by
      simp only [pass, stage, show Output.run s.parser.small s.out A = r from rfl, corrupt,
        ↓reduceIte]
    rw [ep]
    refine ⟨rfl, rfl, 6, by omega, fun fuel => ?_⟩
    have n : ((1 : BitVec 8) != (0 : BitVec 8)) = true := by decide
    rw [show fuel + 6 = (fuel + 2) + 4 by omega, to32 (fuel + 2), corrupt]
    simp only [↓reduceIte, run_step_succ, step, bb32, bb125, run_bind,
      show (1 : Bits 8) = Bits.ofBitVec 1 from rfl, bits_simp, n, Bits.run_branch]
    rfl
  | false =>
    have es : emitted s r = { s with out := r.state } := by
      simp only [emitted, corrupt, Bool.false_eq_true, ↓reduceIte]
    rw [es] at handle
    have E' := handle.output stage
    obtain ⟨mo, tab, walk⟩ := E'.block
    obtain ⟨fnb, fused, flen⟩ := tab.fields
    have fnb : r.state.nblock = mo.nblock := fnb
    have fused : r.state.walk.used = mo.walk.used := fused
    have flen : r.state.stateOutLen = mo.stateOutLen := flen
    have le : mo.nblock ≤ cap s.parser := walk.le
    have cap9 : cap s.parser ≤ 900000 := by
      have l := (P.inv.level (by decide)).2
      have l : s.parser.blockSize100k ≤ 9 := l
      unfold cap
      omega
    have usedLe : mo.walk.used ≤ mo.nblock + 2 := walk.usedLe
    have lenLt : mo.stateOutLen < 2 ^ 31 := walk.lenLt
    have used : At m1 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 mo.walk.used)) :=
      walk.first.used
    have nbv : At m1 L.db (L.d + 64080) (encode 32 (BitVec.ofNat 32 mo.nblock)) := walk.nbv
    have len : At m1 L.db (L.d + 16) (encode 32 (BitVec.ofNat 32 mo.stateOutLen)) := walk.len
    have n0 : ((0 : BitVec 8) != (0 : BitVec 8)) = false := by decide
    have noOverflow : ¬ BitVec.saddOverflow (BitVec.ofNat 32 mo.nblock) (1 : BitVec 32) := by
      have e : (BitVec.ofNat 32 mo.nblock).toInt = mo.nblock := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      have o : (1 : BitVec 32).toInt = 1 := rfl
      simp only [BitVec.saddOverflow, e, o, Bool.or_eq_true, decide_eq_true_eq, not_or]
      omega
    have succ : BitVec.ofNat 32 mo.nblock + (1 : BitVec 32) =
        BitVec.ofNat 32 (mo.nblock + 1) := (BitVec.ofNat_add _ _).symm
    have c1 : (BitVec.ofNat 32 mo.walk.used == BitVec.ofNat 32 (mo.nblock + 1)) =
        (mo.walk.used == mo.nblock + 1) := ofNat_beq (by omega) (by omega)
    have c2 : (BitVec.ofNat 32 mo.stateOutLen == (0 : BitVec 32)) = (mo.stateOutLen == 0) :=
      ofNat_beq (b := 0) (by omega) (by omega)
    have fin : r.state.finished = (mo.walk.used == mo.nblock + 1 && mo.stateOutLen == 0) := by
      unfold Output.State.finished
      rw [fnb, fused, flen]
    have to35 : ∀ fuel, (Step.run (step E) (fuel + 5) (.bb15 (.mem L.db (L.d : Int)))).run m =
        (Step.run (step E) fuel (.bb35 (.mem L.db (L.d : Int)))).run m1 := by
      intro fuel
      rw [show fuel + 5 = (fuel + 1) + 4 by omega, to32 (fuel + 1), corrupt]
      simp only [Bool.false_eq_true, ↓reduceIte, run_step_succ, step, bb32, run_bind, run_pure,
        show (0 : Bits 8) = Bits.ofBitVec 0 from rfl, bits_simp, n0, Bits.run_branch]
    have at35 : ∀ fuel, (Step.run (step E) (fuel + 1) (.bb35 (.mem L.db (L.d : Int)))).run m1 =
        (Step.run (step E) fuel (if mo.walk.used == mo.nblock + 1 then
          .bb42 (.mem L.db (L.d : Int)) else .bb125 (Bits.ofBitVec 0))).run m1 := by
      intro fuel
      have l1 := l32 m1 dreg1 1092 4 _ used (by omega)
      have l2 := l32 m1 dreg1 64080 8 _ nbv (by omega)
      simp only [Nat.cast_ofNat] at l1 l2
      simp only [run_step_succ, step, bb35, run_bind, bits_simp,
        gp m1 dreg1 1092 (by omega) (by omega), l1, gp m1 dreg1 64080 (by omega) (by omega), l2,
        run_add_nsw noOverflow, succ, c1, Bits.run_branch]
      cases (mo.walk.used == mo.nblock + 1) <;> rfl
    have at42 : ∀ fuel, (Step.run (step E) (fuel + 1) (.bb42 (.mem L.db (L.d : Int)))).run m1 =
        (Step.run (step E) fuel (if mo.stateOutLen == 0 then
          .bb46 (.mem L.db (L.d : Int)) else .bb125 (Bits.ofBitVec 0))).run m1 := by
      intro fuel
      have l1 := l32 m1 dreg1 16 8 _ len (by omega)
      simp only [Nat.cast_ofNat] at l1
      simp only [run_step_succ, step, bb42, run_bind, bits_simp,
        gp m1 dreg1 16 (by omega) (by omega), l1, c2, Bits.run_branch]
      cases (mo.stateOutLen == 0) <;> rfl
    have at125 : ∀ fuel (v : BitVec 32),
        (Step.run (step E) (fuel + 1) (.bb125 (Bits.ofBitVec v))).run m1 =
          .ok (Bits.ofBitVec v, m1) := fun fuel v => by
      simp only [run_step_succ, step, bb125, run_pure]
    have ep : ∀ produced : ByteArray, pass s A produced =
        if r.state.finished then
          if Crc.finalise r.state.crc != r.state.storedCrc then
            .inl (.dataError, State.halt { s with out := r.state } .dataError,
              produced ++ r.bytes)
          else .inr ({ s with
              out := r.state, stage := .parsing,
              combinedCrc := Crc.combine s.combinedCrc (Crc.finalise r.state.crc),
              parser := { s.parser with pc := .blkhdr1 } }, r.avail, produced ++ r.bytes)
        else .inl (.ok, { s with out := r.state }, produced ++ r.bytes) := by
      intro produced
      simp only [pass, stage, show Output.run s.parser.small s.out A = r from rfl, corrupt,
        Bool.false_eq_true, ↓reduceIte]
    cases done : r.state.finished with
    | false =>
      refine ⟨g, _, m1, rfl, rfl, handle, moved _ rfl rfl rfl rfl, F1, W,
      fun produced => ?_⟩
      rw [ep, done]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, ?_⟩
      rw [fin] at done
      cases u : (mo.walk.used == mo.nblock + 1) with
      | false =>
        refine ⟨7, by omega, fun fuel => ?_⟩
        rw [show fuel + 7 = (fuel + 2) + 5 by omega, to35, at35 (fuel + 1), u]
        exact at125 fuel 0
      | true =>
        rw [u, Bool.true_and] at done
        refine ⟨8, by omega, fun fuel => ?_⟩
        rw [show fuel + 8 = (fuel + 3) + 5 by omega, to35, at35 (fuel + 2), u]
        simp only [↓reduceIte]
        rw [at42 (fuel + 1), done]
        exact at125 fuel 0
    | true =>
      rw [fin, Bool.and_eq_true] at done
      have to46 : ∀ fuel, (Step.run (step E) (fuel + 7) (.bb15 (.mem L.db (L.d : Int)))).run m =
          (Step.run (step E) fuel (.bb46 (.mem L.db (L.d : Int)))).run m1 := by
        intro fuel
        rw [show fuel + 7 = (fuel + 2) + 5 by omega, to35, at35 (fuel + 1), done.1]
        simp only [↓reduceIte]
        rw [at42 fuel, done.2]
        rfl
      have crc := handle.blockCrc E stage quiet
      have done' : r.state.finished = true := by rw [fin, done.1, done.2]; rfl
      -- the CRC check writes three words of the `DState`, none of what the caller sees
      have seen : ∀ m2, Frame (fun b k => Bytes L.db (L.d + 3184) 4 b k ∨
            Bytes L.db (L.d + 3188) 4 b k ∨ Bytes L.db (L.d + 8) 4 b k) m1 m2 →
          Frame (StageWrites L ob oo A) m m2 ∧ Written L nextOut ob oo A r m m2 := by
        intro m2 F
        have inD : ∀ b k, (Bytes L.db (L.d + 3184) 4 b k ∨ Bytes L.db (L.d + 3188) 4 b k ∨
            Bytes L.db (L.d + 8) 4 b k) → Bytes L.db L.d 64144 b k := by
          rintro b k (c | c | c) <;>
            exact ⟨c.1, by have := c.2.1; omega, by have := c.2.2; omega⟩
        refine ⟨⟨F.size.trans F1.size, F1.obj.trans (Preserves.mono_old F.obj
          fun b k _ c => Or.inl (inD b k c))⟩, ?_⟩
        have stream : ∀ o bs, At m1 L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 →
            At m2 L.sb o bs := fun o bs ha h0 h1 => F.at_ ha fun k k1 k2 c => by
          have c := inD _ _ c
          unfold Bytes at c
          unfold Disj at ds
          omega
        have word : ∀ o (v : BitVec 32), At m1 L.sb (L.s + o) (encode 32 v) → o + 4 ≤ 80 →
            At m2 L.sb (L.s + o) (encode 32 v) := fun o v ha le =>
          stream _ _ ha (by omega) (by rw [enc32_length]; omega)
        refine
          { room := W.room
            next := stream _ _ W.next (by omega) (by rw [BZ2_decompress.encodePtr_length]; omega)
            avail := word 32 _ W.avail (by omega)
            total := fun lo hi h1 h2 =>
              ⟨word 36 _ (W.total lo hi h1 h2).1 (by omega),
                word 40 _ (W.total lo hi h1 h2).2 (by omega)⟩
            bytes := fun c => F.at_ (W.bytes c) fun k k1 k2 w => ?_ }
        rw [bytesOf_length] at k2
        have := W.room
        exact (sink.outside k k1 (by omega)).d (inD _ _ w)
      by_cases good : Crc.finalise r.state.crc = r.state.storedCrc
      · obtain ⟨m2, run92, F, handle2⟩ := crc.2 good
        obtain ⟨F2, W2⟩ := seen m2 F
        refine ⟨_, _, m2, ?_, ?_, handle2, moved _ rfl rfl rfl rfl, F2, W2, fun produced => ?_⟩
        · rfl
        · rfl
        rw [ep, done']
        have b : (Crc.finalise r.state.crc != r.state.storedCrc) = false := by
          rw [good]
          exact bne_self_eq_false _
        simp only [b, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, trivial, trivial, trivial, trivial, fun fuel => ?_⟩
        rw [show fuel + 11 = (fuel + 4) + 7 by omega, to46, run92]
      · obtain ⟨m2, run125, F, handle2⟩ := crc.1 good
        obtain ⟨F2, W2⟩ := seen m2 F
        refine ⟨g, _, m2, rfl, rfl, handle2, moved _ rfl rfl rfl rfl, F2, W2,
          fun produced => ?_⟩
        rw [ep, done']
        have b : (Crc.finalise r.state.crc != r.state.storedCrc) = true := by
          rw [bne_iff_ne]
          exact good
        simp only [b, ↓reduceIte]
        refine ⟨trivial, trivial, 11, by omega, fun fuel => ?_⟩
        rw [show fuel + 11 = (fuel + 4) + 7 by omega, to46, run125 (fuel + 1)]
        simp only [run_step_succ, step, bb125, run_pure]
        rfl

end

end Bzip2.Bridge.Fn.BZ2_bzDecompress

import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress
import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress
import fn.mainSimpleSort.Example
import fn.add_pair_to_block.CrcTable
import fn.BZ2_bzBuffToBuffDecompress.DefaultMalloc
import fn.BZ2_bzBuffToBuffCompress.DefaultMalloc
import Bzip2.Bridge.Stdio.Base
import Bzip2.Proofs.Stdio
import Bzip2.Proofs.Stdio.OneCall

/-! Facts about the library's initial memory for closed buffer calls. -/

namespace Bzip2.Bridge.Closed

open Bzip2.Bridge
open private gaps from Bzip2.Oracle.Compress.MainSort

set_option maxRecDepth 100000

/-- Reuse the next address when it fits; choose the base address on memories
outside the library's bounded reachable states. -/
def guardedReuse (base : Nat) : Placement := fun m n =>
  let a := Placement.reuse base m n
  if a + n < 2 ^ 64 then a else base

theorem guarded_fits {base : Nat} (hb : base + 256 < 2 ^ 64) (m : Mem) :
    guardedReuse base m 256 + 256 < 2 ^ 64 := by
  simp only [guardedReuse]
  split <;> omega

/-- One concrete external environment meets the common library premises of
both closed buffer theorems. -/
theorem stdio_base_facts :
    Bzip2.Bridge.Stdio.base.glob =
      globalAddr Globals.all Bzip2.Bridge.Stdio.Model.stdVar ∧
    Bzip2.Bridge.Stdio.base.addrBase < 2 ^ 60 ∧
    Bzip2.Bridge.Stdio.base.stackPlace =
      guardedReuse Bzip2.Bridge.Stdio.base.addrBase ∧
    (∀ f args, f = "malloc" ∨ f = "free" →
      Bzip2.Bridge.Stdio.base.call f args =
        Libc.extAt (Placement.fresh Bzip2.Bridge.Stdio.base.addrBase)
          Bzip2.Bridge.Stdio.Model.call f args Bzip2.Bridge.Stdio.base.addrBase) ∧
    Fn.BZ2_decompress.Fprintf Bzip2.Bridge.Stdio.base := by
  refine ⟨rfl, by decide, rfl, ?_, ?_⟩
  · intro f args hf
    rcases hf with rfl | rfl <;> rfl
  · obtain ⟨_, _, _, _, print, _, _⟩ := Bzip2.Bridge.Stdio.base_meets
    exact print

private def sampleCaller : Array Obj :=
  #[{ bytes := (encode 32 (0 : BitVec 32)).toArray, kind := .heap },
    { bytes := #[], kind := .heap }, { bytes := #[], kind := .heap }]

private def sampleCompress : Fn.BZ2_bzBuffToBuffCompress.Args :=
  { dest := .mem (Globals.all.length + 1) 0
    len := ⟨Globals.all.length, 0⟩
    src := .mem (Globals.all.length + 2) 0
    input := ByteArray.empty
    cap := 0
    level := 1
    v := 0
    wf := 0
    buf := ⟨⟨Globals.all.length + 2, 0⟩, ⟨Globals.all.length + 1, 0⟩⟩
    crc := ⟨10, 0⟩ }

private def sampleDecompress : Fn.BZ2_bzBuffToBuffDecompress.Args :=
  { dest := .mem (Globals.all.length + 1) 0
    ob := Globals.all.length + 1
    oo := 0
    lb := Globals.all.length
    lo := 0
    source := .mem (Globals.all.length + 2) 0
    ib := Globals.all.length + 2
    io := 0
    input := ByteArray.empty
    room := 0
    small := false
    verbosity := 0 }

private def roundBase : Env :=
  { Bzip2.Bridge.Stdio.base with
    call := fun f args =>
      if f = "malloc" ∨ f = "free" then
        Libc.extAt (Placement.reuse 4096) Bzip2.Bridge.Stdio.Model.call f args 4096
      else Bzip2.Bridge.Stdio.base.call f args }

private def roundCaller : Array Obj :=
  #[{ bytes := (encode 32 (100 : BitVec 32)).toArray, kind := .heap },
    { bytes := Array.replicate 100 .undef, kind := .heap },
    { bytes := #[], kind := .heap },
    { bytes := (encode 32 (1 : BitVec 32)).toArray, kind := .heap },
    { bytes := Array.replicate 1 .undef, kind := .heap }]

private def roundCompress : Fn.BZ2_bzBuffToBuffCompress.Args :=
  { sampleCompress with cap := 100 }

private def roundDecoder (r : Fn.BZ2_bzBuffToBuffCompress.Report) :
    Fn.BZ2_bzBuffToBuffDecompress.Args :=
  { sampleDecompress with
    dest := .mem (Globals.all.length + 4) 0
    ob := Globals.all.length + 4
    lb := Globals.all.length + 3
    source := roundCompress.buf.out.ptr
    ib := Globals.all.length + 1
    input := r.produced
    room := 1 }

private theorem sample_len_obj :
    (globalMem Globals.all Bzip2.Bridge.Stdio.Model.stdVar ++ sampleCaller)[Globals.all.length]? =
      some sampleCaller[0]! := by decide +kernel

private theorem sample_out_obj :
    (globalMem Globals.all Bzip2.Bridge.Stdio.Model.stdVar ++ sampleCaller)[Globals.all.length + 1]? =
      some sampleCaller[1]! := by decide +kernel

private theorem sample_src_obj :
    (globalMem Globals.all Bzip2.Bridge.Stdio.Model.stdVar ++ sampleCaller)[Globals.all.length + 2]? =
      some sampleCaller[2]! := by decide +kernel

private theorem sample_len_at :
    Fn.BZ2_decompress.At
      (globalMem Globals.all Bzip2.Bridge.Stdio.Model.stdVar ++ sampleCaller)
      Globals.all.length 0 (encode 32 (0 : BitVec 32)) := by
  refine ⟨sampleCaller[0]!, sample_len_obj, by decide +kernel, ?_⟩
  intro k hk
  have h4 : k < 4 := by simpa [encode] using hk
  interval_cases k <;> decide +kernel


private def reuseEnv (E : Env) : Env :=
  { E with stackPlace := Placement.reuse E.addrBase }

/-- The guarded choice agrees with reuse in every allocator memory reachable
from a small initial memory. -/
private theorem guarded_later {E : Env} {other : String → List Val → M Val}
    (B : Nat) (hB : B ≤ 2 ^ 61)
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < B) {m0 t : Mem}
    (hroom : ∀ b o, m0[b]? = some o → E.addr m0 b + o.bytes.size < B)
    (later : Fn.BZ2_bzBuffToBuffDecompress.Later E m0 t) :
    Fn.BZ2_bzBuffToBuffDecompress.Later (reuseEnv E) m0 t := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.fresh F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m0[b]? = some o → F.addr m0 b + o.bytes.size < B := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  induction later with
  | refl => exact .refl
  | frame _ frame ih => exact ih.frame frame
  | @stack m n _ few small ih =>
    have below := (ih.objects_below_from B (Or.inl rfl) heF rfl
      (by simpa only [F, reuseEnv] using hb) roomF).2
    have first : Mem.first F.addrBase ≤
        Fn.BZ2_bzBuffToBuffDecompress.boundFrom B (m.size - m0.size) := by
      simp only [F, reuseEnv]
      unfold Mem.first Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      omega
    have pa := Fn.BZ2_bzBuffToBuffDecompress.place_le (n := n) (Or.inr rfl) first below
    have fit : Placement.reuse E.addrBase m n + n < 2 ^ 64 := by
      have few' := ih.few
      simp only [F, reuseEnv] at pa
      unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom at pa
      unfold Fn.BZ2_bzBuffToBuffDecompress.maxBlock at pa small
      omega
    have eq : E.stackPlace m n = F.stackPlace m n := by
      rw [hs]
      simp only [F, reuseEnv, guardedReuse, fit, ↓reduceIte]
    simpa only [eq] using ih.stack few small
  | heap _ few small run ih =>
    exact ih.heap few small (by simpa only [F, reuseEnv] using run)

/-- The existing default allocator proof applies to the guarded placement on
all memories in the decompressor's `Later` relation. -/
theorem guarded_decoder_heap {E : Env} {other : String → List Val → M Val}
    (B : Nat) (hB : B ≤ 2 ^ 61) (hbase : E.addrBase < B)
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < 2 ^ 60) {m : Mem}
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < B) :
    Fn.BZ2_bzBuffToBuffDecompress.Heap E m := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.fresh F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m[b]? = some o → F.addr m b + o.bytes.size < B := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  have heapF : Fn.BZ2_bzBuffToBuffDecompress.Heap F m :=
    Fn.BZ2_bzBuffToBuffDecompress.heap_default (Or.inl rfl) heF rfl
      (by simpa only [F, reuseEnv] using (show E.addrBase < 2 ^ 61 by omega)) (by
        intro b o hm
        have h := roomF b o hm
        omega)
  refine ⟨?_, ?_⟩
  · intro t n later small
    obtain ⟨a, run⟩ := heapF.malloc t n
      (guarded_later B hB hs he hbase hroom later) small
    exact ⟨a, by simpa only [F, reuseEnv] using run⟩
  · intro t b obj hat kind live
    simpa only [F, reuseEnv] using heapF.free t b obj hat kind live

private theorem guarded_later_reuse {E : Env} {other : String → List Val → M Val}
    (B : Nat) (hB : B ≤ 2 ^ 61)
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < B) {m0 t : Mem}
    (hroom : ∀ b o, m0[b]? = some o → E.addr m0 b + o.bytes.size < B)
    (later : Fn.BZ2_bzBuffToBuffDecompress.Later E m0 t) :
    Fn.BZ2_bzBuffToBuffDecompress.Later (reuseEnv E) m0 t := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.reuse F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m0[b]? = some o → F.addr m0 b + o.bytes.size < B := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  induction later with
  | refl => exact .refl
  | frame _ frame ih => exact ih.frame frame
  | @stack m n _ few small ih =>
    have below := (ih.objects_below_from B (Or.inr rfl) heF rfl
      (by simpa only [F, reuseEnv] using hb) roomF).2
    have first : Mem.first F.addrBase ≤
        Fn.BZ2_bzBuffToBuffDecompress.boundFrom B (m.size - m0.size) := by
      simp only [F, reuseEnv]
      unfold Mem.first Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      omega
    have pa := Fn.BZ2_bzBuffToBuffDecompress.place_le (n := n) (Or.inr rfl) first below
    have fit : Placement.reuse E.addrBase m n + n < 2 ^ 64 := by
      have few' := ih.few
      simp only [F, reuseEnv] at pa
      unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom at pa
      unfold Fn.BZ2_bzBuffToBuffDecompress.maxBlock at pa small
      omega
    have eq : E.stackPlace m n = F.stackPlace m n := by
      rw [hs]
      simp only [F, reuseEnv, guardedReuse, fit, ↓reduceIte]
    simpa only [eq] using ih.stack few small
  | heap _ few small run ih =>
    exact ih.heap few small (by simpa only [F, reuseEnv] using run)

/-- The guarded stack placement agrees with reuse on the decoder's reachable
memories even if dead objects occupy high addresses. -/
private theorem guarded_later_live {E : Env} {other : String → List Val → M Val}
    (B : Nat) (hB : B ≤ 2 ^ 61)
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < B) {m0 t : Mem}
    (hroom : ∀ b o, m0[b]? = some o → o.live = true →
      E.addr m0 b + o.bytes.size < B)
    (later : Fn.BZ2_bzBuffToBuffDecompress.Later E m0 t) :
    Fn.BZ2_bzBuffToBuffDecompress.Later (reuseEnv E) m0 t := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.reuse F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m0[b]? = some o → o.live = true →
      F.addr m0 b + o.bytes.size < B := by
    intro b o hm hl
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm hl
  induction later with
  | refl => exact .refl
  | frame _ frame ih => exact ih.frame frame
  | @stack m n _ few small ih =>
    have below := (ih.live_objects_below_from B heF rfl
      (by simpa only [F, reuseEnv] using hb) roomF).2
    have first : Mem.first F.addrBase ≤
        Fn.BZ2_bzBuffToBuffDecompress.boundFrom B (m.size - m0.size) := by
      simp only [F, reuseEnv]
      unfold Mem.first Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      omega
    have pa := Fn.BZ2_bzBuffToBuffDecompress.reuse_le_live (n := n) first below
    have fit : Placement.reuse E.addrBase m n + n < 2 ^ 64 := by
      have few' := ih.few
      simp only [F, reuseEnv] at pa
      unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom at pa
      unfold Fn.BZ2_bzBuffToBuffDecompress.maxBlock at pa small
      omega
    have eq : E.stackPlace m n = F.stackPlace m n := by
      rw [hs]
      simp only [F, reuseEnv, guardedReuse, fit, ↓reduceIte]
    simpa only [eq] using ih.stack few small
  | heap _ few small run ih =>
    exact ih.heap few small (by simpa only [F, reuseEnv] using run)

theorem guarded_decoder_heap_reuse_live {E : Env} {other : String → List Val → M Val}
    (B : Nat) (hB : B ≤ 2 ^ 61) (hbase : E.addrBase < B)
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    {m : Mem}
    (hroom : ∀ b o, m[b]? = some o → o.live = true →
      E.addr m b + o.bytes.size < B) :
    Fn.BZ2_bzBuffToBuffDecompress.Heap E m := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.reuse F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m[b]? = some o → o.live = true →
      F.addr m b + o.bytes.size < 2 ^ 61 := by
    intro b o hm hl
    have h := hroom b o hm hl
    simpa only [F, reuseEnv, Env.addr] using
      (show E.addr m b + o.bytes.size < 2 ^ 61 by omega)
  have heapF : Fn.BZ2_bzBuffToBuffDecompress.Heap F m :=
    Fn.BZ2_bzBuffToBuffDecompress.heap_reuse_live heF rfl
      (by simpa only [F, reuseEnv] using (show E.addrBase < 2 ^ 61 by omega)) roomF
  refine ⟨?_, ?_⟩
  · intro t n later small
    obtain ⟨a, run⟩ := heapF.malloc t n
      (guarded_later_live B hB hs he hbase hroom later) small
    exact ⟨a, by simpa only [F, reuseEnv] using run⟩
  · intro t b obj hat kind live
    simpa only [F, reuseEnv] using heapF.free t b obj hat kind live

private theorem guarded_large {E : Env} {other : String → List Val → M Val}
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < 2 ^ 60) {m t : Mem}
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60)
    (large : Fn.BZ2_bzBuffToBuffCompress.Large E m t) :
    Fn.BZ2_bzBuffToBuffCompress.Large (reuseEnv E) m t := by
  let F := reuseEnv E
  obtain ⟨u, addr, lu, size, alloc, lt⟩ := large
  have luF := guarded_later (2 ^ 60) (by decide) hs he hb hroom lu
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.fresh F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m[b]? = some o → F.addr m b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  have below := (luF.objects_below_from (2 ^ 60) (Or.inl rfl) heF rfl
    (by simpa only [F, reuseEnv] using hb) roomF).2
  have first : Mem.first F.addrBase ≤
      Fn.BZ2_bzBuffToBuffDecompress.boundFrom (2 ^ 60) (u.size - m.size) := by
    simp only [F, reuseEnv]
    unfold Mem.first Fn.BZ2_bzBuffToBuffDecompress.boundFrom
    omega
  have pa := Fn.BZ2_bzBuffToBuffDecompress.place_le (n := 3600136)
    (Or.inl rfl) first below
  have addr_eq : addr = Placement.fresh E.addrBase u 3600136 :=
    Fn.BZ2_bzBuffToBuffDecompress.malloc_address64 he (by decide) alloc
  have bu : Fn.BZ2_bzBuffToBuffDecompress.Below F (2 ^ 61) u := by
    intro b o ho
    have h := below b o ho
    have few := luF.few
    unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      Fn.BZ2_bzBuffToBuffDecompress.maxBlock at h
    omega
  have bp : Fn.BZ2_bzBuffToBuffDecompress.Below F (2 ^ 61)
      (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) := by
    refine bu.push rfl (le_refl _) ?_
    simp only [Fn.BZ2_bzBuffToBuffDecompress.block, Array.size_replicate]
    have past := Mem.past_le addr 3600136
    rw [addr_eq] at past
    simp only [F, reuseEnv] at pa
    rw [← addr_eq] at past
    unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      Fn.BZ2_bzBuffToBuffDecompress.maxBlock at pa
    omega
  have room : ∀ b o,
      (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr))[b]? = some o →
      E.addr (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) b + o.bytes.size <
        2 ^ 61 := by
    intro b o ho
    have h := bp b o ho
    have gt := Mem.past_gt (F.addr (u.push
      (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) b) o.bytes.size
    simpa only [F, reuseEnv, Env.addr] using (show
      F.addr (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) b +
        o.bytes.size < 2 ^ 61 by omega)
  have ltF := guarded_later (2 ^ 61) (by decide) hs he (by omega) room lt
  exact ⟨u, addr, luF, size, by simpa only [Fn.BZ2_bzBuffToBuffCompress.Malloc,
    F, reuseEnv] using alloc, ltF⟩

private theorem guarded_large_reuse {E : Env} {other : String → List Val → M Val}
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < 2 ^ 60) {m t : Mem}
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60)
    (large : Fn.BZ2_bzBuffToBuffCompress.Large E m t) :
    Fn.BZ2_bzBuffToBuffCompress.Large (reuseEnv E) m t := by
  let F := reuseEnv E
  obtain ⟨u, addr, lu, size, alloc, lt⟩ := large
  have luF := guarded_later_reuse (2 ^ 60) (by decide) hs he hb hroom lu
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.reuse F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m[b]? = some o → F.addr m b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  have below := (luF.objects_below_from (2 ^ 60) (Or.inr rfl) heF rfl
    (by simpa only [F, reuseEnv] using hb) roomF).2
  have first : Mem.first F.addrBase ≤
      Fn.BZ2_bzBuffToBuffDecompress.boundFrom (2 ^ 60) (u.size - m.size) := by
    simp only [F, reuseEnv]
    unfold Mem.first Fn.BZ2_bzBuffToBuffDecompress.boundFrom
    omega
  have pa := Fn.BZ2_bzBuffToBuffDecompress.place_le (n := 3600136)
    (Or.inr rfl) first below
  have addr_eq : addr = Placement.reuse E.addrBase u 3600136 :=
    Fn.BZ2_bzBuffToBuffDecompress.malloc_address64 he (by decide) alloc
  have bu : Fn.BZ2_bzBuffToBuffDecompress.Below F (2 ^ 61) u := by
    intro b o ho
    have h := below b o ho
    have few := luF.few
    unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      Fn.BZ2_bzBuffToBuffDecompress.maxBlock at h
    omega
  have bp : Fn.BZ2_bzBuffToBuffDecompress.Below F (2 ^ 61)
      (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) := by
    refine bu.push rfl (le_refl _) ?_
    simp only [Fn.BZ2_bzBuffToBuffDecompress.block, Array.size_replicate]
    have past := Mem.past_le addr 3600136
    rw [addr_eq] at past
    simp only [F, reuseEnv] at pa
    rw [← addr_eq] at past
    unfold Fn.BZ2_bzBuffToBuffDecompress.boundFrom
      Fn.BZ2_bzBuffToBuffDecompress.maxBlock at pa
    omega
  have room : ∀ b o,
      (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr))[b]? = some o →
      E.addr (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) b + o.bytes.size <
        2 ^ 61 := by
    intro b o ho
    have h := bp b o ho
    have gt := Mem.past_gt (F.addr (u.push
      (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) b) o.bytes.size
    simpa only [F, reuseEnv, Env.addr] using (show
      F.addr (u.push (Fn.BZ2_bzBuffToBuffDecompress.block 3600136 addr)) b +
        o.bytes.size < 2 ^ 61 by omega)
  have ltF := guarded_later_reuse (2 ^ 61) (by decide) hs he (by omega) room lt
  exact ⟨u, addr, luF, size, by simpa only [Fn.BZ2_bzBuffToBuffCompress.Malloc,
    F, reuseEnv] using alloc, ltF⟩

/-- The buffer compressor's level-nine allocation contract also survives the
guarded placement. -/
theorem guarded_compressor_heap {E : Env} {other : String → List Val → M Val}
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < 2 ^ 60) {m : Mem}
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60) :
    Fn.BZ2_bzBuffToBuffCompress.Heap E m := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.fresh F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m[b]? = some o → F.addr m b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  have heapF : Fn.BZ2_bzBuffToBuffCompress.Heap F m :=
    Fn.BZ2_bzBuffToBuffCompress.heap_default (Or.inl rfl) heF rfl
      (by simpa only [F, reuseEnv] using hb) roomF
  refine ⟨guarded_decoder_heap (2 ^ 60) (by decide) hb hs he hb hroom, ?_, ?_⟩
  · intro u later size
    obtain ⟨addr, run⟩ := heapF.overshoot u
      (guarded_later (2 ^ 60) (by decide) hs he hb hroom later) size
    exact ⟨addr, by simpa only [Fn.BZ2_bzBuffToBuffCompress.Malloc,
      F, reuseEnv] using run⟩
  · intro u large size
    obtain ⟨addr, run⟩ := heapF.last u (guarded_large hs he hb hroom large) size
    exact ⟨addr, by simpa only [Fn.BZ2_bzBuffToBuffCompress.Malloc,
      F, reuseEnv] using run⟩

theorem guarded_compressor_heap_reuse {E : Env} {other : String → List Val → M Val}
    (hs : E.stackPlace = guardedReuse E.addrBase)
    (he : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase)
    (hb : E.addrBase < 2 ^ 60) {m : Mem}
    (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60) :
    Fn.BZ2_bzBuffToBuffCompress.Heap E m := by
  let F := reuseEnv E
  have heF : ∀ f args, f = "malloc" ∨ f = "free" →
      F.call f args = Libc.extAt (Placement.reuse F.addrBase) other f args F.addrBase := by
    simpa only [F, reuseEnv] using he
  have roomF : ∀ b o, m[b]? = some o → F.addr m b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [F, reuseEnv, Env.addr] using hroom b o hm
  have heapF : Fn.BZ2_bzBuffToBuffCompress.Heap F m :=
    Fn.BZ2_bzBuffToBuffCompress.heap_default (Or.inr rfl) heF rfl
      (by simpa only [F, reuseEnv] using hb) roomF
  refine ⟨guarded_decoder_heap_reuse_live (2 ^ 60) (by decide) hb hs he (by
    intro b o hm _; exact hroom b o hm), ?_, ?_⟩
  · intro u later size
    obtain ⟨addr, run⟩ := heapF.overshoot u
      (guarded_later_reuse (2 ^ 60) (by decide) hs he hb hroom later) size
    exact ⟨addr, by simpa only [Fn.BZ2_bzBuffToBuffCompress.Malloc,
      F, reuseEnv] using run⟩
  · intro u large size
    obtain ⟨addr, run⟩ := heapF.last u (guarded_large_reuse hs he hb hroom large) size
    exact ⟨addr, by simpa only [Fn.BZ2_bzBuffToBuffCompress.Malloc,
      F, reuseEnv] using run⟩

/-- The generated library image places the three compression and decompression
constant tables in consecutive global objects. -/
theorem table_addresses (ext : String → Ptr) :
    globalAddr Globals.all ext "blocksort.c:incs" = .mem 9 0 ∧
    globalAddr Globals.all ext "BZ2_crc32Table" = .mem 10 0 ∧
    globalAddr Globals.all ext "BZ2_rNums" = .mem 11 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem incs_object (ext : String → Ptr) :
    (globalMem Globals.all ext)[9]? =
      some (Globals.blocksort_incs.obj (globalAddr Globals.all ext)) := rfl

theorem incs_contents (ext : String → Ptr) :
    let o := Globals.blocksort_incs.obj (globalAddr Globals.all ext)
    o.live = true ∧ 56 ≤ o.bytes.size ∧
      ∀ k < 14, readBytes o.bytes (4 * k) 4 =
        encode 32 (BitVec.ofNat 32 gaps[k]!) := by
  simpa only [Fn.mainSimpleSort.Example.incs, Globals.blocksort_incs,
    Global.obj, List.flatMap_cons, List.flatMap_nil, List.append_nil, Init.bytes] using
      Fn.mainSimpleSort.Example.incs_ok

theorem crc_object (ext : String → Ptr) :
    (globalMem Globals.all ext)[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := rfl

theorem crc_contents (ext : String → Ptr) :
    let o := Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)
    o.live = true ∧ 1024 ≤ o.bytes.size ∧
      ∀ k < 256, readBytes o.bytes (4 * k) 4 =
        encode 32 (Bzip2.Oracle.Crc.table[k]!).toBitVec := by
  exact ⟨rfl, (Fn.add_pair_to_block.crcTable_size _).ge,
    Fn.add_pair_to_block.crcTable_entries _⟩

theorem rnums_object (ext : String → Ptr) :
    (globalMem Globals.all ext)[11]? =
      some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)) := rfl

private theorem rnums_init :
    Globals.BZ2_rNums.init =
      [.ints 32 Bzip2.Oracle.Decompress.Block.Rand.rNums.toList] := by
  rfl

private def rnums_values : List (BitVec 32) :=
  Bzip2.Oracle.Decompress.Block.Rand.rNums.toList.map (BitVec.ofNat 32)

private theorem rnums_bytes (glob : String → Ptr) :
    (Globals.BZ2_rNums.obj glob).bytes =
      (rnums_values.flatMap (encode 32)).toArray := by
  unfold Global.obj rnums_values
  rw [rnums_init]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Init.bytes, List.flatMap_map]

private theorem rnums_size (glob : String → Ptr) :
    (Globals.BZ2_rNums.obj glob).bytes.size = 2048 := by
  rw [rnums_bytes, List.size_toArray,
    Fn.add_pair_to_block.flatMap_encode32_length]
  decide

theorem rnums_entries (glob : String → Ptr) (i : Nat) (hi : i < 512) :
    readBytes (Globals.BZ2_rNums.obj glob).bytes (4 * i) 4 =
      encode 32 (BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) := by
  apply (Fn.add_pair_to_block.readBytes_four_eq _ _ _
    (by rw [rnums_size]; omega)).mpr
  intro k hk
  rw [rnums_bytes, List.getElem!_toArray,
    Fn.add_pair_to_block.flatMap_encode32_get! _ _ (by
      unfold rnums_values
      simp only [List.length_map, Array.length_toList]
      have : Bzip2.Oracle.Decompress.Block.Rand.rNums.size = 512 := by decide
      omega),
    show (4 * i + k) / 4 = i by omega,
    show (4 * i + k) % 4 = k by omega,
    Fn.add_pair_to_block.encode32_get! _ _ hk]
  have hs : Bzip2.Oracle.Decompress.Block.Rand.rNums.size = 512 := by decide
  have hi' : i < Bzip2.Oracle.Decompress.Block.Rand.rNums.size := by omega
  simp [rnums_values, hi']

/-- The two decoder tables follow from the unchanged global objects in a
caller memory. The output buffer may be elsewhere in the same allocation as
the input, but cannot be a constant table object when it has positive room. -/
theorem decoder_tables (ext : String → Ptr) (m : Mem)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hc : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)))
    (hr : m[11]? = some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)))
    (hout : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11) :
    Fn.BZ2_bzBuffToBuffDecompress.Table m a
      (globalAddr Globals.all ext "BZ2_crc32Table") 256
      (fun i => (Bzip2.Oracle.Crc.table[i]!).toBitVec) ∧
    Fn.BZ2_bzBuffToBuffDecompress.Table m a
      (globalAddr Globals.all ext "BZ2_rNums") 512
      (fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) := by
  constructor
  · refine ⟨10, 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pos eq; exact (hout pos).1 eq.symm
    · exact Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)
    · exact hc
    · rfl
    · exact (Fn.add_pair_to_block.crcTable_size _).ge
    · intro i hi
      simpa only [Nat.zero_add] using
        Fn.add_pair_to_block.crcTable_entries (globalAddr Globals.all ext) i hi
  · refine ⟨11, 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pos eq; exact (hout pos).2 eq.symm
    · exact Globals.BZ2_rNums.obj (globalAddr Globals.all ext)
    · exact hr
    · rfl
    · exact (rnums_size _).ge
    · intro i hi
      simpa only [Nat.zero_add] using rnums_entries (globalAddr Globals.all ext) i hi

/-- The sort gaps are present whenever the caller has preserved global object 9. -/
theorem incs_table (ext : String → Ptr) (m : Mem)
    (hm : m[9]? = some (Globals.blocksort_incs.obj (globalAddr Globals.all ext))) :
    ∃ b o, globalAddr Globals.all ext "blocksort.c:incs" = .mem b 0 ∧
      m[b]? = some o ∧ o.live = true ∧ 56 ≤ o.bytes.size ∧
      ∀ k < 14, readBytes o.bytes (4 * k) 4 =
        encode 32 (BitVec.ofNat 32 gaps[k]!) := by
  obtain ⟨live, size, entries⟩ := incs_contents ext
  exact ⟨9, _, rfl, hm, live, size, entries⟩

/-- The CRC table is ready for a fresh compressor state after the globals. -/
theorem compressor_crc (ext : String → Ptr) (m : Mem)
    (hm : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext))) :
    Fn.add_pair_to_block.Table (globalAddr Globals.all ext) m
      (m.size + 1) 10 0
      (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := by
  have lt : 10 < m.size := (Array.getElem?_eq_some_iff.mp hm).1
  exact Fn.add_pair_to_block.table_of_obj ext m (m.size + 1) hm (by omega)

/-- The caller's objects follow the library's generated initial globals. -/
def initial (ext : String → Ptr) (caller : Array Obj) : Mem :=
  globalMem Globals.all ext ++ caller

theorem initial_incs (ext : String → Ptr) (caller : Array Obj) :
    (initial ext caller)[9]? =
      some (Globals.blocksort_incs.obj (globalAddr Globals.all ext)) := by
  have h : 9 < (globalMem Globals.all ext).size := by
    simpa only [globalMem, List.size_toArray, List.length_map] using
      (show 9 < Globals.all.length by decide)
  rw [initial, Array.getElem?_append_left h]
  exact incs_object ext

theorem initial_crc (ext : String → Ptr) (caller : Array Obj) :
    (initial ext caller)[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) := by
  have h : 10 < (globalMem Globals.all ext).size := by
    simpa only [globalMem, List.size_toArray, List.length_map] using
      (show 10 < Globals.all.length by decide)
  rw [initial, Array.getElem?_append_left h]
  exact crc_object ext

theorem initial_rnums (ext : String → Ptr) (caller : Array Obj) :
    (initial ext caller)[11]? =
      some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)) := by
  have h : 11 < (globalMem Globals.all ext).size := by
    simpa only [globalMem, List.size_toArray, List.length_map] using
      (show 11 < Globals.all.length by decide)
  rw [initial, Array.getElem?_append_left h]
  exact rnums_object ext

theorem initial_decoder_tables (ext : String → Ptr) (caller : Array Obj)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hout : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11) :
    Fn.BZ2_bzBuffToBuffDecompress.Table (initial ext caller) a
      (globalAddr Globals.all ext "BZ2_crc32Table") 256
      (fun i => (Bzip2.Oracle.Crc.table[i]!).toBitVec) ∧
    Fn.BZ2_bzBuffToBuffDecompress.Table (initial ext caller) a
      (globalAddr Globals.all ext "BZ2_rNums") 512
      (fun i => BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[i]!) :=
  decoder_tables ext _ a (initial_crc ext caller) (initial_rnums ext caller) hout

/-- API arguments and caller memory, apart from the two tables supplied by
`initial_decoder_tables`. -/
structure DecoderInputs (m : Mem) (a : Fn.BZ2_bzBuffToBuffDecompress.Args) : Prop where
  dest_usable : Usable m a.dest
  dest_nonnull : a.dest ≠ .null
  source_usable : Usable m a.source
  source_nonnull : a.source ≠ .null
  dest : 0 < a.room.toNat → a.dest = .mem a.ob a.oo ∧
    Fn.BZ2_decompress.Reg m a.ob a.oo a.room.toNat
  source_size : a.input.size < 2 ^ 32
  source : 0 < a.input.size → a.source = .mem a.ib a.io ∧
    ∃ x, m[a.ib]? = some x ∧ x.live = true ∧ a.io + a.input.size ≤ x.bytes.size
  source_bytes : ∀ k < a.input.size,
    Fn.BZ2_decompress.At m a.ib (a.io + k) [.val (a.input.get! k).toBitVec]
  destLen : Fn.BZ2_decompress.Reg m a.lb a.lo 4
  destLen_aligned : a.lo % 4 = 0
  destLen_value : Fn.BZ2_decompress.At m a.lb a.lo (encode 32 a.room)
  source_apart : ∀ b k, Fn.BZ2_decompress.Bytes a.ib a.io a.input.size b k →
    ¬ Fn.BZ2_decompress.Bytes a.ob a.oo a.room.toNat b k
  destLen_apart : ∀ b k, Fn.BZ2_decompress.Bytes a.lb a.lo 4 b k →
    ¬ Fn.BZ2_decompress.Bytes a.ob a.oo a.room.toNat b k
  tables_apart : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11
  verbosity : a.verbosity = 0 ∨ a.verbosity = 1

/-- Decoder obligations about the destination, length word, and disjoint
ranges. Compression supplies the remaining source obligations below. -/
structure DecoderTargets (m : Mem) (a : Fn.BZ2_bzBuffToBuffDecompress.Args) : Prop where
  dest_usable : Usable m a.dest
  dest_nonnull : a.dest ≠ .null
  dest : 0 < a.room.toNat → a.dest = .mem a.ob a.oo ∧
    Fn.BZ2_decompress.Reg m a.ob a.oo a.room.toNat
  destLen : Fn.BZ2_decompress.Reg m a.lb a.lo 4
  destLen_aligned : a.lo % 4 = 0
  destLen_value : Fn.BZ2_decompress.At m a.lb a.lo (encode 32 a.room)
  source_apart : ∀ b k, Fn.BZ2_decompress.Bytes a.ib a.io a.input.size b k →
    ¬ Fn.BZ2_decompress.Bytes a.ob a.oo a.room.toNat b k
  destLen_apart : ∀ b k, Fn.BZ2_decompress.Bytes a.lb a.lo 4 b k →
    ¬ Fn.BZ2_decompress.Bytes a.ob a.oo a.room.toNat b k
  tables_apart : 0 < a.room.toNat → a.ob ≠ 10 ∧ a.ob ≠ 11
  verbosity : a.verbosity = 0 ∨ a.verbosity = 1

theorem decoder_api (base : Env) (ext : String → Ptr) (caller : Array Obj)
    (hg : base.glob = globalAddr Globals.all ext)
    (n : Nat)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (h : DecoderInputs (initial ext caller) a) :
    Fn.BZ2_bzBuffToBuffDecompress.ApiPre (Library.link base n)
      (initial ext caller) a := by
  obtain ⟨crc, rnums⟩ := initial_decoder_tables ext caller a h.tables_apart
  exact { h with
    crc := by simpa only [Bzip2.Bridge.Linked.link_glob, hg] using crc
    rnums := by simpa only [Bzip2.Bridge.Linked.link_glob, hg] using rnums }

private theorem decoder_api_from (base : Env) (ext : String → Ptr) (m : Mem)
    (hg : base.glob = globalAddr Globals.all ext) (n : Nat)
    (a : Fn.BZ2_bzBuffToBuffDecompress.Args) (h : DecoderInputs m a)
    (hc : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)))
    (hr : m[11]? = some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext))) :
    Fn.BZ2_bzBuffToBuffDecompress.ApiPre (Library.link base n) m a := by
  obtain ⟨crc, rnums⟩ := decoder_tables ext m a hc hr h.tables_apart
  exact { h with
    crc := by simpa only [Bzip2.Bridge.Linked.link_glob, hg] using crc
    rnums := by simpa only [Bzip2.Bridge.Linked.link_glob, hg] using rnums }

/-- The closed decoder theorem from an arbitrary memory that still holds the two generated tables. -/
theorem decompress_closed_from (base : Env) (ext : String → Ptr) (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.fresh base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (m : Mem) (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) m 112)
    (args : DecoderInputs m a)
    (hc : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)))
    (hr : m[11]? = some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)))
    (hroom : ∀ b o, m[b]? = some o →
      base.addr m b + o.bytes.size < 2 ^ 60) :
    ∃ (st : Fn.BZ2_bzBuffToBuffDecompress.Answer) (rv : BitVec 32) (m' : Mem),
      Bzip2.Oracle.Stream.Decompress.run a.small a.input
        [(a.input.size, a.room.toNat)] =
          [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" a.vals).run
        m = .ok (.int 32 (Bits.ofBitVec rv), m') ∧
      Fn.BZ2_bzBuffToBuffDecompress.Post m a st rv m' ∧
      (rv = 0 → ∃ level out rest,
        Bzip2.Spec.Format.readStream .upstream (Bzip2.Spec.Format.bits a.input.data.toList) =
          .ok ((level, out), rest) ∧ out.length ≤ a.room.toNat ∧
        Fn.BZ2_decompress.At m' a.lb a.lo
          (encode 32 (BitVec.ofNat 32 out.length)) ∧
        (out ≠ [] → Fn.BZ2_decompress.At m' a.ob a.oo
          (out.map fun x => .val x.toBitVec))) := by
  let E := Library.link base n
  have pos : 0 < n := by
    have := hn
    unfold Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound at this
    omega
  have hcalls : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase := by
    intro f as hf
    have e : E.call f = base.call f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact Bzip2.Bridge.Linked.call_link_succ base k f (by
        rcases hf with rfl | rfl <;> intro E depth args <;> rfl)
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using congrFun e as |>.trans (hlibc f as hf)
  have place : E.stackPlace = guardedReuse E.addrBase := by
    simpa only [E, Bzip2.Bridge.Linked.link_stackPlace,
      Bzip2.Bridge.Linked.link_addrBase] using hstack
  have small : E.addrBase < 2 ^ 60 := by
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using hb
  have below : ∀ b o, m[b]? = some o →
      E.addr m b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [E, Env.addr, Bzip2.Bridge.Linked.link_addrBase] using hroom b o hm
  have pre : Fn.BZ2_bzBuffToBuffDecompress.Pre E m a :=
    ⟨decoder_api_from base ext m hg n a args hc hr,
      guarded_decoder_heap (2 ^ 60) (by decide) small place hcalls small below⟩
  obtain ⟨st, rv, m', oracle, run, post⟩ :=
    (Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.linked_spec base print n hn).2
      m a hs pre
  refine ⟨st, rv, m', oracle, run, post, fun zero => ?_⟩
  have fin := Fn.BZ2_bzBuffToBuffDecompress.returned_zero (post.value.symm.trans zero)
  rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at oracle
  have eq : (Fn.BZ2_bzBuffToBuffDecompress.call a.small a.input a.room.toNat).1 = st := by
    simp only [List.cons.injEq] at oracle
    exact oracle.2.1
  obtain ⟨level, rest, read⟩ :=
    Fn.BZ2_bzBuffToBuffDecompress.readStream_of_streamEnd a.small a.input a.room.toNat
      (by rw [eq]; exact fin)
  rw [eq] at read
  have len : st.produced.data.toList.length = st.produced.size := Array.length_toList
  refine ⟨level, _, rest, read, by rw [len]; exact post.fits,
    by rw [len]; exact post.length fin, fun ne => post.bytes fun z => ne ?_⟩
  rw [← len] at z
  exact List.eq_nil_of_length_eq_zero z

theorem decompress_closed_from_reuse_live (base : Env) (ext : String → Ptr) (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.reuse base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (m : Mem) (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) m 112)
    (args : DecoderInputs m a)
    (hc : m[10]? = some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)))
    (hr : m[11]? = some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)))
    (hroom : ∀ b o, m[b]? = some o → o.live = true →
      base.addr m b + o.bytes.size < 2 ^ 60) :
    ∃ (st : Fn.BZ2_bzBuffToBuffDecompress.Answer) (rv : BitVec 32) (m' : Mem),
      Bzip2.Oracle.Stream.Decompress.run a.small a.input
        [(a.input.size, a.room.toNat)] =
          [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" a.vals).run
        m = .ok (.int 32 (Bits.ofBitVec rv), m') ∧
      Fn.BZ2_bzBuffToBuffDecompress.Post m a st rv m' ∧
      (rv = 0 → ∃ level out rest,
        Bzip2.Spec.Format.readStream .upstream (Bzip2.Spec.Format.bits a.input.data.toList) =
          .ok ((level, out), rest) ∧ out.length ≤ a.room.toNat ∧
        Fn.BZ2_decompress.At m' a.lb a.lo
          (encode 32 (BitVec.ofNat 32 out.length)) ∧
        (out ≠ [] → Fn.BZ2_decompress.At m' a.ob a.oo
          (out.map fun x => .val x.toBitVec))) := by
  let E := Library.link base n
  have pos : 0 < n := by
    have := hn
    unfold Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound at this
    omega
  have hcalls : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase := by
    intro f as hf
    have e : E.call f = base.call f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact Bzip2.Bridge.Linked.call_link_succ base k f (by
        rcases hf with rfl | rfl <;> intro E depth args <;> rfl)
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using congrFun e as |>.trans (hlibc f as hf)
  have place : E.stackPlace = guardedReuse E.addrBase := by
    simpa only [E, Bzip2.Bridge.Linked.link_stackPlace,
      Bzip2.Bridge.Linked.link_addrBase] using hstack
  have small : E.addrBase < 2 ^ 60 := by
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using hb
  have below : ∀ b o, m[b]? = some o → o.live = true →
      E.addr m b + o.bytes.size < 2 ^ 60 := by
    intro b o hm hl
    simpa only [E, Env.addr, Bzip2.Bridge.Linked.link_addrBase] using hroom b o hm hl
  have pre : Fn.BZ2_bzBuffToBuffDecompress.Pre E m a :=
    ⟨decoder_api_from base ext m hg n a args hc hr,
      guarded_decoder_heap_reuse_live (2 ^ 60) (by decide) small place hcalls below⟩
  obtain ⟨st, rv, m', oracle, run, post⟩ :=
    (Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.linked_spec base print n hn).2
      m a hs pre
  refine ⟨st, rv, m', oracle, run, post, fun zero => ?_⟩
  have fin := Fn.BZ2_bzBuffToBuffDecompress.returned_zero (post.value.symm.trans zero)
  rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at oracle
  have eq : (Fn.BZ2_bzBuffToBuffDecompress.call a.small a.input a.room.toNat).1 = st := by
    simp only [List.cons.injEq] at oracle
    exact oracle.2.1
  obtain ⟨level, rest, read⟩ :=
    Fn.BZ2_bzBuffToBuffDecompress.readStream_of_streamEnd a.small a.input a.room.toNat
      (by rw [eq]; exact fin)
  rw [eq] at read
  have len : st.produced.data.toList.length = st.produced.size := Array.length_toList
  refine ⟨level, _, rest, read, by rw [len]; exact post.fits,
    by rw [len]; exact post.length fin, fun ne => post.bytes fun z => ne ?_⟩
  rw [← len] at z
  exact List.eq_nil_of_length_eq_zero z

theorem decompress_closed (base : Env) (ext : String → Ptr) (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.fresh base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 112)
    (args : DecoderInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60) :
    ∃ (st : Fn.BZ2_bzBuffToBuffDecompress.Answer) (rv : BitVec 32) (m' : Mem),
      Bzip2.Oracle.Stream.Decompress.run a.small a.input
        [(a.input.size, a.room.toNat)] =
          [{ status := .ok, allocs := 1 }, st, { status := .ok, allocs := 0 }] ∧
      ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" a.vals).run
        (initial ext caller) = .ok (.int 32 (Bits.ofBitVec rv), m') ∧
      Fn.BZ2_bzBuffToBuffDecompress.Post (initial ext caller) a st rv m' ∧
      (rv = 0 → ∃ level out rest,
        Bzip2.Spec.Format.readStream .upstream (Bzip2.Spec.Format.bits a.input.data.toList) =
          .ok ((level, out), rest) ∧ out.length ≤ a.room.toNat ∧
        Fn.BZ2_decompress.At m' a.lb a.lo
          (encode 32 (BitVec.ofNat 32 out.length)) ∧
        (out ≠ [] → Fn.BZ2_decompress.At m' a.ob a.oo
          (out.map fun x => .val x.toBitVec))) := by
  let E := Library.link base n
  have pos : 0 < n := by
    have := hn
    unfold Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound at this
    omega
  have hcalls : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase := by
    intro f as hf
    have e : E.call f = base.call f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact Bzip2.Bridge.Linked.call_link_succ base k f (by
        rcases hf with rfl | rfl <;> intro E depth args <;> rfl)
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using congrFun e as |>.trans (hlibc f as hf)
  have place : E.stackPlace = guardedReuse E.addrBase := by
    simpa only [E, Bzip2.Bridge.Linked.link_stackPlace,
      Bzip2.Bridge.Linked.link_addrBase] using hstack
  have small : E.addrBase < 2 ^ 60 := by
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using hb
  have below : ∀ b o, (initial ext caller)[b]? = some o →
      E.addr (initial ext caller) b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [E, Env.addr, Bzip2.Bridge.Linked.link_addrBase] using hroom b o hm
  have pre : Fn.BZ2_bzBuffToBuffDecompress.Pre E (initial ext caller) a :=
    ⟨decoder_api base ext caller hg n a args,
      guarded_decoder_heap (2 ^ 60) (by decide) small place hcalls small below⟩
  obtain ⟨st, rv, m', oracle, run, post⟩ :=
    (Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.linked_spec base print n hn).2
      (initial ext caller) a hs pre
  refine ⟨st, rv, m', oracle, run, post, fun zero => ?_⟩
  have fin := Fn.BZ2_bzBuffToBuffDecompress.returned_zero (post.value.symm.trans zero)
  rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at oracle
  have eq : (Fn.BZ2_bzBuffToBuffDecompress.call a.small a.input a.room.toNat).1 = st := by
    simp only [List.cons.injEq] at oracle
    exact oracle.2.1
  obtain ⟨level, rest, read⟩ :=
    Fn.BZ2_bzBuffToBuffDecompress.readStream_of_streamEnd a.small a.input a.room.toNat
      (by rw [eq]; exact fin)
  rw [eq] at read
  have len : st.produced.data.toList.length = st.produced.size := Array.length_toList
  refine ⟨level, _, rest, read, by rw [len]; exact post.fits,
    by rw [len]; exact post.length fin, fun ne => post.bytes fun z => ne ?_⟩
  rw [← len] at z
  exact List.eq_nil_of_length_eq_zero z

/-- A format-valid first stream fits in one linked buffer decompression call
when its decoded bytes fit in the destination. -/
theorem decompress_closed_ok (base : Env) (ext : String → Ptr) (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.fresh base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 112)
    (args : DecoderInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60)
    (level : Nat) (out : List UInt8) (rest : List Bool)
    (hread : Bzip2.Spec.Format.readStream .upstream
      (Bzip2.Spec.Format.bits a.input.data.toList) = .ok ((level, out), rest))
    (hfit : out.length ≤ a.room.toNat) :
    ∃ (m' : Mem),
      ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" a.vals).run
        (initial ext caller) = .ok (.int 32 (Bits.ofBitVec (0 : BitVec 32)), m') ∧
      Fn.BZ2_decompress.At m' a.lb a.lo (encode 32 (BitVec.ofNat 32 out.length)) ∧
      (out ≠ [] → Fn.BZ2_decompress.At m' a.ob a.oo
        (out.map fun x => .val x.toBitVec)) := by
  obtain ⟨decoded, used, hdecode, hbytes⟩ :=
    Bzip2.Proofs.Stdio.decompressStream_of_readStream a.input level out rest hread
  have hsize : decoded.size = out.length := by
    have e := congrArg List.length hbytes
    simpa only [Array.length_toList, ← ByteArray.size_data] using e
  obtain ⟨step, hstep, hend, hproduced⟩ :=
    Bzip2.Proofs.Stdio.OneCall.one_call_decodes a.small a.input decoded used a.room.toNat
      hdecode (by rw [hsize]; exact hfit)
  obtain ⟨st, rv, m', horacle, hrun, post, _⟩ :=
    decompress_closed base ext other hg hb hstack hlibc print n hn caller a hs args hroom
  have hst : st = step := by
    rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at horacle
    simp only [List.cons.injEq] at horacle
    have heq := horacle.2.1
    rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at hstep
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hstep
    exact heq.symm.trans hstep
  have endst : st.status = .streamEnd := by simpa only [hst] using hend
  have zero : rv = 0 := by rw [post.value, Fn.BZ2_bzBuffToBuffDecompress.returned, endst]
  refine ⟨m', by simpa only [zero] using hrun, ?_, ?_⟩
  · rw [← hsize, ← hproduced, ← hst]
    exact post.length endst
  · intro ne
    have positive : st.produced.size ≠ 0 := by
      rw [hst, hproduced, hsize]
      intro z
      exact ne (List.eq_nil_of_length_eq_zero z)
    simpa only [hst, hproduced, hbytes, Fn.BZ2_bzDecompress.bytesOf] using post.bytes positive

/-- Buffer arguments for compression, with the library tables supplied by
`initial` rather than assumed of the caller. -/
structure CompressorInputs (m : Mem) (a : Fn.BZ2_bzBuffToBuffCompress.Args) : Prop where
  valid : Fn.BZ2_bzBuffToBuffCompress.bad a.dest a.len.ptr a.src a.level a.v a.wf = false
  quiet : a.v.toInt < 2
  dest : Usable m a.dest
  src : Usable m a.src
  length : Fn.BZ2_bzBuffToBuffCompress.Length m a.len a.cap
  in_lt : a.input.size < 2 ^ 32
  out_lt : a.cap < 2 ^ 32
  inp : 0 < a.input.size → a.src = a.buf.inp.ptr ∧
    ∃ o, m[a.buf.inp.block]? = some o ∧ o.live = true ∧
      a.buf.inp.offset + a.input.size ≤ o.bytes.size ∧
      ∀ i < a.input.size, o.bytes[a.buf.inp.offset + i]! = .val (a.input[i]!).toBitVec
  out : 0 < a.cap → a.dest = a.buf.out.ptr ∧
    ∃ o, m[a.buf.out.block]? = some o ∧ o.live = true ∧ o.writable = true ∧
      a.buf.out.offset + a.cap ≤ o.bytes.size
  apart : 0 < a.input.size → 0 < a.cap → a.buf.inp.block = a.buf.out.block →
    a.buf.inp.offset + a.input.size ≤ a.buf.out.offset ∨
      a.buf.out.offset + a.cap ≤ a.buf.inp.offset
  len_out : 0 < a.cap → a.len.block = a.buf.out.block →
    a.len.offset + 4 ≤ a.buf.out.offset ∨ a.buf.out.offset + a.cap ≤ a.len.offset
  crc_at : a.crc.block = 10 ∧ a.crc.offset = 0
  tables_apart : 0 < a.cap → a.buf.out.block ≠ 10 ∧ a.buf.out.block ≠ 9
  output_caller : Globals.all.length ≤ a.buf.out.block
  length_caller : Globals.all.length ≤ a.len.block

/-- Any caller object outside the output and length blocks survives compression
with the same bytes and metadata. This includes a third buffer prepared for a
subsequent decompression call. -/
theorem compress_post_untouched {m v : Mem} {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    {b : Nat} (hout : b ≠ a.buf.out.block) (hlen : b ≠ a.len.block)
    {x : Obj} (hx : m[b]? = some x) : v[b]? = some x := by
  obtain ⟨bs, get, size, same⟩ := post.frame b x hx
  have eq : bs = x.bytes := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < bs.size
    · have hi' : i < x.bytes.size := by omega
      have e := same i hi (fun h => hout h.1) (fun h => hlen h.2.1)
      simpa only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi',
        Option.some.injEq, getElem!_pos bs i hi, getElem!_pos x.bytes i hi'] using e
    · have hi' : ¬ i < x.bytes.size := by omega
      rw [Array.getElem?_eq_none (by omega : bs.size ≤ i),
        Array.getElem?_eq_none (by omega : x.bytes.size ≤ i)]
  simpa only [eq] using get

/-- Readable bytes in an untouched caller object remain available to the decoder. -/
theorem compress_post_untouched_at {m v : Mem} {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    {b off : Nat} {bs : List Byte}
    (hout : b ≠ a.buf.out.block) (hlen : b ≠ a.len.block)
    (hat : Fn.BZ2_decompress.At m b off bs) : Fn.BZ2_decompress.At v b off bs := by
  obtain ⟨x, hx, size, bytes⟩ := hat
  exact ⟨x, compress_post_untouched post hout hlen hx, size, bytes⟩

/-- The space in an untouched third buffer survives the first call. -/
theorem compress_post_untouched_reg {m v : Mem} {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    {b off count : Nat}
    (hout : b ≠ a.buf.out.block) (hlen : b ≠ a.len.block)
    (hreg : Fn.BZ2_decompress.Reg m b off count) :
    Fn.BZ2_decompress.Reg v b off count := by
  obtain ⟨x, hx, live, writable, size⟩ := hreg
  exact ⟨x, compress_post_untouched post hout hlen hx, live, writable, size⟩

/-- A pointer into an untouched caller object remains usable after compression. -/
theorem compress_post_untouched_usable {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    {b off : Nat} (hout : b ≠ a.buf.out.block) (hlen : b ≠ a.len.block)
    (hu : Usable m (.mem b off)) : Usable v (.mem b off) := by
  obtain ⟨x, hx, live⟩ := hu
  exact ⟨x, compress_post_untouched post hout hlen hx, live⟩

/-- Compression preserves the address layout through every original caller
object, including objects whose bytes it writes. -/
theorem compress_post_old_top {m v : Mem} {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (base k : Nat) (hk : k ≤ m.size) :
    Mem.top base v k = Mem.top base m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k < m.size := hk
    have hx : m[k]? = some m[k]! := by simp [lt]
    obtain ⟨bs, hv, sz, _⟩ := post.frame k m[k]! hx
    have top := ih (Nat.le_of_lt lt)
    simp only [Mem.top, hv, hx, sz, top]

/-- An original caller object keeps its address even when compression changes
its output or length bytes. -/
theorem compress_post_old_addr {E : Env} {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    {b : Nat} {x : Obj} (hx : m[b]? = some x) :
    E.addr v b = E.addr m b := by
  obtain ⟨bs, hv, _, _⟩ := post.frame b x hx
  have hb : b ≤ m.size := (Nat.le_of_lt (Mem.mem_lt_size hx))
  simp only [Env.addr, Mem.addrOf, hv, hx,
    compress_post_old_top post E.addrBase b hb]

/-- The address bound on each original caller object survives compression.
The newly allocated objects require a separate bound. -/
theorem compress_post_old_below {E : Env} {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (B : Nat) (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < B)
    {b : Nat} {o : Obj} (hb : b < m.size) (hv : v[b]? = some o) :
    E.addr v b + o.bytes.size < B := by
  have hx : m[b]? = some m[b]! := by simp [hb]
  obtain ⟨bs, hv', sz, _⟩ := post.frame b m[b]! hx
  rw [hv] at hv'
  have ho : o = { m[b]! with bytes := bs } := Option.some.inj hv'
  subst o
  rw [compress_post_old_addr (E := E) post hx]
  simpa only [Obj.bytes, sz] using hroom b m[b]! hx

/-- To retain the address bound after compression, it suffices to bound the
objects allocated during that call. -/
theorem compress_post_below_of_new {E : Env} {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (B : Nat) (hroom : ∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < B)
    (hnew : ∀ b o, m.size ≤ b → v[b]? = some o → E.addr v b + o.bytes.size < B) :
    ∀ b o, v[b]? = some o → E.addr v b + o.bytes.size < B := by
  intro b o hv
  rcases Nat.lt_or_ge b m.size with old | new
  · exact compress_post_old_below post B hroom old hv
  · exact hnew b o new hv

/-- A compressor call preserves the address bound of each object it receives,
including its stream and four heap allocations. This isolates the additional
dead objects that a callee may append while the call runs. -/
theorem compress_done_initial_objects_below {E : Env} {m t u : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    (done : Fn.BZ2_bzBuffToBuffCompress.Done E m a t u)
    (B : Nat)
    (below : ∀ b o, t[b]? = some o → E.addr t b + o.bytes.size < B)
    {b : Nat} {o : Obj} (hb : b < m.size + 5) (hu : u[b]? = some o) :
    E.addr u b + o.bytes.size < B := by
  have ht : b < t.size := by simpa only [done.size] using hb
  have hx : t[b]? = some t[b]! := by simp [ht]
  obtain ⟨bs, hu', size⟩ := done.grown.old b _ hx
  rw [hu] at hu'
  have eq : o = { t[b]! with bytes := bs } := Option.some.inj hu'
  subst o
  have addr := Fn.handle_compress.addrOf_grown done.grown E.addrBase ht
  simpa only [Env.addr, Obj.bytes, size, addr] using below b _ hx

/-- A valid compressed stream has a header, so its output is nonempty. -/
theorem valid_compression_nonempty {level : Nat} {input output : List UInt8}
    (h : Bzip2.Spec.Format.ValidCompression level input output) : output ≠ [] := by
  intro empty
  obtain ⟨_, _, read⟩ := h
  rw [empty] at read
  have nil_read : Bzip2.Spec.Format.readStream .upstream [] = .error .eof := by
    decide +kernel
  simp [Bzip2.Spec.Format.bits, nil_read] at read

theorem valid_compression_size_pos {level : Nat} {input : List UInt8}
    {output : ByteArray}
    (h : Bzip2.Spec.Format.ValidCompression level input output.data.toList) :
    0 < output.size := by
  have ne := valid_compression_nonempty h
  by_contra hz
  have empty : output.data.toList = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [Array.length_toList, ByteArray.size] using (show output.size = 0 by omega)
  exact ne empty

/-- The compressor only changes its caller's output and length objects, so the
three earlier global table objects retain their initial bytes and metadata. -/
theorem compress_global_unchanged {m v : Mem} {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (args : CompressorInputs m a) {b : Nat} (hb : b < Globals.all.length)
    {x : Obj} (hx : m[b]? = some x) : v[b]? = some x := by
  have neout : b ≠ a.buf.out.block := by
    have h := args.output_caller
    omega
  have nelen : b ≠ a.len.block := by
    have h := args.length_caller
    omega
  exact compress_post_untouched post neout nelen hx

/-- A compressor's reported output remains in the caller's live buffer, and
each reported byte is available as a decoder source byte. -/
theorem compress_post_source {m v : Mem} {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (args : CompressorInputs m a) (nonempty : 0 < r.produced.size) :
    ∃ x, v[a.buf.out.block]? = some x ∧ x.live = true ∧
      a.buf.out.offset + r.produced.size ≤ x.bytes.size ∧
      r.produced.size < 2 ^ 32 ∧ Usable v a.buf.out.ptr ∧
      ∀ k < r.produced.size,
        Fn.BZ2_decompress.At v a.buf.out.block (a.buf.out.offset + k)
          [.val r.produced.data.toList[k]!.toBitVec] := by
  have fits := post.fits
  have outlt := args.out_lt
  have cap : 0 < a.cap := by omega
  obtain ⟨_, x, hx, live, _, room⟩ := args.out cap
  obtain ⟨bs, hv, size, _⟩ := post.frame a.buf.out.block x hx
  have limit : a.buf.out.offset + r.produced.size ≤ bs.size := by omega
  refine ⟨{ x with bytes := bs }, hv, live, by simpa using limit, by omega, ?_, ?_⟩
  · change ∃ obj, v[a.buf.out.block]? = some obj ∧ obj.live = true
    exact ⟨_, hv, live⟩
  · intro k hk
    obtain ⟨y, hy, byte⟩ := post.bytes k hk
    rw [hv] at hy
    cases Option.some.inj hy
    refine ⟨{ x with bytes := bs }, hv, by simp; omega, ?_⟩
    intro j hj
    have zero : j = 0 := by simp at hj; omega
    subst j
    simpa using byte

/-- The compressed output supplies the decoder's source pointer, size, and
bytes when the decoder points into that output buffer. -/
theorem compress_post_decoder_source {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (args : CompressorInputs m a)
    (d : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hinput : d.input = r.produced)
    (hptr : d.source = a.buf.out.ptr)
    (hblock : d.ib = a.buf.out.block)
    (hoff : d.io = a.buf.out.offset)
    (nonempty : 0 < r.produced.size) :
    Usable v d.source ∧ d.source ≠ .null ∧ d.input.size < 2 ^ 32 ∧
    (0 < d.input.size → d.source = .mem d.ib d.io ∧
      ∃ x, v[d.ib]? = some x ∧ x.live = true ∧
        d.io + d.input.size ≤ x.bytes.size) ∧
    (∀ k < d.input.size,
      Fn.BZ2_decompress.At v d.ib (d.io + k)
        [.val (d.input.get! k).toBitVec]) := by
  obtain ⟨x, hx, live, room, size, usable, bytes⟩ :=
    compress_post_source post args nonempty
  refine ⟨by simpa only [hptr] using usable,
    by simp [hptr, Fn.BZ2_bzCompressEnd.Address.ptr],
    by simpa only [hinput] using size, ?_, ?_⟩
  · intro _
    refine ⟨?_, x, ?_, live, ?_⟩
    · simpa only [hptr, hblock, hoff] using
        (show a.buf.out.ptr = .mem a.buf.out.block a.buf.out.offset from rfl)
    · simpa only [hblock] using hx
    · simpa only [hoff, hinput] using room
  · intro k hk
    have kr : k < r.produced.size := by simpa only [hinput] using hk
    have ht := bytes k kr
    rw [Fn.BZ2_compressBlock.get_block r.produced k kr] at ht
    simpa only [hblock, hoff, hinput] using ht

theorem decoder_inputs_of_compress {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (args : CompressorInputs m a)
    (d : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hinput : d.input = r.produced)
    (hptr : d.source = a.buf.out.ptr)
    (hblock : d.ib = a.buf.out.block)
    (hoff : d.io = a.buf.out.offset)
    (nonempty : 0 < r.produced.size)
    (target : DecoderTargets v d) : DecoderInputs v d := by
  obtain ⟨usable, nonnull, size, source, bytes⟩ :=
    compress_post_decoder_source post args d hinput hptr hblock hoff nonempty
  exact ⟨target.dest_usable, target.dest_nonnull, usable, nonnull, target.dest,
    size, source, bytes, target.destLen, target.destLen_aligned,
    target.destLen_value, target.source_apart, target.destLen_apart,
    target.tables_apart, target.verbosity⟩

/-- A third buffer and its length word remain ready for decompression when
neither object is written by compression. -/
theorem compress_post_decoder_targets {m v : Mem}
    {a : Fn.BZ2_bzBuffToBuffCompress.Args}
    {r : Fn.BZ2_bzBuffToBuffCompress.Report}
    (post : Fn.BZ2_bzBuffToBuffCompress.Post m a r v)
    (d : Fn.BZ2_bzBuffToBuffDecompress.Args)
    (target : DecoderTargets m d)
    (hdest : d.dest = .mem d.ob d.oo)
    (hout : d.ob ≠ a.buf.out.block) (hlen : d.ob ≠ a.len.block)
    (hwordout : d.lb ≠ a.buf.out.block) (hwordlen : d.lb ≠ a.len.block) :
    DecoderTargets v d := by
  refine ⟨?_, target.dest_nonnull, ?_, ?_, target.destLen_aligned, ?_,
    target.source_apart, target.destLen_apart, target.tables_apart, target.verbosity⟩
  · have hu := target.dest_usable
    rw [hdest] at hu ⊢
    exact compress_post_untouched_usable post hout hlen hu
  · intro pos
    obtain ⟨eq, reg⟩ := target.dest pos
    exact ⟨eq, compress_post_untouched_reg post hout hlen reg⟩
  · exact compress_post_untouched_reg post hwordout hwordlen target.destLen
  · exact compress_post_untouched_at post hwordout hwordlen target.destLen_value

theorem sample_inputs :
    CompressorInputs
      (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller) sampleCompress ∧
    DecoderInputs
      (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller) sampleDecompress := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide +kernel | simp [sampleCompress]
    all_goals first
      | exact ⟨sampleCaller[1]!, by simpa only [initial] using sample_out_obj, rfl⟩
      | exact ⟨sampleCaller[2]!, by simpa only [initial] using sample_src_obj, rfl⟩
      | exact ⟨rfl, sampleCaller[0]!, by simpa only [initial] using sample_len_obj,
          rfl, rfl, by decide, by decide +kernel⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide +kernel | simp [sampleDecompress]
    all_goals first
      | exact ⟨sampleCaller[1]!, by simpa only [initial] using sample_out_obj, rfl⟩
      | exact ⟨sampleCaller[2]!, by simpa only [initial] using sample_src_obj, rfl⟩
      | exact ⟨sampleCaller[0]!, by simpa only [initial] using sample_len_obj,
          rfl, rfl, by decide⟩
      | (intro b k h; simp [Fn.BZ2_decompress.Bytes] at h ⊢)
      | simpa [initial, sampleDecompress, encode] using sample_len_at

theorem sample_stack (n : Nat) :
    StackRoom (Library.link Bzip2.Bridge.Stdio.base n)
      (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller) 5408 := by
  simp only [StackRoom, Bzip2.Bridge.Linked.link_stack]
  decide +kernel

theorem sample_room :
    ∀ b o, (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller)[b]? = some o →
      Bzip2.Bridge.Stdio.base.addr
        (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller) b + o.bytes.size <
        2 ^ 60 := by
  let m := initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller
  have hs : m.size = 50 := by decide +kernel
  have hc : ∀ b : Fin 50,
      Bzip2.Bridge.Stdio.base.addr m b.val + (m[b.val]!).bytes.size < 2 ^ 60 := by
    decide +kernel
  intro b o ho
  have hb : b < 50 := by
    have := (Array.getElem?_eq_some_iff.mp ho).1
    have hsize : (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller).size = 50 := hs
    omega
  have hbm : b < m.size := by omega
  change m[b]? = some o at ho
  have hval : m[b]! = o := by
    simpa only [Array.getElem?_eq_getElem hbm,
      getElem!_pos m b hbm, Option.some.injEq] using ho
  simpa only [hval] using hc ⟨b, hb⟩

private def sampleN : Nat :=
  max Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound
    Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound

/-- Concrete empty buffers and the stdio environment satisfy all premises of
both closed buffer calls at one common library depth. -/
theorem sample_closed_premises :
    let E := Bzip2.Bridge.Stdio.base
    let ext := Bzip2.Bridge.Stdio.Model.stdVar
    let m := initial ext sampleCaller
    E.glob = globalAddr Globals.all ext ∧
    E.addrBase < 2 ^ 60 ∧
    E.stackPlace = guardedReuse E.addrBase ∧
    (∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase)
        Bzip2.Bridge.Stdio.Model.call f args E.addrBase) ∧
    Fn.BZ2_decompress.Fprintf E ∧
    Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ sampleN ∧
    Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ sampleN ∧
    StackRoom (Library.link E sampleN) m 5408 ∧
    StackRoom (Library.link E sampleN) m 112 ∧
    CompressorInputs m sampleCompress ∧ DecoderInputs m sampleDecompress ∧
    (∀ b o, m[b]? = some o → E.addr m b + o.bytes.size < 2 ^ 60) := by
  obtain ⟨hg, hb, hp, hc, hf⟩ := stdio_base_facts
  obtain ⟨hcomp, hdecomp⟩ := sample_inputs
  have hstack := sample_stack sampleN
  have hstack' : StackRoom (Library.link Bzip2.Bridge.Stdio.base sampleN)
      (initial Bzip2.Bridge.Stdio.Model.stdVar sampleCaller) 112 := by
    unfold StackRoom at *
    omega
  exact ⟨hg, hb, hp, hc, hf, Nat.le_max_left _ _, Nat.le_max_right _ _,
    hstack, hstack', hcomp, hdecomp, sample_room⟩

private theorem round_base_facts :
    roundBase.glob = globalAddr Globals.all Bzip2.Bridge.Stdio.Model.stdVar ∧
    roundBase.addrBase < 2 ^ 60 ∧
    roundBase.stackPlace = guardedReuse roundBase.addrBase ∧
    (∀ f args, f = "malloc" ∨ f = "free" →
      roundBase.call f args = Libc.extAt (Placement.reuse roundBase.addrBase)
        Bzip2.Bridge.Stdio.Model.call f args roundBase.addrBase) ∧
    Fn.BZ2_decompress.Fprintf roundBase := by
  refine ⟨rfl, by decide, rfl, ?_, ?_⟩
  · intro f args hf
    rcases hf with rfl | rfl <;> rfl
  · intro args m _
    exact ⟨0, rfl⟩

private theorem round_inputs :
    CompressorInputs (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller)
      roundCompress ∧
    ∀ r, DecoderTargets (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller)
      (roundDecoder r) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | decide +kernel | simp [roundCompress, sampleCompress]
    all_goals first
      | exact ⟨roundCaller[1]!, by decide +kernel, rfl⟩
      | exact ⟨roundCaller[2]!, by decide +kernel, rfl⟩
      | exact ⟨rfl, roundCaller[0]!, by decide +kernel,
          rfl, rfl, by decide, by decide +kernel⟩
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [roundDecoder, sampleDecompress, roundCompress, sampleCompress]
    · exact ⟨roundCaller[4]!, by decide +kernel, rfl⟩
    · decide
    · intro _
      refine ⟨rfl, roundCaller[4]!, by decide +kernel, rfl, rfl, by decide⟩
    · exact ⟨roundCaller[3]!, by decide +kernel, rfl, rfl, by decide⟩
    · refine ⟨roundCaller[3]!, by decide +kernel, by decide +kernel, ?_⟩
      intro k hk
      have h4 : k < 4 := by simpa [encode] using hk
      interval_cases k <;> decide +kernel
    · intro b k h
      simp [Fn.BZ2_decompress.Bytes, roundDecoder, sampleDecompress] at h ⊢
      omega
    · intro b k h
      simp [Fn.BZ2_decompress.Bytes, roundDecoder, sampleDecompress] at h ⊢
      omega
    · decide
    · exact Or.inl rfl

private theorem round_room :
    ∀ b o, (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller)[b]? = some o →
      roundBase.addr (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller) b +
        o.bytes.size < 2 ^ 60 := by
  let m := initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller
  have hs : m.size = 52 := by decide +kernel
  have hc : ∀ b : Fin 52,
      roundBase.addr m b.val + (m[b.val]!).bytes.size < 2 ^ 60 := by
    decide +kernel
  intro b o ho
  have hb : b < 52 := by
    have := (Array.getElem?_eq_some_iff.mp ho).1
    have hsize : (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller).size = 52 := hs
    omega
  have hbm : b < m.size := by omega
  change m[b]? = some o at ho
  have hval : m[b]! = o := by
    simpa only [Array.getElem?_eq_getElem hbm,
      getElem!_pos m b hbm, Option.some.injEq] using ho
  simpa only [hval] using hc ⟨b, hb⟩

theorem compressor_api (base : Env) (ext : String → Ptr) (caller : Array Obj)
    (hg : base.glob = globalAddr Globals.all ext) (n : Nat)
    (a : Fn.BZ2_bzBuffToBuffCompress.Args)
    (h : CompressorInputs (initial ext caller) a) :
    Fn.BZ2_bzBuffToBuffCompress.Api (Library.link base n) (initial ext caller) a := by
  let E := Library.link base n
  have crc := compressor_crc ext (initial ext caller) (initial_crc ext caller)
  have incs := incs_table ext (initial ext caller) (initial_incs ext caller)
  refine { h with crc := ?_, incs := ?_, tables := ?_ }
  · refine ⟨Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext), ?_⟩
    simpa only [E, Bzip2.Bridge.Linked.link_glob, hg, h.crc_at.1,
      h.crc_at.2] using crc
  · simpa only [E, Bzip2.Bridge.Linked.link_glob, hg] using incs
  · intro pos
    refine ⟨?_, ?_⟩
    · simpa only [h.crc_at.1] using (h.tables_apart pos).1
    · intro g d eq
      have e : (Ptr.mem 9 0) = .mem g d := by
        simpa only [E, Bzip2.Bridge.Linked.link_glob, hg,
          (table_addresses ext).1] using eq
      cases e
      exact (h.tables_apart pos).2

/-- A linked buffer compression call, with the generated globals and the
default allocator, produces a valid bzip2 stream whenever it returns `BZ_OK`. -/
theorem compress_closed (base : Env) (ext : String → Ptr)
    (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.fresh base.addrBase) other f args base.addrBase)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffCompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 5408)
    (args : CompressorInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60) :
    ∃ (r : Fn.BZ2_bzBuffToBuffCompress.Report) (v : Mem),
      Bzip2.Oracle.Stream.Compress.run a.level.toNat a.wf.toNat a.input
        [(.finish, a.input.size, a.cap)] =
          [{ status := .ok, allocs := 4 }, r, { status := .ok, allocs := 0 }] ∧
      ((Library.link base n).call "BZ2_bzBuffToBuffCompress" a.vals).run
        (initial ext caller) = .ok (.int 32 (Fn.BZ2_bzBuffToBuffCompress.result r.status), v) ∧
      Fn.BZ2_bzBuffToBuffCompress.Post (initial ext caller) a r v ∧
      (Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 → r.status = .streamEnd ∧
        Bzip2.Spec.Format.ValidCompression a.level.toNat a.input.data.toList
          r.produced.data.toList) := by
  let E := Library.link base n
  have pos : 0 < n := by
    have := hn
    unfold Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound at this
    omega
  have hcalls : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.fresh E.addrBase) other f args E.addrBase := by
    intro f as hf
    have e : E.call f = base.call f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact Bzip2.Bridge.Linked.call_link_succ base k f (by
        rcases hf with rfl | rfl <;> intro env depth args <;> rfl)
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using
      (congrFun e as).trans (hlibc f as hf)
  have place : E.stackPlace = guardedReuse E.addrBase := by
    simpa only [E, Bzip2.Bridge.Linked.link_stackPlace,
      Bzip2.Bridge.Linked.link_addrBase] using hstack
  have small : E.addrBase < 2 ^ 60 := by
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using hb
  have below : ∀ b o, (initial ext caller)[b]? = some o →
      E.addr (initial ext caller) b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [E, Env.addr, Bzip2.Bridge.Linked.link_addrBase] using hroom b o hm
  have api := compressor_api base ext caller hg n a args
  have heap := guarded_compressor_heap place hcalls small below
  have fit : Fn.BZ2_bzBuffToBuffCompress.Fits E (initial ext caller) := by
    intro t reached size u grown
    rw [place]
    exact guarded_fits (by omega : E.addrBase + 256 < 2 ^ 64) u
  have pre : Fn.BZ2_bzBuffToBuffCompress.Pre E (initial ext caller) a :=
    ⟨api, heap, fit⟩
  exact (Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.linked_spec base
    (by intro m; rw [hstack]; exact guarded_fits (by omega) m) n hn).2
      (initial ext caller) a hs pre

theorem compress_closed_reuse (base : Env) (ext : String → Ptr)
    (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.reuse base.addrBase) other f args base.addrBase)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffCompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 5408)
    (args : CompressorInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60) :
    ∃ (r : Fn.BZ2_bzBuffToBuffCompress.Report) (v : Mem),
      Bzip2.Oracle.Stream.Compress.run a.level.toNat a.wf.toNat a.input
        [(.finish, a.input.size, a.cap)] =
          [{ status := .ok, allocs := 4 }, r, { status := .ok, allocs := 0 }] ∧
      ((Library.link base n).call "BZ2_bzBuffToBuffCompress" a.vals).run
        (initial ext caller) = .ok (.int 32 (Fn.BZ2_bzBuffToBuffCompress.result r.status), v) ∧
      Fn.BZ2_bzBuffToBuffCompress.Post (initial ext caller) a r v ∧
      (Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 → r.status = .streamEnd ∧
        Bzip2.Spec.Format.ValidCompression a.level.toNat a.input.data.toList
          r.produced.data.toList) := by
  let E := Library.link base n
  have pos : 0 < n := by
    have := hn
    unfold Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound at this
    omega
  have hcalls : ∀ f args, f = "malloc" ∨ f = "free" →
      E.call f args = Libc.extAt (Placement.reuse E.addrBase) other f args E.addrBase := by
    intro f as hf
    have e : E.call f = base.call f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact Bzip2.Bridge.Linked.call_link_succ base k f (by
        rcases hf with rfl | rfl <;> intro env depth args <;> rfl)
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using
      (congrFun e as).trans (hlibc f as hf)
  have place : E.stackPlace = guardedReuse E.addrBase := by
    simpa only [E, Bzip2.Bridge.Linked.link_stackPlace,
      Bzip2.Bridge.Linked.link_addrBase] using hstack
  have small : E.addrBase < 2 ^ 60 := by
    simpa only [E, Bzip2.Bridge.Linked.link_addrBase] using hb
  have below : ∀ b o, (initial ext caller)[b]? = some o →
      E.addr (initial ext caller) b + o.bytes.size < 2 ^ 60 := by
    intro b o hm
    simpa only [E, Env.addr, Bzip2.Bridge.Linked.link_addrBase] using hroom b o hm
  have api := compressor_api base ext caller hg n a args
  have heap := guarded_compressor_heap_reuse place hcalls small below
  have fit : Fn.BZ2_bzBuffToBuffCompress.Fits E (initial ext caller) := by
    intro t reached size u grown
    rw [place]
    exact guarded_fits (by omega : E.addrBase + 256 < 2 ^ 64) u
  have pre : Fn.BZ2_bzBuffToBuffCompress.Pre E (initial ext caller) a :=
    ⟨api, heap, fit⟩
  exact (Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.linked_spec base
    (by intro m; rw [hstack]; exact guarded_fits (by omega) m) n hn).2
      (initial ext caller) a hs pre

/-- After a successful linked compression call, the bytes written to the
caller output are a complete stream that the one-stream Oracle decodes back
to the input. This supplies the stream and memory facts for a later sequential
call theorem. -/
theorem compress_roundtrip_stream (base : Env) (ext : String → Ptr)
    (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.fresh base.addrBase) other f args base.addrBase)
    (n : Nat) (hn : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffCompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 5408)
    (args : CompressorInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60) :
    ∃ (r : Fn.BZ2_bzBuffToBuffCompress.Report) (v : Mem),
      ((Library.link base n).call "BZ2_bzBuffToBuffCompress" a.vals).run
        (initial ext caller) =
          .ok (.int 32 (Fn.BZ2_bzBuffToBuffCompress.result r.status), v) ∧
      Fn.BZ2_bzBuffToBuffCompress.Post (initial ext caller) a r v ∧
      (Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
        ∃ out used, Bzip2.Oracle.decompressStream r.produced = .ok (out, used) ∧
          out.data.toList = a.input.data.toList ∧
          Fn.BZ2_bzBuffToBuffCompress.Length v a.len r.produced.size ∧
          ∀ i < r.produced.size, ∃ x, v[a.buf.out.block]? = some x ∧
            x.bytes[a.buf.out.offset + i]? =
              some (.val r.produced.data.toList[i]!.toBitVec)) := by
  obtain ⟨r, v, _, run, post, valid⟩ :=
    compress_closed base ext other hg hb hstack hlibc n hn caller a hs args hroom
  refine ⟨r, v, run, post, fun ok => ?_⟩
  obtain ⟨status, _, _, hread⟩ := valid ok
  obtain ⟨out, used, decoded, bytes⟩ :=
    Bzip2.Proofs.Stdio.decompressStream_of_readStream r.produced a.level.toNat
      a.input.data.toList [] hread
  exact ⟨out, used, decoded, bytes,
    by simpa only [status, ↓reduceIte] using post.length, post.bytes⟩

/-- Sequential linked buffer calls. The third buffer and length word are
checked in the initial memory, then preserved across compression. The
compressed output supplies the decoder's source bytes and pointer. Reuse
places decompressor allocations using only the live caller objects. -/
theorem roundtrip_closed (base : Env) (ext : String → Ptr)
    (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.reuse base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat)
    (hnc : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ n)
    (hnd : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffCompress.Args)
    (d : Fn.BZ2_bzBuffToBuffCompress.Report → Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 5408)
    (args : CompressorInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60)
    (handoff : ∀ r v, Fn.BZ2_bzBuffToBuffCompress.Post (initial ext caller) a r v →
      Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
      (d r).input = r.produced ∧
      (d r).source = a.buf.out.ptr ∧
      (d r).ib = a.buf.out.block ∧ (d r).io = a.buf.out.offset ∧
      DecoderTargets (initial ext caller) (d r) ∧
      (d r).dest = .mem (d r).ob (d r).oo ∧
      (d r).ob ≠ a.buf.out.block ∧ (d r).ob ≠ a.len.block ∧
      (d r).lb ≠ a.buf.out.block ∧ (d r).lb ≠ a.len.block) :
    ∃ (r : Fn.BZ2_bzBuffToBuffCompress.Report) (v : Mem),
      ((Library.link base n).call "BZ2_bzBuffToBuffCompress" a.vals).run
        (initial ext caller) =
          .ok (.int 32 (Fn.BZ2_bzBuffToBuffCompress.result r.status), v) ∧
      (Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
        ∃ (st : Fn.BZ2_bzBuffToBuffDecompress.Answer) (rv : BitVec 32) (w : Mem),
          ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" (d r).vals).run v =
            .ok (.int 32 (Bits.ofBitVec rv), w) ∧
          (rv = 0 →
            Fn.BZ2_decompress.At w (d r).lb (d r).lo
              (encode 32 (BitVec.ofNat 32 a.input.size)) ∧
            (a.input.size ≠ 0 → Fn.BZ2_decompress.At w (d r).ob (d r).oo
              (a.input.data.toList.map fun x => .val x.toBitVec)))) := by
  obtain ⟨r, v, _, run, post, valid⟩ :=
    compress_closed_reuse base ext other hg hb hstack hlibc n hnc caller a hs args hroom
  refine ⟨r, v, run, fun ok => ?_⟩
  obtain ⟨source, ptr, block, off, target, dest, out, len,
    wordout, wordlen⟩ := handoff r v post ok
  have nonempty : 0 < r.produced.size := valid_compression_size_pos (valid ok).2
  have targetV : DecoderTargets v (d r) :=
    compress_post_decoder_targets post (d r) target dest out len wordout wordlen
  have inputs : DecoderInputs v (d r) :=
    decoder_inputs_of_compress post args (d r) source ptr block off nonempty targetV
  have room : ∀ b o, v[b]? = some o → o.live = true →
      base.addr v b + o.bytes.size < 2 ^ 60 := by
    intro b o hv hl
    rcases Nat.lt_or_ge b (initial ext caller).size with old | new
    · exact compress_post_old_below post (2 ^ 60) hroom old hv
    · exact False.elim (by rw [post.clean b o new hv] at hl; cases hl)
  have stack5408 : StackRoom (Library.link base n) v 5408 := hs.of_same post.stack
  have stack112 : StackRoom (Library.link base n) v 112 := by
    unfold StackRoom at *
    omega
  have crc : v[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) :=
    compress_global_unchanged post args (by decide) (initial_crc ext caller)
  have rnums : v[11]? =
      some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)) :=
    compress_global_unchanged post args (by decide) (initial_rnums ext caller)
  obtain ⟨st, rv, w, _, runD, _, decoded⟩ :=
    decompress_closed_from_reuse_live base ext other hg hb hstack hlibc print n hnd v (d r)
      stack112 inputs crc rnums room
  refine ⟨st, rv, w, runD, fun zero => ?_⟩
  obtain ⟨level, out, rest, read, _, len, bytes⟩ := decoded zero
  obtain ⟨_, _, hread⟩ := (valid ok).2
  rw [source, hread] at read
  cases read
  have input_size : a.input.data.size = a.input.size := rfl
  constructor
  · simpa only [Array.length_toList, input_size] using len
  · intro nonempty
    exact bytes (by
      intro empty
      have sz := congrArg List.length empty
      simp only [Array.length_toList, List.length_nil, input_size] at sz
      exact nonempty sz)

/-- The linked second call succeeds when the third buffer holds the decoded input. -/
theorem roundtrip_closed_ok (base : Env) (ext : String → Ptr)
    (other : String → List Val → M Val)
    (hg : base.glob = globalAddr Globals.all ext)
    (hb : base.addrBase < 2 ^ 60)
    (hstack : base.stackPlace = guardedReuse base.addrBase)
    (hlibc : ∀ f args, f = "malloc" ∨ f = "free" →
      base.call f args = Libc.extAt (Placement.reuse base.addrBase) other f args base.addrBase)
    (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat)
    (hnc : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ n)
    (hnd : Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ n)
    (caller : Array Obj) (a : Fn.BZ2_bzBuffToBuffCompress.Args)
    (d : Fn.BZ2_bzBuffToBuffCompress.Report → Fn.BZ2_bzBuffToBuffDecompress.Args)
    (hs : StackRoom (Library.link base n) (initial ext caller) 5408)
    (args : CompressorInputs (initial ext caller) a)
    (hroom : ∀ b o, (initial ext caller)[b]? = some o →
      base.addr (initial ext caller) b + o.bytes.size < 2 ^ 60)
    (handoff : ∀ r v, Fn.BZ2_bzBuffToBuffCompress.Post (initial ext caller) a r v →
      Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
      (d r).input = r.produced ∧
      (d r).source = a.buf.out.ptr ∧
      (d r).ib = a.buf.out.block ∧ (d r).io = a.buf.out.offset ∧
      DecoderTargets (initial ext caller) (d r) ∧
      (d r).dest = .mem (d r).ob (d r).oo ∧
      (d r).ob ≠ a.buf.out.block ∧ (d r).ob ≠ a.len.block ∧
      (d r).lb ≠ a.buf.out.block ∧ (d r).lb ≠ a.len.block)
    (fits : ∀ r, Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
      a.input.size ≤ (d r).room.toNat) :
    ∃ (r : Fn.BZ2_bzBuffToBuffCompress.Report) (v : Mem),
      ((Library.link base n).call "BZ2_bzBuffToBuffCompress" a.vals).run
        (initial ext caller) =
          .ok (.int 32 (Fn.BZ2_bzBuffToBuffCompress.result r.status), v) ∧
      (Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
        ∃ (w : Mem),
          ((Library.link base n).call "BZ2_bzBuffToBuffDecompress" (d r).vals).run v =
            .ok (.int 32 (Bits.ofBitVec (0 : BitVec 32)), w) ∧
          Fn.BZ2_decompress.At w (d r).lb (d r).lo
            (encode 32 (BitVec.ofNat 32 a.input.size)) ∧
          (a.input.size ≠ 0 → Fn.BZ2_decompress.At w (d r).ob (d r).oo
            (a.input.data.toList.map fun x => .val x.toBitVec))) := by
  obtain ⟨r, v, _, run, post, valid⟩ :=
    compress_closed_reuse base ext other hg hb hstack hlibc n hnc caller a hs args hroom
  refine ⟨r, v, run, fun ok => ?_⟩
  obtain ⟨source, ptr, block, off, target, dest, out, len,
    wordout, wordlen⟩ := handoff r v post ok
  have nonempty : 0 < r.produced.size := valid_compression_size_pos (valid ok).2
  have targetV : DecoderTargets v (d r) :=
    compress_post_decoder_targets post (d r) target dest out len wordout wordlen
  have inputs : DecoderInputs v (d r) :=
    decoder_inputs_of_compress post args (d r) source ptr block off nonempty targetV
  have room : ∀ b o, v[b]? = some o → o.live = true →
      base.addr v b + o.bytes.size < 2 ^ 60 := by
    intro b o hv hl
    rcases Nat.lt_or_ge b (initial ext caller).size with old | new
    · exact compress_post_old_below post (2 ^ 60) hroom old hv
    · exact False.elim (by rw [post.clean b o new hv] at hl; cases hl)
  have stack5408 : StackRoom (Library.link base n) v 5408 := hs.of_same post.stack
  have stack112 : StackRoom (Library.link base n) v 112 := by
    unfold StackRoom at *
    omega
  have crc : v[10]? =
      some (Globals.BZ2_crc32Table.obj (globalAddr Globals.all ext)) :=
    compress_global_unchanged post args (by decide) (initial_crc ext caller)
  have rnums : v[11]? =
      some (Globals.BZ2_rNums.obj (globalAddr Globals.all ext)) :=
    compress_global_unchanged post args (by decide) (initial_rnums ext caller)
  obtain ⟨st, rv, w, oracle, runD, postD, _⟩ :=
    decompress_closed_from_reuse_live base ext other hg hb hstack hlibc print n hnd v (d r)
      stack112 inputs crc rnums room
  obtain ⟨_, _, hread⟩ := (valid ok).2
  have hread' : Bzip2.Spec.Format.readStream .upstream
      (Bzip2.Spec.Format.bits (d r).input.data.toList) =
        .ok ((a.level.toNat, a.input.data.toList), []) := by
    rw [source]
    exact hread
  obtain ⟨decoded, used, hdecode, hbytes⟩ :=
    Bzip2.Proofs.Stdio.decompressStream_of_readStream (d r).input
      a.level.toNat a.input.data.toList [] hread'
  have hsize : decoded.size = a.input.size := by
    have e := congrArg List.length hbytes
    simpa only [Array.length_toList, ← ByteArray.size_data] using e
  obtain ⟨step, hstep, hend, hproduced⟩ :=
    Bzip2.Proofs.Stdio.OneCall.one_call_decodes (d r).small (d r).input decoded used
      (d r).room.toNat hdecode (by rw [hsize]; exact fits r ok)
  have hst : st = step := by
    rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at oracle
    simp only [List.cons.injEq] at oracle
    have heq := oracle.2.1
    rw [Fn.BZ2_bzBuffToBuffDecompress.run_eq] at hstep
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hstep
    exact heq.symm.trans hstep
  have endst : st.status = .streamEnd := by simpa only [hst] using hend
  have zero : rv = 0 := by rw [postD.value, Fn.BZ2_bzBuffToBuffDecompress.returned, endst]
  refine ⟨w, by simpa only [zero] using runD, ?_, ?_⟩
  · rw [← hsize, ← hproduced, ← hst]
    exact postD.length endst
  · intro ne
    have positive : st.produced.size ≠ 0 := by
      rw [hst, hproduced, hsize]
      exact ne
    simpa only [hst, hproduced, hbytes, Fn.BZ2_bzDecompress.bytesOf] using
      postD.bytes positive

/-- Concrete disjoint caller buffers satisfy the sequential call's handoff
conditions, for every compressor report and final memory. -/
theorem round_handoff :
    ∀ r v, Fn.BZ2_bzBuffToBuffCompress.Post
      (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller) roundCompress r v →
      Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
      (roundDecoder r).input = r.produced ∧
      (roundDecoder r).source = roundCompress.buf.out.ptr ∧
      (roundDecoder r).ib = roundCompress.buf.out.block ∧
      (roundDecoder r).io = roundCompress.buf.out.offset ∧
      DecoderTargets (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller) (roundDecoder r) ∧
      (roundDecoder r).dest = .mem (roundDecoder r).ob (roundDecoder r).oo ∧
      (roundDecoder r).ob ≠ roundCompress.buf.out.block ∧
      (roundDecoder r).ob ≠ roundCompress.len.block ∧
      (roundDecoder r).lb ≠ roundCompress.buf.out.block ∧
      (roundDecoder r).lb ≠ roundCompress.len.block := by
  intro r v _ _
  have target := round_inputs.2 r
  refine ⟨rfl, rfl, rfl, rfl, target, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp only [roundDecoder, roundCompress, sampleCompress, sampleDecompress,
    ne_eq] <;> omega

/-- A concrete reuse allocator and five caller objects satisfy the full
sequential-call interface at a common link depth. -/
theorem round_premises :
    let ext := Bzip2.Bridge.Stdio.Model.stdVar
    let m := initial ext roundCaller
    roundBase.glob = globalAddr Globals.all ext ∧
    roundBase.addrBase < 2 ^ 60 ∧
    roundBase.stackPlace = guardedReuse roundBase.addrBase ∧
    (∀ f args, f = "malloc" ∨ f = "free" →
      roundBase.call f args = Libc.extAt (Placement.reuse roundBase.addrBase)
        Bzip2.Bridge.Stdio.Model.call f args roundBase.addrBase) ∧
    Fn.BZ2_decompress.Fprintf roundBase ∧
    Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ sampleN ∧
    Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ sampleN ∧
    StackRoom (Library.link roundBase sampleN) m 5408 ∧
    CompressorInputs m roundCompress ∧
    (∀ b o, m[b]? = some o → roundBase.addr m b + o.bytes.size < 2 ^ 60) ∧
    (∀ r v, Fn.BZ2_bzBuffToBuffCompress.Post m roundCompress r v →
      Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
      (roundDecoder r).input = r.produced ∧
      (roundDecoder r).source = roundCompress.buf.out.ptr ∧
      (roundDecoder r).ib = roundCompress.buf.out.block ∧
      (roundDecoder r).io = roundCompress.buf.out.offset ∧
      DecoderTargets m (roundDecoder r) ∧
      (roundDecoder r).dest = .mem (roundDecoder r).ob (roundDecoder r).oo ∧
      (roundDecoder r).ob ≠ roundCompress.buf.out.block ∧
      (roundDecoder r).ob ≠ roundCompress.len.block ∧
      (roundDecoder r).lb ≠ roundCompress.buf.out.block ∧
      (roundDecoder r).lb ≠ roundCompress.len.block) := by
  obtain ⟨hg, hb, hs, hc, hp⟩ := round_base_facts
  have stack : StackRoom (Library.link roundBase sampleN)
      (initial Bzip2.Bridge.Stdio.Model.stdVar roundCaller) 5408 := by
    simp only [StackRoom, Bzip2.Bridge.Linked.link_stack]
    decide +kernel
  exact ⟨hg, hb, hs, hc, hp, Nat.le_max_left _ _, Nat.le_max_right _ _,
    stack, round_inputs.1, round_room, round_handoff⟩

/-- The same concrete layout also gives the decoder room for the input. -/
theorem round_ok_premises :
    (let ext := Bzip2.Bridge.Stdio.Model.stdVar
     let m := initial ext roundCaller
     roundBase.glob = globalAddr Globals.all ext ∧
     roundBase.addrBase < 2 ^ 60 ∧
     roundBase.stackPlace = guardedReuse roundBase.addrBase ∧
     (∀ f args, f = "malloc" ∨ f = "free" →
       roundBase.call f args = Libc.extAt (Placement.reuse roundBase.addrBase)
         Bzip2.Bridge.Stdio.Model.call f args roundBase.addrBase) ∧
     Fn.BZ2_decompress.Fprintf roundBase ∧
     Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress.bound ≤ sampleN ∧
     Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress.bound ≤ sampleN ∧
     StackRoom (Library.link roundBase sampleN) m 5408 ∧
     CompressorInputs m roundCompress ∧
     (∀ b o, m[b]? = some o → roundBase.addr m b + o.bytes.size < 2 ^ 60) ∧
     (∀ r v, Fn.BZ2_bzBuffToBuffCompress.Post m roundCompress r v →
       Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
       (roundDecoder r).input = r.produced ∧
       (roundDecoder r).source = roundCompress.buf.out.ptr ∧
       (roundDecoder r).ib = roundCompress.buf.out.block ∧
       (roundDecoder r).io = roundCompress.buf.out.offset ∧
       DecoderTargets m (roundDecoder r) ∧
       (roundDecoder r).dest = .mem (roundDecoder r).ob (roundDecoder r).oo ∧
       (roundDecoder r).ob ≠ roundCompress.buf.out.block ∧
       (roundDecoder r).ob ≠ roundCompress.len.block ∧
       (roundDecoder r).lb ≠ roundCompress.buf.out.block ∧
       (roundDecoder r).lb ≠ roundCompress.len.block)
    ) ∧
    (∀ r, Fn.BZ2_bzBuffToBuffCompress.result r.status = 0 →
      roundCompress.input.size ≤ (roundDecoder r).room.toNat) := by
  refine ⟨round_premises, ?_⟩
  intro r _
  simp [roundCompress, roundDecoder, sampleCompress, sampleDecompress]

-- The Oracle's run on these empty input bytes finishes with BZ_STREAM_END,
-- so the linked compressor's reported result is BZ_OK under `round_premises`.
#guard ((Bzip2.Oracle.Stream.Compress.run 1 0 ByteArray.empty
  [(.finish, 0, 100)])[1]!).status.name == "BZ_STREAM_END"


end Bzip2.Bridge.Closed

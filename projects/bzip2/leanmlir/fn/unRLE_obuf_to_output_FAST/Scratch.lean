import unRLE_obuf_to_output_FAST.Ends
namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
open LeanMLIR Bzip2LeanMLIR.CFG
variable {c : Ctx} {rb : BitVec 8} {s0 s : GlobalState} {f : Fl}
set_option maxHeartbeats 1000000 in
example (env : Env) (hc : c.Ok) (hM : M c rb s0 s f) (st : St) (Q) (p : Pointer) (ch : BitVec 8) (crc len avail : BitVec 32)
    (h6 : st 6 = PoisonOr.value ch) (h9 : st 9 = PoisonOr.value p) (h11 : st 11 = PoisonOr.value crc)
    (h62 : st 62 = PoisonOr.value c.pc) (h10 : st 10 = PoisonOr.value len) (h12 : st 12 = PoisonOr.value avail) :
    Ends env 44 st s Q := by
  un_node 44
  simp only [h6, h9, h11, h62, h10, h12]
  trace_state
  sorry
set_option maxHeartbeats 1000000 in
example (env : Env) (hc : c.Ok) (hM : M c rb s0 s f) (st : St) (Q) (tp k0 used : BitVec 32)
    (h20 : st 20 = PoisonOr.value tp) (h46 : st 46 = PoisonOr.value c.pt) (h23 : st 23 = PoisonOr.value used)
    (h22 : st 22 = PoisonOr.value k0) :
    Ends env 50 st s Q := by
  un_node 50
  simp only [h20, h46, h23, h22]
  trace_state
  sorry
set_option maxHeartbeats 1000000 in
example (env : Env) (st : St) (Q) (len : BitVec 32) :
    Ends env 41 st s Q := by
  un_node 41
  trace_state
  sorry
end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

import fn.BZ2_bzerror.Lifted
import Bzip2.Oracle.Stdio

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (Code)

/-- The value written by `BZ2_bzerror`: positive status codes count as success. -/
def selected (c : Code) : BitVec 32 :=
  let v := BitVec.ofInt 32 c.value
  if (0 : BitVec 32).slt v then 0 else v

/-- The table subscript computed by the lifted multiplication and sign extension. -/
def subscript (c : Code) : Int :=
  ((selected c * BitVec.ofInt 32 (-1)).signExtend 64).toInt

/-- Exactly the memory after the `*errnum` store. -/
def after (m : Mem) (eb eo : Nat) (errObj : Obj) (c : Code) : Mem :=
  m.set! eb { errObj with bytes := writeBytes errObj.bytes eo (encode 32 (selected c)) }

/-- Inputs that support the C accesses, including the table load after the store. The output
pointer may share an object with the handle or the table. -/
structure Inputs (E : Env) (m : Mem) (hb ho eb eo : Nat) (c : Code) (p : Ptr) where
  handleObj : Obj
  errObj : Obj
  tableObj : Obj
  handle_at : m[hb]? = some handleObj
  handle_live : handleObj.live = true
  handle_fits : ho + 5100 ≤ handleObj.bytes.size
  handle_align : (ho + 5096) % 8 = 0
  lastErr : decode 32 (readBytes handleObj.bytes (ho + 5096) 4) =
    some (BitVec.ofInt 32 c.value)
  err_at : m[eb]? = some errObj
  err_live : errObj.live = true
  err_writable : errObj.writable = true
  err_fits : eo + 4 ≤ errObj.bytes.size
  err_align : eo % 4 = 0
  tableBlock : Nat
  tableOffset : Nat
  table_at : E.glob "bzlib.c:bzerrorstrings" = .mem tableBlock tableOffset
  table_obj : (after m eb eo errObj c)[tableBlock]? = some tableObj
  table_live : tableObj.live = true
  table_fits : tableOffset + 128 ≤ tableObj.bytes.size
  table_align : tableOffset % 8 = 0
  table_entry : decodePtr (readBytes tableObj.bytes
    (tableOffset + (subscript c).toNat * 8) 8) = some p

def callArgs (hb ho eb eo : Nat) : List Val :=
  [.ptr (.mem hb ho), .ptr (.mem eb eo)]

def Pre (E : Env) (args : List Val) (m : Mem) : Prop :=
  ∃ hb ho eb eo c p, args = callArgs hb ho eb eo ∧ Nonempty (Inputs E m hb ho eb eo c p)

def Post (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∃ hb ho eb eo c p, args = callArgs hb ho eb eo ∧
    ∃ h : Inputs E m hb ho eb eo c p,
      r = .ptr p ∧ m' = after m eb eo h.errObj c

/-- A caller's contract for the lifted entry. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E args m r m'

end Bzip2.Bridge.Fn.BZ2_bzerror

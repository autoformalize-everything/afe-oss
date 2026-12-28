import Lean
import Bzip2.Bridge.Lifted.Library

/-!
# Successful calls at successive link depths

The file specifications record actual runs of internal calls, for example in
`BZ2_bzRead.Reached` and `BZ2_bzclose.WriterClosed`. These runs need not come with
a callee precondition. We prove that every successful call returns the same value
and memory with one more unit of link depth, including through indirect calls.
-/

namespace Bzip2.Bridge.Linked.Depth

def Preserves {α : Type} (x y : M α) : Prop :=
  ∀ ⦃m r⦄, x.run m = .ok r → y.run m = .ok r

variable {α β : Type}

theorem same (x : M α) : Preserves x x := fun _ _ h => h

theorem bind {x y : M α} {f g : α → M β}
    (h : Preserves x y) (k : ∀ a, Preserves (f a) (g a)) :
    Preserves (x >>= f) (y >>= g) := by
  intro m r
  change (x.run m >>= fun a => (f a.1).run a.2) = _ →
    (y.run m >>= fun a => (g a.1).run a.2) = _
  cases e : x.run m with
  | error => intro h'; contradiction
  | ok p => rw [h e]; exact @k p.1 p.2 r

theorem frames {x y : M α} (h : Preserves x y) : Preserves (frame x) (frame y) := by
  unfold frame
  apply bind (same _)
  intro m
  exact bind h fun _ => same _

theorem steps {s t : α → M (Step α β)} (h : ∀ l, Preserves (s l) (t l)) (n : Nat) (l : α) :
    Preserves (Step.run s n l) (Step.run t (n + 1) l) := by
  induction n generalizing l with
  | zero => intro m r e; contradiction
  | succ n ih =>
    rw [Step.run, Step.run]
    apply bind (h l)
    intro a
    cases a with
    | jump l' => exact ih l'
    | ret r => exact same _

abbrev Calls := String → List Val → M Val
def Extends (c d : Calls) := ∀ f args, Preserves (c f args) (d f args)

variable {c d : Calls}

theorem external (b : Env) (h : Extends c d) (f args) :
    Preserves (callExt { b with call := c } f args) (callExt { b with call := d } f args) :=
  bind (same _) fun _ => h f args

theorem indirect (b : Env) (h : Extends c d) (p args) :
    Preserves (callInd { b with call := c } p args) (callInd { b with call := d } p args) := by
  cases p <;> first | exact same _ | exact external b h _ _

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Lean Meta Elab Tactic

/-- Build a proof by following the binds of a lifted block or entry. Build under
the continuation binder directly so even long unrolled blocks need just one pass.
The remaining operations (including branches, which only choose a label) are
definitionally equal because the environments differ only in `call`. -/
private partial def deriveProof (b c d h : Expr) (hs : Option Expr)
    (ty x y : Expr) : Expr := Id.run do
  let x := x.consumeMData
  let y := y.consumeMData
  let xs := x.getAppArgs
  let ys := y.getAppArgs
  let recProof := deriveProof b c d h hs
  if let .letE _ _ v body _ := x then
    return recProof ty (body.instantiate1 v) (y.letBody!.instantiate1 y.letValue!)
  if x.isAppOf ``Bind.bind then
    let body := fun (f : Expr) =>
      if f.isLambda then f.bindingBody! else mkApp (f.liftLooseBVars 0 1) (mkBVar 0)
    let p := recProof xs[2]! xs[4]! ys[4]!
    let q := recProof xs[3]! (body xs[5]!) (body ys[5]!)
    return mkAppN (mkConst ``bind) #[xs[2]!, xs[3]!, xs[4]!, ys[4]!, xs[5]!, ys[5]!, p,
      mkLambda `a .default xs[2]! q]
  if x.isAppOf ``Env.call then
    return mkApp2 h xs[1]! xs[2]!
  if x.isAppOf ``callExt || x.isAppOf ``callInd then
    let th := if x.isAppOf ``callExt then ``external else ``indirect
    return mkAppN (mkConst th) #[c, d, b, h, xs[1]!, xs[2]!]
  if x.isAppOf ``frame then
    return mkApp4 (mkConst ``frames) ty xs[1]! ys[1]! (recProof ty xs[1]! ys[1]!)
  if x.isAppOf ``Step.run then
    return mkAppN (mkConst ``steps) #[xs[0]!, xs[1]!, xs[2]!, ys[2]!, hs.get!, xs[3]!, xs[4]!]
  return mkApp2 (mkConst ``same) ty x

local elab "derive_mono " b:ident c:ident d:ident h:ident "[" hs:(ident)? "]" : tactic =>
    withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let t := target.consumeMData.getAppArgs
  let mut x := t[1]!
  let mut y := t[2]!
  if hs.isNone then
    let some x1 ← unfoldDefinition? x true | throwError "cannot unfold {x}"
    x := x1
    let some y1 ← unfoldDefinition? y true | throwError "cannot unfold {y}"
    y := y1
  let proof := deriveProof (← getFVarFromUserName b.getId) (← getFVarFromUserName c.getId)
    (← getFVarFromUserName d.getId) (← getFVarFromUserName h.getId)
    (← hs.mapM fun i => getFVarFromUserName i.getId) t[0]! x y
  g.assign proof
  replaceMainGoal []

local macro "entry_mono" entry:ident lifted:ident step:ident : tactic =>
  `(tactic| (
    intro b c d h n args
    have hs : ∀ l, Preserves ($step { b with call := c } l) ($step { b with call := d } l) := by
      intro l
      cases l <;> dsimp only [$step:ident] <;> derive_mono b c d h []
    unfold $entry
    split
    · unfold $lifted
      derive_mono b c d h [hs]
    · exact same _))

def Grows (entry : Env → Nat → List Val → M Val) :=
  ∀ (b : Env) (c d : Calls), Extends c d → ∀ n args,
    Preserves (entry { b with call := c } n args) (entry { b with call := d } (n + 1) args)

/-- Every lifted entry has the same argument decoder followed by a block loop,
possibly framed. Check all the labels of its dispatcher. -/
local macro "prove_entry " f:ident : command => do
  let fn := `Bzip2.Bridge.Fn
  let id := fun (s : String) => mkIdent (fn ++ f.getId |>.str s)
  `(theorem $f : Grows $(id "entry") := by
      entry_mono $(id "entry") $(id "lifted") $(id "step"))

prove_entry BZ2_hbAssignCodes
prove_entry BZ2_hbCreateDecodeTables
prove_entry BZ2_hbMakeCodeLengths
prove_entry BZ2_bsInitWrite
prove_entry bsW
prove_entry bsPutUInt32
prove_entry bsPutUChar
prove_entry bsFinishWrite
prove_entry makeMaps_e
prove_entry makeMaps_d
prove_entry BZ2_indexIntoF
prove_entry init_RL
prove_entry isempty_RL
prove_entry prepare_new_block
prove_entry add_pair_to_block
prove_entry flush_RL
prove_entry bz_config_ok
prove_entry BZ2_bzlibVersion
prove_entry fallbackSimpleSort
prove_entry fallbackQSort3
prove_entry fallbackSort
prove_entry mainGtU
prove_entry mainSimpleSort
prove_entry mmed3
prove_entry mainQSort3
prove_entry mainSort
prove_entry BZ2_blockSort
prove_entry generateMTFValues
prove_entry sendMTFValues
prove_entry BZ2_compressBlock
prove_entry unRLE_obuf_to_output_FAST
prove_entry unRLE_obuf_to_output_SMALL
prove_entry default_bzalloc
prove_entry default_bzfree
prove_entry BZ2_bz__AssertH__fail
prove_entry copy_input_until_stop
prove_entry copy_output_until_stop
prove_entry handle_compress
prove_entry BZ2_bzCompressInit
prove_entry BZ2_bzCompress
prove_entry BZ2_bzCompressEnd
prove_entry BZ2_bzDecompressInit
prove_entry BZ2_bzDecompress
prove_entry BZ2_bzDecompressEnd
prove_entry BZ2_bzBuffToBuffCompress
prove_entry BZ2_bzBuffToBuffDecompress
prove_entry myfeof
prove_entry BZ2_bzWriteOpen
prove_entry BZ2_bzWrite
prove_entry BZ2_bzWriteClose
prove_entry BZ2_bzWriteClose64
prove_entry BZ2_bzReadOpen
prove_entry BZ2_bzReadClose
prove_entry BZ2_bzRead
prove_entry BZ2_bzReadGetUnused
prove_entry bzopen_or_bzdopen
prove_entry BZ2_bzopen
prove_entry BZ2_bzdopen
prove_entry BZ2_bzread
prove_entry BZ2_bzwrite
prove_entry BZ2_bzflush
prove_entry BZ2_bzclose
prove_entry BZ2_bzerror

open Fn.BZ2_decompress in
theorem BZ2_decompress : Grows entry := by
  intro b c d h n args
  have hs : ∀ l, Preserves (step { b with call := c } l) (step { b with call := d } l) := by
    intro l
    cases l with
    | g0 l => cases l <;> dsimp only [step, step0] <;> derive_mono b c d h []
    | g1 l => cases l <;> dsimp only [step, step1] <;> derive_mono b c d h []
    | g2 l => cases l <;> dsimp only [step, step2] <;> derive_mono b c d h []
  unfold entry
  split
  · unfold lifted
    derive_mono b c d h [hs]
  · exact same _

/-- Select the checked entry theorem by the dispatched function's namespace. -/
local elab "use_entry " b:ident h:ident n:ident args:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let lhs := t.getAppArgs[1]!
  let opt := lhs.getAppArgs[1]!
  if opt.isAppOf ``Option.none then
    g.assign (mkApp2 (mkConst ``same) (mkConst ``Val) lhs)
  else
    let name := opt.appArg!.getAppFn.constName!.getPrefix.getString!
    let th := mkConst (`Bzip2.Bridge.Linked.Depth |>.str name)
    let ih ← getFVarFromUserName h.getId
    let calls := (← inferType ih).getAppArgs
    g.assign (mkAppN th #[← getFVarFromUserName b.getId, calls[0]!, calls[1]!, ih,
      ← getFVarFromUserName n.getId, ← getFVarFromUserName args.getId])
  replaceMainGoal []

theorem dispatch (base : Env) (c d : Calls) (h : Extends c d) (n : Nat) (f : String)
    (args : List Val) :
    Preserves ((Library.call { base with call := c } n f args).getD (base.call f args))
      ((Library.call { base with call := d } (n + 1) f args).getD (base.call f args)) := by
  unfold Library.call
  split <;> use_entry base h n args

open Library (link)

theorem calls (base : Env) (n : Nat) :
    Extends (link base n).call (link base (n + 1)).call := by
  induction n with
  | zero => intro f args m r e; contradiction
  | succ n ih =>
    intro f args
    have eq (k : Nat) : { base with call := (link base k).call } = link base k := by
      cases k <;> rfl
    have step := dispatch base _ _ ih n f args
    rw [eq, eq] at step
    exact step

end Bzip2.Bridge.Linked.Depth

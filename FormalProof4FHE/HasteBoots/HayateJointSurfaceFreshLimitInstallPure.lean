module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallFilter

@[expose] public section
/-! Run pure builtins directly and admit only side-effect free outputs satisfying the typed projections. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}

def CostMethod.good (op : CostMethod) (i j : Nat) (m : Heap) (q : Request) (ans : Reply) :=
  CostSafe i j m q ans ∧ op.accepts m q.values ans

def retainRows (a : ServiceAction α T i j mem req) : ServiceAction α T i j mem req :=
  if (rowPrior i).contains j then rowAction a else a

def installRead (ordinary : Cells.deferred i j = false) (f : PureFn) :
    ServiceAction α T i j mem req :=
  match f mem req.values with
  | some value => .silent ordinary (.pure value)
  | none => .reject

def installProjection (ordinary : Cells.deferred i j = false) (check : ProjectionCheck)
    (candidate : ServiceAction α T i j mem req) : ServiceAction α T i j mem req :=
  match candidate with
  | .silent _ out =>
    if check mem req.values out.answer.value && out.answer.changes.isEmpty then
      .silent ordinary (.pure out.answer.value)
    else .reject
  | _ => .reject

theorem retain_reject :
    retainRows (.reject : ServiceAction α T i j mem req) = .reject := by
  rw [retainRows]
  split <;> rfl

theorem retain_silent {ordinary : Cells.deferred i j = false}
    (good : test out.answer)
    (safe : (rowPrior i).contains j = true → withinRows i mem req out.answer = true) :
    (retainRows (.silent ordinary out : ServiceAction α T i j mem req)).meets test := by
  rw [retainRows]
  split
  · rename_i h
    rw [rowAction,rowOutput,ite_eq_left (safe h)]
    exact good
  exact good

theorem install_read {ordinary : Cells.deferred i j = false} (f : PureFn) :
    (retainRows (installRead (α := α) (T := T) ordinary f : ServiceAction α T i j mem req)).meets
      ((CostMethod.read f).good i j mem req) := by
  rw [installRead]
  split
  · rename_i x eq
    exact retain_silent ⟨rfl,eq,rfl⟩ (fun _ => rfl)
  rw [retain_reject]
  exact trivial

theorem install_projection {ordinary : Cells.deferred i j = false} (check : ProjectionCheck)
    (candidate : ServiceAction α T i j mem req) :
    (retainRows (installProjection ordinary check candidate)).meets
      ((CostMethod.project check).good i j mem req) := by
  cases candidate with
  | silent _ out =>
    rw [installProjection]
    split
    · rename_i h
      exact retain_silent ⟨rfl,(Bool.and_eq_true_iff.mp h).1⟩ (fun _ => rfl)
    rw [retain_reject]
    exact trivial
  | _ =>
    simp only [installProjection,retain_reject]
    exact trivial


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

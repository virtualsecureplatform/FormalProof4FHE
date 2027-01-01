module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallPure

@[expose] public section
/-! Install the iterator and vector transitions with certified writes, and compose all four cases. -/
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

def installEdit (ordinary : Cells.deferred i j = false) (inner : Parents.monitored i = false)
    (edit : CostEdit) : ServiceAction α T i j mem req :=
  match h : edit.run mem req.values with
  | none => .reject
  | some ans =>
    if costWrites i j mem req ans &&
        (!(rowPrior i).contains j || withinRows i mem req ans) then
      .silent ordinary ⟨ans,edit.admissible h,fun live => by simp [inner] at live⟩
    else .reject

theorem install_edit {ordinary : Cells.deferred i j = false} {inner : Parents.monitored i = false}
    (edit : CostEdit) :
    (retainRows (installEdit ordinary inner edit : ServiceAction α T i j mem req)).meets
      ((CostMethod.edit edit).good i j mem req) := by
  rw [installEdit]
  split
  · rw [retain_reject]
    exact trivial
  rename_i ans hit
  split
  · rename_i valid
    obtain ⟨cost,rows⟩ := Bool.and_eq_true_iff.mp valid
    refine retain_silent ⟨cost,hit⟩ ?_
    intro active
    simpa only [active,Bool.not_true,Bool.false_or] using rows
  rw [retain_reject]
  exact trivial

theorem pass_good :
    CostMethod.pass.good i j mem req = CostSafe i j mem req := by
  funext a
  exact propext (and_iff_left trivial)

theorem install_pass (a : ServiceAction α T i j mem req) :
    (retainRows (costFilter a)).meets (CostMethod.pass.good i j mem req) := by
  rw [pass_good,retainRows]
  split
  · exact (cost_filter a).rows rfl
  exact cost_filter a

def CostMethod.install (ordinary : Cells.deferred i j = false)
    (inner : Parents.monitored i = false) (candidate : ServiceAction α T i j mem req) :
    CostMethod → ServiceAction α T i j mem req
  | .pass => costFilter candidate
  | .read f => installRead ordinary f
  | .project check => installProjection ordinary check candidate
  | .edit op => installEdit ordinary inner op

theorem CostMethod.installed {ordinary : Cells.deferred i j = false}
    {inner : Parents.monitored i = false} (candidate : ServiceAction α T i j mem req) :
    (retainRows (method.install ordinary inner candidate)).meets (method.good i j mem req) := by
  cases method with
  | pass => exact install_pass candidate
  | read f => exact install_read f
  | project check => exact install_projection check candidate
  | edit op => exact install_edit (inner := inner) op


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

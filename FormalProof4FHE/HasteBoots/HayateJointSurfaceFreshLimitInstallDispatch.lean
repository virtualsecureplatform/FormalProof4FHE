module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallWatches

@[expose] public section
/-! Dispatch the charged verifier's builtins and projected registry methods by caller and block. -/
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

inductive CostEdit where
  | next (it : DigestIter)
  | push

def CostEdit.run : CostEdit → Heap → List Datum → Option Reply
  | .next it => it.advance
  | .push => pushSources

theorem CostEdit.admissible {edit : CostEdit} (ok : edit.run mem xs = some ans) :
    Cells.Admissible mem xs ans.changes := by
  cases edit with
  | next it => exact it.admissible ok
  | push => exact push_admissible ok

abbrev ProjectionCheck := Heap → List Datum → Datum → Bool

inductive CostMethod where
  | pass
  | read (f : PureFn)
  | project (check : ProjectionCheck)
  | edit (op : CostEdit)

def costMethod (radix : Radix) : Nat → Nat → CostMethod
  | 14,13 | 16,13 => .read (stackNum radix)
  | 14,21 | 16,21 => .read stackMode
  | 16,28 => .read saturatingSub
  | 14,91 => .project (fun _ _ => virtualOutput true)
  | 16,73 => .project (fun _ _ => virtualOutput false)
  | 24,7 => .project mapsRequests
  | 22,29 | 86,11 => .project (fun _ => mapsSources)
  | 14,110 | 14,116 | 16,92 | 16,98 | 22,26 | 22,32 | 24,22 | 86,7 | 86,13
  | 24,86 | 24,90 | 24,92 | 24,100 | 24,110 | 24,139 | 24,225 | 24,227 => .read derefVec
  | 62,0 => .read emptySources
  | 62,2 | 77,7 => .read intoSelf
  | 77,2 | 91,4 => .read iterSlice
  | 77,4 => .read enumerateSlice
  | 86,1 => .read issueLength
  | 62,7 => .edit (.next .slots)
  | 77,9 => .edit (.next .used)
  | 91,9 => .edit (.next .contexts)
  | 62,20 => .edit .push
  | _,_ => .pass

def CostMethod.accepts (m : Heap) (args : List Datum) (ans : Reply) : CostMethod → Prop
  | .pass => True
  | .read f => f m args = some ans.value ∧ ans.changes = []
  | .project check => check m args ans.value = true
  | .edit op => op.run m args = some ans

def CostContract (lib : Imports S) (radix : Radix) :=
  ∀ i ∈ costFrames, ∀ j x m q ans y, lib.foreign i j x m q = some (ans,y) →
    costWrites i j m q ans = true ∧ (costMethod radix i j).accepts m q.values ans

theorem CostContract.read (ok : CostContract lib radix)
    (active : i ∈ costFrames) (site : costMethod radix i j = .read f) :
    ReadOnlyAt lib i j f := by
  intro x m q ans y called
  have answer := (ok i active j x m q ans y called).2
  rw [site] at answer
  exact answer

theorem CostContract.protect (ok : CostContract lib radix)
    (active : i ∈ costFrames) (live : (true,CostWatch.localSlots keep) ∈ costWatches i j) :
    ImportAt lib i j false keep := by
  intro x m q ans y _ called
  exact List.all_eq_true.mpr fun _ h => cost_allows (ok i active j x m q ans y called).1 live h

theorem CostContract.row (ok : CostContract lib radix)
    (active : i ∈ costFrames) (live : (true,CostWatch.row d keep) ∈ costWatches i j) :
    RowImport lib i j d keep := by
  intro x m q ans y _ called
  exact List.all_eq_true.mpr fun _ h => cost_allows (ok i active j x m q ans y called).1 live h


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

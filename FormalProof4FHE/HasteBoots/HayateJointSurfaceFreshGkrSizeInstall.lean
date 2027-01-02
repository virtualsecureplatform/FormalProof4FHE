module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraChecked

@[expose] public section
/-! Preserve the exact algebra size readers under both storage and cost guards -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 12800000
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
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
open HayateRustUllbcHashState (message encode)
open HayateRustUllbcRelocate (value push pop map_eq)
open Loop.Wiring.Prelude (okValue)
variable {compute : PairMethod} {test₀ : DigitTest} {dims : Dimensions}
    {bytes₀ : Option Bytes} {tr ptr tablePtr : Addr} {words : List Datum}
variable {solo : Bool} {data₀ : Option Bytes} {ordinary : Cells.deferred i j = false}
    {hit : reference (siteHooks i j) ≠ none} {rule₀ : serviceRule i j = .binding label}
variable {build : SwitchBuilders}
variable {checks : EndChecks} {shape : ShapeBuilder}
    {put : Datum → Option Bytes} {values₀ : List Datum} {num : Nat}
variable {batch : ShapeOperations}
variable {ar : AtomicRows} {alg : FirstOperations} {putLine : List Datum → Option Bytes}
variable {arith : LaneOperations}
variable {updateRound : RoundValues}
variable {checkRows : CheckRows}
variable {outerOps : OuterOperations}
variable {factors₀ : FoldFactors}
variable {pw : PowerMethods}
variable {product : ProductBuilder} {fs : FoldSite}
variable {builder : RotationBuilder}
variable {tree : TreeOperations}
variable {cub : CubicOperations}
variable {lay : LayerOperations}
variable {opsDraw : DrawOperations}
variable {rep : RepeatOperations}
variable {total : List Datum → List Datum → Nat → Option Bool}
theorem row_read (ordinary : Cells.deferred i j = false) (f : PureFn) :
    rowAction (installRead ordinary f : ServiceAction α T i j mem req) =
      installRead ordinary f := by
  rw [installRead]
  split <;> rfl

theorem row_cost_read (ordinary : Cells.deferred i j = false) (f : PureFn) :
    rowAction (costFilter (installRead ordinary f : ServiceAction α T i j mem req)) =
      installRead ordinary f := by
  rw [installRead]
  split <;> rfl

def LinkServices.sizeSelect (s : LinkServices α T) (total : List Datum → List Datum → Nat → Option Bool) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 23,22,_,_,_ => installRead rfl derefVec
  | 23,49,_,_,_ => installRead rfl vecLen
  | 23,56,_,_,_ => installRead rfl vecLen
  | 23,60,_,_,_ => installRead rfl saturatingSub
  | 23,69,_,_,_ => installRead rfl vecLen
  | 23,73,_,_,_ => installRead rfl sliceSize
  | 23,80,_,_,_ => installRead rfl derefVec
  | 23,82,_,_,_ => installRead rfl (checkBudget total)
  | 24,22,_,_,_ => installRead rfl derefVec
  | 24,49,_,_,_ => installRead rfl vecLen
  | 24,56,_,_,_ => installRead rfl vecLen
  | 24,60,_,_,_ => installRead rfl saturatingSub
  | 24,69,_,_,_ => installRead rfl vecLen
  | 24,73,_,_,_ => installRead rfl sliceSize
  | 24,80,_,_,_ => installRead rfl derefVec
  | 24,82,_,_,_ => installRead rfl (checkBudget total)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.checkSizes (s : LinkServices α T) (total : List Datum → List Datum → Nat → Option Bool) : LinkServices α T :=
  { s with base := { s.base with select := s.sizeSelect total } }

theorem LinkServices.size_checks (v : HayateRustEntry.Entry)
    (ok : (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((s.checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    SizeChecks (monitored (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((s.checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) (algebraFor v) total := by
  cases v <;> constructor
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl saturatingSub)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl sliceSize)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl (checkBudget total))
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl saturatingSub)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl sliceSize)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl (checkBudget total))
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl saturatingSub)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl vecLen)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl sliceSize)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => row_cost_read rfl (checkBudget total))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

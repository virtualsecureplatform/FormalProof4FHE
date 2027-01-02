module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatStep

@[expose] public section
/-! Install and justify the repeated product loop's nine imported operations. -/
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
def LinkServices.repeatSelect (s : LinkServices α T) (rep : RepeatOperations) (lay : LayerOperations) (cub : CubicOperations) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 82,1,_,_,_ => installRead rfl repeatCount
  | 82,6,_,_,_ => installRead rfl rep.size
  | 82,8,_,_,_ => installRead rfl configView
  | 82,10,_,_,_ => installRead rfl vecLen
  | 82,15,_,_,_ => installRead rfl lay.mul
  | 82,17,_,_,_ => installRead rfl derefVec
  | 82,19,_,_,_ => installRead rfl rep.evaluate
  | 82,20,_,_,_ => installRead rfl cub.compare
  | 82,23,_,_,_ => editAction rfl rfl pushSources push_admissible
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.topRepetitions (s : LinkServices α T) (rep : RepeatOperations) (lay : LayerOperations) (cub : CubicOperations) : LinkServices α T :=
  { s with base := { s.base with select := s.repeatSelect rep lay cub } }

theorem LinkServices.repeat_methods
    (ok : (linkTable radix other ad r reader checker
      ((((((((((((((((((((((((((((s.topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    RepeatMethods (monitored (linkTable radix other ad r reader checker
      ((((((((((((((((((((((((((((s.topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) rep lay cub := by
  constructor
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) repeatCount
  · exact records_read (ordinary := rfl) rep.size
  · exact records_read (ordinary := rfl) configView
  · exact records_read (ordinary := rfl) vecLen
  · exact records_read (ordinary := rfl) lay.mul
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) rep.evaluate
  · exact records_read (ordinary := rfl) cub.compare
  · exact records_edit rfl rfl pushSources push_admissible

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerTransition

@[expose] public section
/-! Install and discharge the twenty imported operations in the multiplication layer. -/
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
def LinkServices.layerSelect (s : LinkServices α T) (tree : TreeOperations) (cub : CubicOperations) (lay : LayerOperations) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 83,0,_,_,_ => installRead rfl vecLen
  | 83,4,_,_,_ => installRead rfl sliceSize
  | 83,10,_,_,_ => installRead rfl vecLen
  | 83,12,_,_,_ => installRead rfl sliceSize
  | 83,16,x,m,q => coinAt rfl (by decide +kernel) rfl x m q
  | 83,18,_,_,_ => installRead rfl lay.mix
  | 83,24,_,_,_ => installRead rfl derefVec
  | 83,35,_,_,_ => installRead rfl derefVec
  | 83,39,_,_,_ => installRead rfl (layerBinary lay.equality)
  | 83,42,_,_,_ => installRead rfl derefVec
  | 83,44,_,_,_ => installRead rfl derefVec
  | 83,46,_,_,_ => installRead rfl (layerBinary lay.products)
  | 83,47,_,_,_ => installRead rfl lay.mul
  | 83,51,_,_,_ => installRead rfl cub.compare
  | 83,56,x,m,q => appendFrom rfl (by decide +kernel) (label := pairLabel) rfl lay.send x m q
  | 83,58,x,m,q => coinAt rfl (by decide +kernel) rfl x m q
  | 83,59,_,_,_ => installRead rfl derefVec
  | 83,60,_,_,_ => installRead rfl tree.nextPoint
  | 83,61,_,_,_ => installRead rfl derefVec
  | 83,63,_,_,_ => installRead rfl tree.nextValues
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.treeLayers (s : LinkServices α T) (tree : TreeOperations) (cub : CubicOperations) (lay : LayerOperations) : LinkServices α T :=
  { s with base := { s.base with select := s.layerSelect tree cub lay } }

theorem LinkServices.layer_methods
    (ok : (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((s.treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    LayerMethods (monitored (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((s.treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) tree cub lay := by
  constructor
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) vecLen
  · exact records_read (ordinary := rfl) sliceSize
  · exact records_read (ordinary := rfl) vecLen
  · exact records_read (ordinary := rfl) sliceSize
  · exact records_coin (ordinary := rfl) (hit := by decide +kernel) (general := rfl)
  · exact records_read (ordinary := rfl) lay.mix
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (layerBinary lay.equality)
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (layerBinary lay.products)
  · exact records_read (ordinary := rfl) lay.mul
  · exact records_read (ordinary := rfl) cub.compare
  · exact records_append (ordinary := rfl) (hit := by decide +kernel) (rule₀ := rfl) _
  · exact records_coin (ordinary := rfl) (hit := by decide +kernel) (general := rfl)
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) tree.nextPoint
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) tree.nextValues

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

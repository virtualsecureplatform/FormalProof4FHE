module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobRoute

@[expose] public section
/-! Implement the lookup generators and vector views beneath the projected verification cost checks. -/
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
variable {canon : List Datum → Option (List Datum)}
variable {make : JobBuilder}

theorem job_projected (ordinary : Cells.deferred i j = false)
    (make : JobBuilder) (b : Bool) :
    rowAction (installProjection ordinary (fun _ _ => virtualOutput b)
      (installRead ordinary (jobCall make b) : ServiceAction α T i j mem req)) =
      installRead ordinary (jobCall make b) := by
  rw [installRead]
  split
  · rename_i v₀ accepted
    rw [installProjection]
    obtain ⟨_,_,_,_,_,keep⟩ := job_produced accepted
    split
    · rfl
    rename_i bad
    exact (bad (Bool.and_eq_true_iff.mpr ⟨keep,rfl⟩)).elim
  rfl

def LinkServices.jobSelect (s : LinkServices α T) (make : JobBuilder) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 13,51,_,_,_ => installRead rfl (jobCall make true)
  | 13,58,_,_,_ => installRead rfl derefVec
  | 13,62,_,_,_ => installRead rfl derefVec
  | 13,66,_,_,_ => installRead rfl derefVec
  | 15,38,_,_,_ => installRead rfl (jobCall make false)
  | 15,45,_,_,_ => installRead rfl derefVec
  | 15,49,_,_,_ => installRead rfl derefVec
  | 15,53,_,_,_ => installRead rfl derefVec
  | 14,91,_,_,_ => installRead rfl (jobCall make true)
  | 14,110,_,_,_ => installRead rfl derefVec
  | 14,116,_,_,_ => installRead rfl derefVec
  | 16,73,_,_,_ => installRead rfl (jobCall make false)
  | 16,92,_,_,_ => installRead rfl derefVec
  | 16,98,_,_,_ => installRead rfl derefVec
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.jobBuilders (s : LinkServices α T) (make : JobBuilder) : LinkServices α T :=
  { s with base := { s.base with select := s.jobSelect make } }

theorem LinkServices.job_methods (js : JobSite)
    (ok : (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((((s.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    JobMethods (monitored (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((((s.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) make js := by
  cases js <;> constructor
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl (jobCall make true))
  · intro _
    exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl (jobCall make false))
  · intro _
    exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      job_projected rfl make true)
  · intro bad; contradiction
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      job_projected rfl make false)
  · intro bad; contradiction
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl derefVec)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrFlightProfile

@[expose] public section
/-! Install read-only geometry, unwrap and repetition operations at the verifier call sites. -/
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

open HayateRustEntry (Entry)

theorem cost_read (ordinary : Cells.deferred i j = false) (f : PureFn) :
    costFilter (installRead ordinary f : ServiceAction α T i j mem req) =
      installRead ordinary f := by
  rw [installRead]
  split <;> rfl

def LinkServices.geometrySelect (s : LinkServices α T) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 80,1,_,_,_ => installRead rfl issueLength
  | 80,5,_,_,_ | 86,5,_,_,_ => installRead rfl takePair
  | 80,30,_,_,_ | 86,30,_,_,_ => installRead rfl repeatCount
  | 87,18,_,_,_ | 90,18,_,_,_ => installRead rfl (wordArgument powerTest)
  | 87,37,_,_,_ | 90,37,_,_,_ => installRead rfl (wordArgument narrowShift)
  | 87,64,_,_,_ => installRead rfl (helperReader .direct16 0)
  | 87,71,_,_,_ | 87,74,_,_,_ => installRead rfl (helperReader .direct16 1)
  | 90,64,_,_,_ => installRead rfl (helperReader .batch 0)
  | 90,71,_,_,_ | 90,74,_,_,_ => installRead rfl (helperReader .batch 1)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.geometry (s : LinkServices α T) : LinkServices α T :=
  { s with base := { s.base with select := s.geometrySelect } }

theorem LinkServices.issue_methods (v : Entry)
    (ok : (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((((s.geometry.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device)
    (boundary : Cells.Boundary (monitored (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((((s.geometry.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device))
    (cost : CostContract (monitored (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((((s.geometry.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) radix) :
    IssueCalls (monitored (linkTable radix other ad r reader checker
      (((((((((((((((((((((((((((((((((s.geometry.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) v := by
  refine ⟨⟨ok.cleanup,boundary,cost.bind_guard v,?_,?_,?_,?_,?_⟩,cost.issue_guard v,?_,?_,?_⟩
  · cases v <;> exact LinkServices.protected_read ok rfl rfl
      (fun _ _ _ => cost_read rfl (wordArgument powerTest))
  · cases v <;> exact LinkServices.protected_read ok rfl rfl
      (fun _ _ _ => cost_read rfl (wordArgument narrowShift))
  · cases v
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .direct16 0))
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .batch 0))
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .general17 0))
  · cases v
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .direct16 1))
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .batch 1))
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .general17 1))
  · cases v
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .direct16 1))
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .batch 1))
    · exact LinkServices.protected_read ok rfl rfl
        (fun _ _ _ => cost_read rfl (helperReader .general17 1))
  · cases v
    · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => cost_read rfl issueLength)
    · exact cost.read (by decide) rfl
    · exact cost.read (by decide) rfl
  · cases v <;> exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => cost_read rfl takePair)
  cases v <;> exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => cost_read rfl repeatCount)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

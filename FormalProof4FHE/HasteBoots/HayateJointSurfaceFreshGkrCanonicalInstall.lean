module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrNoWrites

@[expose] public section
/-! Install the canonical request operation with nonwriting first-source access -/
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
def LinkServices.canonicalSelect (s : LinkServices α T) (canon : List Datum → Option (List Datum)) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 23,0,x,m,q => noWrites (s.base.select 23 0 x m q)
  | 23,2,x,m,q => noWrites (s.base.select 23 2 x m q)
  | 23,4,x,m,q => noWrites (s.base.select 23 4 x m q)
  | 23,6,x,m,q => noWrites (s.base.select 23 6 x m q)
  | 23,7,_,_,_ => installRead rfl (canonicalCopy canon)
  | 24,0,x,m,q => noWrites (s.base.select 24 0 x m q)
  | 24,2,x,m,q => noWrites (s.base.select 24 2 x m q)
  | 24,4,x,m,q => noWrites (s.base.select 24 4 x m q)
  | 24,6,x,m,q => noWrites (s.base.select 24 6 x m q)
  | 24,7,_,_,_ => installRead rfl (canonicalCopy canon)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.requestTables (s : LinkServices α T) (canon : List Datum → Option (List Datum)) : LinkServices α T :=
  { s with base := { s.base with select := s.canonicalSelect canon } }

theorem LinkServices.canonical_calls (v : HayateRustEntry.Entry)
    (ok : (linkTable radix other ad r reader checker
      ((((((((((((((((((((((((((((((((s.requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    CanonicalCalls (monitored (linkTable radix other ad r reader checker
      ((((((((((((((((((((((((((((((((s.requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) (algebraFor v) canon := by
  cases v <;> constructor
  · intro j site
    simp only [requestPrelude,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with rfl | rfl | rfl | rfl <;>
      exact LinkServices.no_writes_at ok rfl (fun x m q => no_writes (s.base.select _ _ x m q))
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      row_read rfl (canonicalCopy canon))
  · intro j site
    simp only [requestPrelude,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with rfl | rfl | rfl | rfl <;>
      exact LinkServices.no_writes_at ok rfl (fun x m q => no_cost_writes (s.base.select _ _ x m q))
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      canonical_projected rfl canon)
  · intro j site
    simp only [requestPrelude,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with rfl | rfl | rfl | rfl <;>
      exact LinkServices.no_writes_at ok rfl (fun x m q => no_cost_writes (s.base.select _ _ x m q))
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ =>
      canonical_projected rfl canon)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

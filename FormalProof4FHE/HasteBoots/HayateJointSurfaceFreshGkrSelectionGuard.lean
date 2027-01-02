module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSelectionInstall

@[expose] public section
/-! Discharge both selection guards from the instrumented transcript and the service table. -/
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

variable {oracle : RegistryBuilders} {leaf : LeafOperations}
variable {selected : SelectClaims}
theorem CostContract.stacked_selection_guard (cost : CostContract lib radix) (v : Entry)
    (many : v ≠ .direct16) : SelectionGuard lib v := by
  intro j live
  have sites : algebraFor v = 24 := by cases v <;> first | rfl | contradiction
  rw [sites]
  apply cost.protect (by decide)
  rw [costWatches,List.contains_iff_mem.mpr live]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem LinkServices.direct_selection
    (ok : (linkTable radix other ad r reader checker s).Handles obj setup w device)
    (live : j ∈ selectionSites)
    (good : ∀ x m q, (s.select 23 j x m q).meets (CostSafe 23 j m q)) :
    ImportAt (monitored (linkTable radix other ad r reader checker s) obj setup w device)
      23 j false selectionKeep := by
  intro x m q ans y _ called
  have safe := LinkServices.meets_at (check := CostSafe 23 j) ok rfl good x m q ans y called
  have active : (true,CostWatch.localSlots selectionKeep) ∈ costWatches 23 j := by
    rw [costWatches,List.contains_iff_mem.mpr live]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.all_eq_true.mpr fun _ h => cost_allows safe active h

theorem LinkServices.direct_selection_guard
    (ok : (linkTable radix other ad r reader checker
      ((((((((((((((((((((((((((((((((((((s.selectClaims selected).leafCalls leaf).digitRegistries oracle).padded.geometry.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    let machine := (monitored (linkTable radix other ad r reader checker
      ((((((((((((((((((((((((((((((((((((s.selectClaims selected).leafCalls leaf).digitRegistries oracle).padded.geometry.jobBuilders make).requestTables canon).checkSizes total).algebraViews).topProducts).topRepetitions rep lay cub).tupleDraws opsDraw).treeLoop).treeLayers tree cub lay).cubicRounds cub).treeSeeds tree).rotationBuilders builder).directProducts product).relations checks).registries build).products product).weightRows pw).foldedChecks factors₀ checks).zeroRounds outerOps).packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device)
    SelectionGuard machine .direct16 := by
  intro machine j live
  apply LinkServices.direct_selection ok live
  intro x m q
  simp only [selectionSites,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl | rfl
  · rw [LinkServices.select]
    apply write_meets
    exact fun v => cost_output (s.respond 23 221 x m q [v]).1
  all_goals exact cost_filter (s.base.select _ _ x m q)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

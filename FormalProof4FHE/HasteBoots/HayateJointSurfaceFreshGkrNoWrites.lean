module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCanonicalRead

@[expose] public section
/-! Preserve immutable arguments at silent imports and retain the existing request-width guard -/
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
def noWrites : ServiceAction α T i j mem req → ServiceAction α T i j mem req
  | .silent ord out =>
    if out.answer.changes.isEmpty then .silent ord (.pure out.answer.value) else .reject
  | _ => .reject

theorem no_writes (a : ServiceAction α T i j mem req) :
    (rowAction (noWrites a)).meets (fun ans => ans.changes = []) := by
  cases a with
  | silent =>
    rw [noWrites]
    split
    · rfl
    exact trivial
  | _ => exact trivial

theorem no_cost_writes (a : ServiceAction α T i j mem req) :
    (rowAction (costFilter (noWrites a))).meets (fun ans => ans.changes = []) := by
  cases a with
  | silent =>
    rw [noWrites]
    split
    · rfl
    exact trivial
  | _ => exact trivial

theorem LinkServices.no_writes_at
    (ok : (linkTable radix other ad r reader checker s).Handles obj setup w device)
    (base : baseSite ad r checker i j = true)
    (good : ∀ x m q, (s.select i j x m q).meets (fun ans => ans.changes = [])) :
    ImportAt (monitored (linkTable radix other ad r reader checker s) obj setup w device)
      i j false keep := by
  intro _ _ _ _ _ _ called
  rw [LinkServices.meets_at (check := fun _ _ ans => ans.changes = []) ok base
    good _ _ _ _ _ called]
  rfl

theorem canonical_guard {v₀ : Datum} (eq : canonicalCopy canon mem xs = some v₀) :
    mapsRequests mem xs v₀ = true := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · cases rest
    assumption
  contradiction

theorem canonical_projected (ordinary : Cells.deferred i j = false)
    (canon : List Datum → Option (List Datum)) :
    rowAction (installProjection ordinary mapsRequests
      (installRead ordinary (canonicalCopy canon) : ServiceAction α T i j mem req)) =
      installRead ordinary (canonicalCopy canon) := by
  rw [installRead]
  split
  · rename_i v₀ accepted
    rw [installProjection]
    have keep : mapsRequests mem req.values v₀ = true := canonical_guard accepted
    split
    · rfl
    rename_i bad
    exact (bad (Bool.and_eq_true_iff.mpr ⟨keep,rfl⟩)).elim
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

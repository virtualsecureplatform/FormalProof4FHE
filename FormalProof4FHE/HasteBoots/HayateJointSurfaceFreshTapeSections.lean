module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeCut

@[expose] public section
/-! Locate the requested calls in order with the actual event and all skipped calls at each site. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
variable {ids : List Nat} {plan : HayateRustFlow.Plan} {stage : Stage}
    {v : HayateRustEntry.Entry} {b : Bool}
structure Sections (α T : Type) where
  header : Cut α T
  known : Cut α T
  weights : Cut α T
  product : Cut α T
  lookup : Cut α T
  accumulator : Cut α T
  last : Cut α T

def sections (r : RoleSites) (es : List (Line α (State α T))) : Sections α T :=
  let header := cutCall r.header es
  let known := cutCall r.known header.rest
  let weights := cutCall r.weights known.rest
  let product := cutCall r.product weights.rest
  let lookup := cutCall r.lookup product.rest
  let accumulator := cutCall r.accumulator lookup.rest
  let last := cutCall r.last accumulator.rest
  ⟨header,known,weights,product,lookup,accumulator,last⟩

def Sections.Valid (r : RoleSites) (s : Sections α T) :=
  s.header.Valid r.header ∧
  s.known.Valid r.known ∧
  s.weights.Valid r.weights ∧
  s.product.Valid r.product ∧
  s.lookup.Valid r.lookup ∧
  s.accumulator.Valid r.accumulator ∧
  s.last.Valid r.last

theorem cut_labels (present : LabelsIn ((l::ids).filter (· != 0)) es) :
    (cutCall l es).Valid l ∧ LabelsIn (ids.filter (· != 0)) (cutCall l es).rest := by
  apply cut_call
  by_cases h : l = 0 <;> simpa [List.filter_cons,h] using present

theorem sections_valid {r : RoleSites} (labels : LabelsIn r.labels es) :
    (sections r es).Valid r := by
  unfold RoleSites.labels at labels
  obtain ⟨c1,s1⟩ := cut_labels labels
  obtain ⟨c2,s2⟩ := cut_labels s1
  obtain ⟨c3,s3⟩ := cut_labels s2
  obtain ⟨c4,s4⟩ := cut_labels s3
  obtain ⟨c5,s5⟩ := cut_labels s4
  obtain ⟨c6,s6⟩ := cut_labels s5
  obtain ⟨c7,_⟩ := cut_labels s6
  exact ⟨c1,c2,c3,c4,c5,c6,c7⟩

theorem role_sections (order : Follows (library (HayateRustVerifiers.role b v)).plan es) :
    (sections (roleSites b v) es).Valid (roleSites b v) :=
  sections_valid (role_calls order)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

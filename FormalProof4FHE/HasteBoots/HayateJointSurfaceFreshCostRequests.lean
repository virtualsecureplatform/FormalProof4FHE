module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostSources

@[expose] public section
/-! Charge the source list and the output digest for every request in stacked preflight. -/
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
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open Caller.Messages (mark marks marks_append parentTokens parent_append Gap)
open Caller.Accounting (spent spent_append)
open HayateParentBytes (secondary)
open HayateRustUllbcCall (Request)
open Logged (Script Op)
open Cells (Choice Services)

variable {D : Type} {plan : HayateRustFlow.Plan} {parts : RoleTokens} {b : Bool}
    {cuts : LookupCuts α T} {words : LookupTape} {f : Focus} {z : Window}
    {limit : Nat} {test : Nat → Bool} {rest : List (Line α (State α T))}
open HayateRustFlow (Accepts)
open HayateRustEntry (Entry)

theorem ActionSource.bind_charges (source : ActionSource table obj setup w device)
    (contexts : FrameCost (monitored table obj setup w device) (decode table point) input 91 32) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 90 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  by_cases num : q.letter = 1
  · exact FrameCost.site (j := 90) contexts source.boundary visit seen num
      (by decide +kernel) rfl rfl
  have num : q.letter = 2 := by simpa [siteBudget,num] using nz
  exact FrameCost.site (j := 97) source.context_cost source.boundary visit seen num
    (by decide +kernel) rfl rfl

theorem ActionSource.bind_cost (source : ActionSource table obj setup w device)
    (contexts : FrameCost (monitored table obj setup w device) (decode table point) input 91 32) :
    FrameCost (monitored table obj setup w device) (decode table point) input 90 33 := by
  exact FrameCharges.fixed
    (plan := Caller.stackedBind.transcript) source (source.bind_charges (point := point) (input := input) contexts)
    Caller.stackedBind.order
    (by decide +kernel) (by decide +kernel)

theorem ActionSource.issue_charges (source : ActionSource table obj setup w device)
    (bound : FrameCost (monitored table obj setup w device) (decode table point) input 90 33) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 86 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  have num : q.letter = 1 := by simpa [siteBudget] using nz
  exact FrameCost.site (j := 15) bound source.boundary visit seen num
    (by decide +kernel) rfl rfl

theorem ActionSource.issue_cost (source : ActionSource table obj setup w device)
    (bound : FrameCost (monitored table obj setup w device) (decode table point) input 90 33)
    (count : BoundedCalls (monitored table obj setup w device) (decode table point) input 86 1 32) :
    FrameCost (monitored table obj setup w device) (decode table point) input 86 1056 := by
  exact FrameCharges.repeated
    (limit := 33) source (source.issue_charges (point := point) (input := input) bound) count (fun _ => rfl) (by decide +kernel)

theorem ActionSource.preflight_charges (source : ActionSource table obj setup w device)
    (issuedCost : FrameCost (monitored table obj setup w device) (decode table point) input 86 1056) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 76 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  have num : q.letter = 2 := by simpa [siteBudget] using nz
  exact FrameCost.site (j := 27) issuedCost source.boundary visit seen num
    (by decide +kernel) rfl rfl

theorem ActionSource.preflight_cost (source : ActionSource table obj setup w device)
    (issuedCost : FrameCost (monitored table obj setup w device) (decode table point) input 86 1056) :
    FrameCost (monitored table obj setup w device) (decode table point) input 76 1056 := by
  exact FrameCharges.fixed
    (plan := Caller.stackedPreflight.transcript) source (source.preflight_charges (point := point) (input := input) issuedCost)
    Caller.stackedPreflight.order
    (by decide +kernel) (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

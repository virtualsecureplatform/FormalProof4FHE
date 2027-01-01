module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostDigests

@[expose] public section
/-! Recover the charge for each source context from the child_mult lookup services. -/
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

theorem ActionSource.used_charges (source : ActionSource table obj setup w device) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 77 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  have num : q.letter = 1 := by simpa [siteBudget] using nz
  exact FrameCost.site (j := 18) source.context_cost source.boundary visit seen num
    (by decide +kernel) rfl rfl

theorem ActionSource.used_cost (source : ActionSource table obj setup w device)
    (count : BoundedCalls (monitored table obj setup w device) (decode table point) input 77 1 32) :
    FrameCost (monitored table obj setup w device) (decode table point) input 77 32 := by
  exact FrameCharges.repeated
    (limit := 1) source (source.used_charges (point := point) (input := input)) count (fun _ => rfl) (by decide +kernel)

theorem ActionSource.ordinal_charges (source : ActionSource table obj setup w device) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 91 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  have num : q.letter = 1 := by simpa [siteBudget] using nz
  exact FrameCost.site (j := 12) source.context_cost source.boundary visit seen num
    (by decide +kernel) rfl rfl

theorem ActionSource.ordinal_cost (source : ActionSource table obj setup w device)
    (count : BoundedCalls (monitored table obj setup w device) (decode table point) input 91 1 32) :
    FrameCost (monitored table obj setup w device) (decode table point) input 91 32 := by
  exact FrameCharges.repeated
    (limit := 1) source (source.ordinal_charges (point := point) (input := input)) count (fun _ => rfl) (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

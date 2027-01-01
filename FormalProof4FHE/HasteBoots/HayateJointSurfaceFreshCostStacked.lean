module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostCuts

@[expose] public section
/-! Account for the wrapper and both external intervals of verify_inner_algebra. -/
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

theorem ActionSource.stack_charges (source : ActionSource table obj setup w device)
    (slots : FrameCost (monitored table obj setup w device) (decode table point) input 62 32) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 22 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  by_cases num : q.letter = 3
  · exact FrameCost.site (j := 12) source.context_cost source.boundary visit seen num
      (by decide +kernel) rfl rfl
  have num : q.letter = 1 := by simpa [siteBudget,num] using nz
  exact FrameCost.site (j := 22) slots source.boundary visit seen num
    (by decide +kernel) rfl rfl

theorem ActionSource.algebra_charges (source : ActionSource table obj setup w device)
    (preflight : FrameCost (monitored table obj setup w device) (decode table point) input 76 1056)
    (used : FrameCost (monitored table obj setup w device) (decode table point) input 77 32) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 24 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  by_cases num : q.letter = 2
  · exact FrameCost.site (j := 29) preflight source.boundary visit seen num
      (by decide +kernel) rfl rfl
  have num : q.letter = 17 := by simpa [siteBudget,num] using nz
  exact FrameCost.site (j := 228) used source.boundary visit seen num
    (by decide +kernel) rfl rfl

/-- Four concrete counts in the accepted traces. Slot commitments, used
sources, binding calls, and per-binding oracle contexts are counted separately. -/
structure StackedCounts (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) : Prop where
  slots : BoundedCalls machine point input 62 5 32
  used : BoundedCalls machine point input 77 1 32
  requests : BoundedCalls machine point input 86 1 32
  contexts : BoundedCalls machine point input 91 1 32

theorem StackedCounts.wrapper (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 22 :=
  source.stack_charges (source.slots_cost counts.slots)

theorem StackedCounts.algebra (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 24 :=
  source.algebra_charges (source.preflight_cost
    (source.issue_cost (source.bind_cost (source.ordinal_cost counts.contexts)) counts.requests))
    (source.used_cost counts.used)

set_option maxHeartbeats 9000000 in
theorem CostedPath.algebra (run : CostedPath n 24 (library 24).plan es) :
    spent ((lookupCuts es).fork.before n) ≤ 1088 ∧
    spent ((lookupCuts es).finish.after n) ≤ 32 := by
  refine ⟨run.before (l := 4) (by decide +kernel) (by decide +kernel),?_⟩
  have a := run.pass 4 (by decide +kernel) (by decide)
  have b := a.pass 5 (by decide +kernel) (by decide)
  have c := b.pass 6 (by decide +kernel) (by decide)
  have d := c.pass 15 (by decide +kernel) (by decide)
  have e := d.pass 16 (by decide +kernel) (by decide)
  exact e.paid.fixed e.toActionPath (by decide +kernel) (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

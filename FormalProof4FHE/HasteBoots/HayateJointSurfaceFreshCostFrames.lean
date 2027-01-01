module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostEvents

@[expose] public section
/-! Transfer a child-frame bound to its exact parent event, at every transcript index. -/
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

def FrameCost (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i limit : Nat) :=
  ∀ {n us}, FrameTape machine point input i n us → spent us ≤ limit

def BoundedCalls (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i l limit : Nat) :=
  ∀ {fuel depth start mem xs post ans stop a path},
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path →
      ((frameEvents point i a path).map (·.letter)).count l ≤ limit

def FrameCharges (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i : Nat) :=
  ∀ {fuel depth start mem xs post ans stop a path},
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path →
    ∀ n, Charges n i (frameEvents point i a path)

theorem FrameCost.site (bound : FrameCost machine point input k limit)
    (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path)
    (seen : q ∈ frameEvents point i a path) (num : q.letter = l)
    (loc : Located i l j) (dest : ((library i).sites l).target = .body k)
    (price : siteBudget i l = limit) :
    spent (issued n q.data.start q.data.stop) ≤ siteBudget i q.letter := by
  have child := child_output boundary visit seen (j := j) (k := k)
    (by rw [num]; exact loc) (by rw [num]; exact dest) n
  rw [num,price]
  exact bound child

theorem FrameCharges.fixed (source : ActionSource table obj setup w device)
    (paid : FrameCharges (monitored table obj setup w device) (decode table point) input i)
    (order : ∀ {t : List (Line α (State α T))}, Accepts (library i).code t → Follows plan t)
    (valid : planAll (priced i) plan = true) (free : freeLoops i plan = true) :
    FrameCost (monitored table obj setup w device) (decode table point) input i
      (planBudget i plan) := by
  intro n us run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,rfl⟩ := run
  rw [frame_output source.boundary source.ok source.routing visit n]
  exact (paid visit n).fixed ⟨order (frame_control source.boundary visit),source.reached visit n⟩
    valid free

theorem FrameCharges.repeated (source : ActionSource table obj setup w device)
    (paid : FrameCharges (monitored table obj setup w device) (decode table point) input i)
    (count : BoundedCalls (monitored table obj setup w device) (decode table point) input i l 32)
    (only : ∀ j, siteBudget i j = if j = l then limit else 0)
    (valid : planAll (priced i) (library i).plan = true) :
    FrameCost (monitored table obj setup w device) (decode table point) input i (32 * limit) := by
  intro n us run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,rfl⟩ := run
  rw [frame_output source.boundary source.ok source.routing visit n]
  exact (paid visit n).loop ⟨(library _).certified (frame_control source.boundary visit),
    source.reached visit n⟩ valid only (count visit)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkGuards

@[expose] public section
/-! Recover the classical child call order for accepted executions. -/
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
variable {tags : List Bytes} {u v₀ : Base T} {mode : Logged.Method α T}
    {req : Request} {svc : Services α T} {tagged : Erasure.Note α}
    {radix : Loop.Wiring.Prelude.Radix} {other : Loop.Wiring.Prelude.Other}
    {ver : Version} {label payload : Bytes} {term : Token}
    {code : Script (Reply × T)}
variable {rule : ActionRule} {choice : Choice α T i j mem req}
    {D : Type} {init last : HayateFlow.Cursor} {result : D}
open Erasure (after instrument project)
variable {D₀ : Type} {data : D₀} {flag : Bool}
    {span : HayateRustRun.Span α (State α T)} {mark₀ : D₀}
variable {g : Visitor} {plan : HayateRustFlow.Plan} {stage : Stage}
    {f : Focus} {inner outer part : Window}
    {ps : List (Passage (State α T))}
open HayateRustFlow (Accepts)
variable {level : Extent} {key : String} {rest pre tail : List (Line α (State α T))}
    {cut : Cut α T} {test : Nat → Bool}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {b : Bool} {v : Entry} {parts : RoleTokens} {sites : RoleSites}
    {total : Nat} {frames : Fin total → Window} {r : GateWindows total}
    {z : Window} {track : Descent i j} {words : LookupTape}
variable {samples : FinalSamples} {suffix : List Token}
variable {cuts : LookupCuts α T}
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateTypedInput (marker basis)
variable {body : Script D} {next : Logged.Reply → Script D} {ops : List Token}
    {result₀ : D} {control : HayateFlow.Cursor}
open WhirProofBytes (Index Vec)
open HayateRustUllbcHeap renaming Address → Addr
variable {matrix : Vec (Vec Index)} {rows : List Datum} {ptr : Addr}
open WhirMultiProof (Raw)
variable {sourceRows : Vec (Vec Raw)} {flat : Vec Raw} {x₀ y₀ slice : Datum}
variable {respond : LinkReply T i j mem req} {payload? : Option Bytes}
    {regular : Cells.deferred i j = false} {seen : reference (siteHooks i j) ≠ none}
    {writer : serviceRule i j = .binding label} {general : serviceRule i j = .general}
theorem LinkMethods.fork_order (methods₀ : LinkMethods machine)
    (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth 81 start mem xs post ans stop a path) :
    Follows Caller.lookupChild.classicalPlan (frameEvents point 81 a path) := by
  have seen := mode_accepts boundary visit (src := 5) (onGuard := Caller.lookupChild.classicalMode)
    (fun _ => fork_edge methods₀.first visit) (by decide +kernel) (by decide +kernel)
  unfold HayateRustSimulation.active at seen
  rw [(compiled_methods 81).control,(compiled_methods 81).tests] at seen
  exact Caller.lookupChild.classicalOrder seen

theorem LinkMethods.close_order (methods₀ : LinkMethods machine)
    (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth 71 start mem xs post ans stop a path) :
    Follows Caller.lookupFinish.classicalPlan (frameEvents point 71 a path) := by
  have seen := mode_accepts boundary visit (src := 3) (onGuard := Caller.lookupFinish.classicalMode)
    (fun _ => close_edge methods₀.last visit) (by decide +kernel) (by decide +kernel)
  unfold HayateRustSimulation.active at seen
  rw [(compiled_methods 71).control,(compiled_methods 71).tests] at seen
  exact Caller.lookupFinish.classicalOrder seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

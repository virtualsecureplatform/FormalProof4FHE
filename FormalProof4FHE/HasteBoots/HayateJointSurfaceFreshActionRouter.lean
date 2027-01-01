module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionScript

@[expose] public section
/-! Preserve call-site rules through storage checks, adapters and all layers of the Rust method table. -/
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

theorem ActionServices.methods (ok : ActionServices svc) (methods : Nat → Nat → Option PureFn) :
    ActionServices (withMethods methods svc) := by
  intro i j x mem req
  simp only [withMethods]
  split
  · exact pure_action _
  exact ok ..

theorem ActionServices.protected_inputs (ok : ActionServices svc) (radix : Loop.Wiring.Prelude.Radix) :
    ActionServices (protectedInputs radix svc) := by
  intro i j x mem req
  simp only [protectedInputs,withLayouts,withStorage]
  split
  · exact pure_action _
  split
  · exact layout_action _
  split
  · exact pure_action _
  split
  · exact (ok ..).protect
  exact ok ..

theorem ActionServices.port_reader (ok : ActionServices svc) (read : PortReader α) :
    ActionServices (withPortReader read svc) :=
  fun _ _ _ _ _ => (ok ..).at_port _

theorem ActionServices.checked (ok : ActionServices svc)
    (ad : StatementAdapters) (r : RosterMethods) (read : PortReader α) (checker : PureFn) :
    ActionServices (scheduledInputs ad r read checker svc) := by
  intro i j x mem req
  simp only [scheduledInputs,physicalMethods,withComparison,withAdapters,withRosters]
  split
  · exact pure_action _
  split
  · exact pure_action _
  split
  · exact pure_action _
  exact (ok.methods (sliceServices checker)).port_reader read i j x mem req

theorem std_action (res : Option Reply) :
    ActionMethod (α := α) i j (Loop.StdLib.method u res) := by
  cases res <;> exact trivial

theorem ActionServices.installed (ok : ActionServices svc) (radix : Loop.Wiring.Prelude.Radix)
    (other : Loop.Wiring.Prelude.Other) : ActionRouter (assembled radix other svc) := by
  intro i j x mem req
  have fallback : ActionMethod i j (svc.router.select i j x mem req) := (ok ..).method x
  have local_action (mon : Parents.monitored i = true) :
      ActionMethod (α := α) i j (Parents.localMethod svc.parents i j x mem req) := by
    rw [svc.same mon]
    exact fallback
  simp only [assembled,Parents.scans,Loop.Middle.install,Loop.StdLib.install,
    Loop.Wiring.Prelude.install,Parents.withParents]
  repeat' first
    | exact trivial
    | exact std_action _
    | exact fallback
    | exact local_action (by assumption)
    | split

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

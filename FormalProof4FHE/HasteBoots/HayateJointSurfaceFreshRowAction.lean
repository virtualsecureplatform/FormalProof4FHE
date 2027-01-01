module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowProgram

@[expose] public section
/-! Apply the allocation check inside each source-specific transcript action. -/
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
    {es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateRustUllbcCall (Request)
open HayateRustEntry (Entry)
open Cells (Choice Services)
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {ad : StatementAdapters} {r : RosterMethods} {read : PortReader α} {checker : PureFn}
    {radix : Radix} {other : Other} {svc : Services α T} {s : LinkServices α T}
    {req : Request} {x : Base T}
open Cells (Output)
open HayateFlow (Cursor)
variable {u v₀ : Base T} {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
def rowReply (r : Output i j mem req × T) := (rowOutput r.1,r.2)

def rowBody : {rule : ActionRule} →
    ActionBody (Output i j mem req × T) rule → ActionBody (Output i j mem req × T) rule
  | _, .pure r => .pure (rowReply r)
  | _, .write d f => .write d (fun r => rowReply (f r))
  | _, .hash addr f => .hash addr (fun r => rowReply (f r))
  | _, .interactive code => .interactive (rowProgram code)

theorem row_body (a : ActionBody (Output i j mem req × T) rule) :
    (rowBody a).program = rowProgram a.program := by
  cases a <;> rfl

def rowAction : ServiceAction α T i j mem req → ServiceAction α T i j mem req
  | .silent ordinary out => .silent ordinary (rowOutput out)
  | .call ordinary hit body => .call ordinary hit (rowBody body)
  | _ => .reject

theorem row_action (a : ServiceAction α T i j mem req)
    (reply : ((rowAction a).asChoice.method u).Responds obj setup w u ans v₀ tag) :
    withinRows i mem req ans = true := by
  cases a with
  | silent ordinary o =>
    rw [rowAction,ServiceAction.asChoice] at reply
    rw [(reply.unique Logged.Method.pure).1]
    exact row_output o
  | call _ _ body =>
    rw [rowAction,ServiceAction.asChoice,row_body,Choice.method] at reply
    cases reply with
    | script run => exact row_writes _ run
  | _ => cases reply

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

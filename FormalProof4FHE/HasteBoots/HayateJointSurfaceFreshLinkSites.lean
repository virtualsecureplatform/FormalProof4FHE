module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkCommands

@[expose] public section
/-! Use heap-based writers and fixed commands at each classical GKR boundary. -/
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
def LinkServices.select (s : LinkServices α T) :
    ∀ (i j : Nat), Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 67,0,x,m,q => writeAction (label := utf8 multiplicities) rfl (by decide) rfl
      ((countArgument m q.values).map countEncoding) (s.respond 67 0 x m q)
  | 81,0,x,m,q => writeAction (label := utf8 expanded) rfl (by decide) rfl
      ((flatArgument m q.values).map flatEncoding) (s.respond 81 0 x m q)
  | 23,221,x,m,q => writeAction (label := utf8 sourceName) rfl (by decide) rfl
      ((sourcesArgument m q.values).map sourcesEncoding) (s.respond 23 221 x m q)
  | 24,221,x,m,q => writeAction (label := utf8 sourceName) rfl (by decide) rfl
      ((sourcesArgument m q.values).map sourcesEncoding) (s.respond 24 221 x m q)
  | 81,2,_,_,_ => .silent rfl (.pure (.bits 1))
  | 71,0,_,_,_ => .silent rfl (.pure (.bits 1))
  | 81,5,x,m,q => commandAction rfl (by decide) rfl forkOps (s.respond 81 5 x m q)
  | 71,3,x,m,q => commandAction rfl (by decide) rfl closeOps (s.respond 71 3 x m q)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.installedSites (s : LinkServices α T) : SiteServices α T := ⟨s.select,s.base.payload⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

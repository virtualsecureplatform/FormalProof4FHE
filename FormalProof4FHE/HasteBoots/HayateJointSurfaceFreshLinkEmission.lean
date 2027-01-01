module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkCommand

@[expose] public section
/-! Read a prescribed command sequence from the selected service on the current transcript. -/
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
open Caller.Messages (enter)
variable {body : Script D} {next : Logged.Reply → Script D} {ops : List Token}
    {result₀ : D} {control : HayateFlow.Cursor}

def Writes (P : List Token → Prop) : Logged.Method α T → Prop
  | .reject => True
  | .script code => ∃ ops, P ops ∧ FixedScript ops code
  | .pcs .. => False

variable {P : List Token → Prop} {testAt : Heap → Request → List Token → Prop}

theorem Writes.observed (ok : Writes P mode)
    (reply : mode.Responds obj setup w (project start) ans u tagged)
    (now : (written start).closed.length = n) :
    P (issued n start (after start u tagged)) := by
  cases reply with
  | @script code res state y ts xs run =>
    obtain ⟨ops,writes,fixed⟩ := ok
    have emitted : Emits n start (after start (y,state) (.ordinary xs ts))
        (if n = (written start).closed.length then ts else []) :=
      session_issue n (written start) ts
    rw [emitted.read,ite_eq_left now.symm,fixed.recorded run]
    exact writes
  | pcs => contradiction

def EmitsAt (machine : Imports (State α T)) (i j : Nat)
    (P : Heap → Request → List Token → Prop) :=
  ∀ start mem req ans stop,
    machine.foreign i j start mem req = some (ans,stop) →
    P mem req (issued (written start).closed.length start stop)

theorem writes_at (ok : table.Handles obj setup w device)
    (sel : ∀ x m q, Writes (testAt m q) (table.select i j x m q)) :
    EmitsAt (monitored table obj setup w device) i j testAt := by
  intro x mem req r y reply
  obtain ⟨⟨a,next⟩,called,eq⟩ := Option.map_eq_some_iff.mp reply
  cases eq
  obtain ⟨tag,ret⟩ := ok.response _ _ _ _ _ _ _ called
  simp only [Router.note,Logged.Method.run_iff.mpr ret]
  exact (sel ..).observed ret rfl

theorem CurrentCall.emitted (seen : CurrentCall machine point input i j n us)
    (check : EmitsAt machine i j testAt) :
    ∃ m q, testAt m q us := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,_,_,_,sent,rfl,rfl⟩ := seen
  exact ⟨ev.taken,ev.request,check _ _ _ _ _ sent⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

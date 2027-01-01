module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCurrentSession

@[expose] public section
/-! The headers, product checks and lookup calls precede the corresponding opening. -/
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

theorem ActionSource.role_time (source : ActionSource table obj setup w device)
    (init : Started input)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth (role b v) start mem xs post ans stop a path)
    (seen : q ∈ frameEvents (decode table point) (role b v) a path)
    (label : q.letter ∈ (roleSites b v).labels) :
    (written q.data.start).closed.length = sessionIndex b := by
  obtain ⟨reach,frame,ret,trace⟩ := visit
  have order := raw_order source.boundary frame ret trace
    (markAt (decode table point) (role b v) a) ⟨a,start,start⟩
  have across := raw_across source.boundary frame.top trace (decode table point) a
  have index := reached_index source.boundary source.ok source.routing init.empty reach
  obtain ⟨scheduled,clock,_⟩ := role_clock (role_index b v)
  have now := ((tape_reach source.boundary source.ok source.routing reach).1.aligned
    init.aligned).trans ((index scheduled).trans clock)
  refine prior_event order across ?_ (fun _ h =>
    (event_tree source.boundary source.ok source.routing frame ret trace h).sync)
      seen label now.ge
  rw [now,bne_self_eq_false]
  exact prior_roles b v

theorem ActionSource.inner_time (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (seen : q ∈ frameEvents (decode table point) i a path)
    (quiet : (traffic (.body i)).ports = 0) (now : (written start).closed.length = n) :
    (written q.data.start).closed.length = n := by
  obtain ⟨_,frame,ret,trace⟩ := visit
  have leaves := fun e h => event_tree (point := point) (a := a)
    source.boundary source.ok source.routing frame ret trace (q := e) h
  have across := raw_across source.boundary frame.top trace (decode table point) a
  obtain ⟨before,after⟩ := extends_at across seen fun _ h => (leaves _ h).extendsTape
  have finish := (raw_tree source.boundary source.ok source.routing frame ret point a).sync.closed
  rw [now,quiet,Nat.add_zero] at finish
  exact Nat.le_antisymm (((leaves _ seen).extendsTape.trans after).length.trans finish.le)
    (now.ge.trans before.length)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

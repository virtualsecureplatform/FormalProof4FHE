module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCurrentDescent

@[expose] public section
/-! Choose lookup cuts from an executing frame on the role's own transcript. -/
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

def CurrentLookup (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (words : LookupTape) :=
  let i := algebraFor input.api.kind
  ∃ fuel depth start mem xs post ans stop a path,
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
    (written start).closed.length = n ∧ words = (lookupCuts (frameEvents point i a path)).tape n

theorem ReaderRole.current (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input b parts) :
    ∃ p t, LookupRole (monitored table obj setup w device) (decode table point)
      input b p t ∧ CurrentLookup (monitored table obj setup w device) (decode table point)
      input (sessionIndex b) t ∧ p.all = parts.all := by
  let n := sessionIndex b
  let i := algebraFor input.api.kind
  obtain ⟨outer,read,current⟩ := (lookupTrack b input.api.kind).current source
    (run.current_lookup source init)
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,now,body⟩ := current
  let es := frameEvents (decode table point) i a path
  let cuts := lookupCuts es
  have join : outer.body = (cuts.window n).all := by
    rw [body,LookupCuts.all,join_lookup]
    exact frame_output source.boundary source.ok source.routing visit n
  have valid := lookup_cuts (v := input.api.kind)
    ((library _).certified (frame_control source.boundary visit))
  exact ⟨parts.lookupAt (outer.inside (cuts.window n)),cuts.tape n,
    ⟨parts,outer,cuts,run,read,⟨_,_,_,_,_,_,_,_,_,_,visit,rfl,valid,join⟩,rfl,rfl⟩,
    ⟨_,_,_,_,_,_,_,_,_,_,visit,now,rfl⟩,RoleTokens.lookup_all
      (read.1.trans (Window.join join).symm)⟩

theorem SessionRole.current (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input b parts) :
    ∃ p t, LookupRole (monitored table obj setup w device) (decode table point)
      input b p t ∧ CurrentLookup (monitored table obj setup w device) (decode table point)
      input (sessionIndex b) t ∧ p.all = parts.all := by
  obtain ⟨_,_,_,_,reader,hasReader,found,_,rfl⟩ := run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,join⟩ := found
  rw [RoleTokens.lookup_all (hasReader.1.trans (Window.join join).symm)]
  exact reader.current source init

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

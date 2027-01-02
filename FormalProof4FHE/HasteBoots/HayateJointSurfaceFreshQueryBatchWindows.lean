module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchTurn

@[expose] public section
/-! Match the ordered callback replies to their point transcript windows at every gate. -/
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 64000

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
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push pop)
open Loop.Wiring.Prelude (ReadOnly okValue)
variable {compute : PairMethod} {num width : Nat} {tr pp : Addr} {out : Datum}
open NativeRootMessage (Digest)
open HayateRustRoles (singleGate)
variable {solo : Bool} {fields₀ : HeaderData} {packet : Datum} {digits : List Datum}
    {dims : Dimensions} {test₀ : DigitTest} {ids : Fin 4 → Digest}
    {safe : ReadOnly machine}
open Parents (Before)
open HayateRustMir (Tick)
open Loop.Wiring.Prelude (Transition)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pin : Nat} {ptr : Addr} {vs₀ : List Datum}
def queryReplies (path : List (Passage (State α T))) :=
  (Visitor.turns path).map (fun p => p.after (.localSlot 15))

def queryRowReply (vs : List Datum) := okValue 592 (.vector vs)

theorem visitor_windows
    (source : ActionSource table obj setup w device)
    (methods : QueryMethods (monitored table obj setup w device) compute)
    (std : ReadOnly (monitored table obj setup w device))
    (storage : Storage (monitored table obj setup w device))
    (stable : FixedPairs compute) (bound : num < 2^64)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth 64 start mem xs post ans stop a path)
    (now : (written start).closed.length = 1)
    (args : VisitorInput pin (enter 64 mem xs) ptr num width)
    (loaded : Visitor.known.Loaded total (Visitor.keyCell pin) [] (enter 64 mem xs)) :
    ∃ (frames : Fin total → Window) (rows : Fin total → List Datum),
      Visitor.Sequence (monitored table obj setup w device) (decode table point) input
        .known 1 total (issued 1 start stop) frames ∧
      queryReplies path = (List.ofFn rows).map queryRowReply ∧
      ∀ i, PointReturned compute knownChallenge num width (frames i).body (.vector (rows i)) := by
  have inputs := visitor_inputs storage visit.2.2.2 args loaded visit.2.2.1
  obtain ⟨size,loop⟩ := Visitor.count_turns (g := .known) storage visit.2.2.2 visit.2.2.1 loaded
  have output := selected_tape source.boundary source.ok source.routing visit
    Visitor.known.only_callbacks 1
  have seq := Visitor.event_order (g := .known) visit.2.2.2 (markAt (decode table point) 64 a)
  have split : issued 1 start stop =
      (Visitor.turns path).flatMap (fun p => issued 1 p.start p.stop) := by
    have eq := congrArg (fun spans => spans.flatMap
      (fun sp => issued 1 sp.start sp.stop)) seq
    rw [Visitor.marks,List.flatMap_map,List.flatMap_map] at eq
    exact output.trans eq
  subst total
  let atGate := fun i : Fin (Visitor.turns path).length => (Visitor.turns path)[i.val]
  have occurs (i) : atGate i ∈ path :=
    (List.mem_filter.mp (List.getElem_mem (l := Visitor.turns path) i.isLt)).1
  have turn (i : Fin (Visitor.turns path).length) := loop i.val (atGate i) (List.getElem?_eq_getElem i.isLt)
  choose frames rows read stored traces using fun i =>
    visitor_turn_draw source methods std storage stable bound visit now
      (inputs _ (occurs i)) (occurs i) (turn i)
  refine ⟨frames,rows,⟨⟨pin,?_⟩,?_⟩,?_,traces⟩
  · exact fun i => ⟨_,Visitor.callback_frame source.boundary visit (occurs i) (turn i),read i⟩
  · rw [split,flatten,List.flatMap_def]
    have step := List.map_ofFn (f := atGate) (g := fun p => issued 1 p.start p.stop)
    rw [show List.ofFn atGate = Visitor.turns path from List.ofFn_getElem] at step
    rw [step]
    exact congrArg (fun f => (List.ofFn f).flatten) (funext fun i => (read i).1)
  have replies := List.map_ofFn (f := atGate) (g := fun p => p.after (.localSlot 15))
  rw [show List.ofFn atGate = Visitor.turns path from List.ofFn_getElem] at replies
  rw [queryReplies,replies,List.map_ofFn]
  exact congrArg List.ofFn (funext stored)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

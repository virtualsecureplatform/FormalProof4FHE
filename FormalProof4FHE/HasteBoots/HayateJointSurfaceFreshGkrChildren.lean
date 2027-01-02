module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrInterval

@[expose] public section
/-! Recover the three successful GKR calls on a single execution path and transcript. -/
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
variable {data : Bytes}
open HayateRustSource (count)
structure AlgebraChild (machine : Imports (State α T)) (path : List (Passage (State α T)))
    (j k n : Nat) (us : List Token) (p : Passage (State α T)) (ev : Receipt) : Prop where
  hit : Occurs path j p
  event : p.event = some ev
  success : ∃ fuel depth post,
    Frame machine fuel depth k p.start ev.taken ev.request.values post ev.answer p.stop ∧
    passed k post
  clock : (written p.start).closed.length = n
  printed : us = issued n p.start p.stop

theorem algebra_child (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (quiet : (traffic (.body i)).ports = 0) (now : (written start).closed.length = n)
    (read : ∃ q ∈ frameEvents (decode table point) i a path, q.letter = l ∧
      us = issued n q.data.start q.data.stop)
    (loc : Located i l j) (link : ((library i).sites l).target = .body k) :
    ∃ p ev, AlgebraChild (monitored table obj setup w device) path j k n us p ev := by
  obtain ⟨q,seen,letter,eq⟩ := read
  rw [←letter] at loc link
  obtain ⟨p,ev,_,_,_,hit,event,_,data,_,frame,pass,_⟩ :=
    child_at_event source.boundary visit seen loc link
  have current := source.inner_time visit seen quiet now
  rw [data] at eq current
  exact ⟨p,ev,hit,event,⟨_,_,_,frame,pass⟩,current,eq⟩

structure AlgebraChildren (machine : Imports (State α T)) (path : List (Passage (State α T)))
    (n : Nat) (t : LookupTape) : Prop where
  products : ∃ p ev, AlgebraChild machine path 94 68 n t.requests p ev
  seed : ∃ p ev, AlgebraChild machine path 104 69 n t.top p ev
  layers : ∃ p ev, AlgebraChild machine path 114 70 n t.layers p ev

set_option maxHeartbeats 46000000 in
theorem algebra_children (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth (algebraFor v) start mem xs post ans stop a path)
    (now : (written start).closed.length = n)
    (plain : PlainAlgebra (frameEvents (decode table point) (algebraFor v) a path)) :
    AlgebraChildren (monitored table obj setup w device) path n
      ((lookupCuts (frameEvents (decode table point) (algebraFor v) a path)).tape n) := by
  let i := algebraFor v
  let es := frameEvents (decode table point) i a path
  have track : ActionPath n i (library i).plan es :=
    ⟨(library _).certified (frame_control source.boundary visit),source.reached visit n⟩
  have ⟨_,products,tree,_,_⟩ := lookup_members es
  obtain ⟨_,first,prior,_,_⟩ := lookup_cuts (v := v) track.order
  have quiet : (traffic (.body i)).ports = 0 := by cases v <;> rfl
  refine ⟨algebra_child source visit quiet now (first.event products (by decide) n) ?_ ?_,
    algebra_child source visit quiet now (prior.event tree (by decide) n) ?_ ?_,
    algebra_child source visit quiet now (track.layers_event plain) ?_ ?_⟩
  all_goals cases v <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

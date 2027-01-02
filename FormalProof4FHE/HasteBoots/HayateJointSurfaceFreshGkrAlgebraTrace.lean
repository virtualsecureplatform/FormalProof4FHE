module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraLayers

@[expose] public section
/-! Keep every GKR occurrence on the submitted caller path, including the branch-selected layer call. -/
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
structure AlgebraTrace (machine : Imports (State α T)) (i : Nat)
    (path : List (Passage (State α T))) (n : Nat) (t : LookupTape) : Prop where
  products : ∃ p ev e, AlgebraChild machine path 94 68 n t.requests p ev ∧
    Occurs path 90 e ∧ Loop.Wiring.Prelude.Walk machine i [90,92] e.mem p.mem
  seed : ∃ p ev, AlgebraChild machine path 104 69 n t.top p ev
  layers : ∀ p, Occurs path 104 p → p.after (.localSlot 7) = noMasks →
    ∃ q ev, AlgebraChild machine path 114 70 n t.layers q ev

set_option maxHeartbeats 38000000 in
theorem algebra_trace (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth (algebraFor v) start mem xs post ans stop a path)
    (now : (written start).closed.length = n) :
    AlgebraTrace (monitored table obj setup w device) (algebraFor v) path n
      ((lookupCuts (frameEvents (decode table point) (algebraFor v) a path)).tape n) := by
  let i := algebraFor v
  let es := frameEvents (decode table point) i a path
  have order := (library _).certified (frame_control source.boundary visit)
  have ⟨_,products,tree,_,_⟩ := lookup_members es
  obtain ⟨_,first,prior,_,_⟩ := lookup_cuts (v := v) order
  have quiet : (traffic (.body i)).ports = 0 := by cases v <;> rfl
  obtain ⟨p,ev,hit⟩ := algebra_child (k := 68) (j := 94) source visit quiet now
    (first.event products (by decide) n) (by cases v <;> rfl) (by cases v <;> rfl)
  obtain ⟨q,before,walk⟩ := hit.hit.segment (src := 90) (pcs := [90,92]) visit.2.2.2
    (algebra_edges v).1 (algebra_bound v) (by decide)
  refine ⟨⟨p,ev,q,hit,before,walk⟩,
    algebra_child source visit quiet now (prior.event tree (by decide) n)
      (by cases v <;> rfl) (by cases v <;> rfl),?_⟩
  intro s seed plain
  exact (algebra_children source visit now (algebra_plain visit seed plain)).layers

theorem CurrentLookup.trace (source : ActionSource table obj setup w device)
    (run : CurrentLookup (monitored table obj setup w device) (decode table point) input n words) :
    let i := algebraFor input.api.kind
    let m := monitored table obj setup w device
    ∃ fuel depth start mem xs post ans stop a path,
      VisitedFrame m (decode table point) input fuel depth i start mem xs post ans stop a path ∧
      (written start).closed.length = n ∧ AlgebraTrace m i path n words := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,now,rfl⟩ := run
  exact ⟨_,_,_,_,_,_,_,_,_,_,visit,now,algebra_trace source visit now⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionGates

@[expose] public section
/-! Show that a later key handoff cannot change the rotation tape after the first opening. -/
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

structure Started (input : Input α (State α T)) : Prop where
  empty : portsOf input.start = []
  tape : written input.start = Erasure.Tape.empty

theorem Started.aligned (init : Started input) : InStep input.start := by
  have zero := congrArg List.length init.empty
  simp only [portsOf,List.length_map,List.length_nil] at zero
  unfold InStep
  rw [init.tape,zero]
  rfl

def laterSession (n i l : Nat) :=
  match ((library i).sites l).target with
  | .body j => indexedFrame j && decide (n < firstIndex j)
  | _ => false

def quietAt (n i l : Nat) := Extent.bindings.siteOK i l || laterSession n i l

theorem ActionSource.past (source : ActionSource table obj setup w device)
    (init : Started input)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (seen : q ∈ frameEvents (decode table point) i a path)
    (late : laterSession n i q.letter = true) :
    issued n q.data.start q.data.stop = [] := by
  unfold laterSession at late
  split at late
  case h_2 => contradiction
  rename_i j dest
  simp only [Bool.and_eq_true,decide_eq_true_eq] at late
  obtain ⟨reach,frame,ret,trace⟩ := visit
  have leaves := fun e h => event_tree (point := point) (a := a)
    source.boundary source.ok source.routing frame ret trace (q := e) h
  have across := raw_across source.boundary frame.top trace (decode table point) a
  have order := raw_order source.boundary frame ret trace
    (markAt (decode table point) i a) ⟨a,start,start⟩
  have clock := reached_index source.boundary source.ok source.routing init.empty reach
  have scheduled := ordered_calls order across (scheduled_plan clock frame.top)
    (fun e h => (leaves e h).sync) q seen
  rw [dest] at scheduled
  have first := (call_index scheduled late.1).2
  have step := (tape_reach source.boundary source.ok source.routing reach).1
  have prior := (extends_at across seen (fun e h => (leaves e h).extendsTape)).1
  have before := (step.trans prior).aligned init.aligned
  have closed : n < (written q.data.start).closed.length := by rw [before,first]; exact late.2
  rw [issued,(leaves q seen).extendsTape.past n closed,List.drop_length]

theorem ActionSource.quiet (source : ActionSource table obj setup w device)
    (init : Started input)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (part : ∀ q ∈ es, q ∈ frameEvents (decode table point) i a path)
    (valid : ∀ q ∈ es, quietAt n i q.letter = true) (ver : Version) (k : Nat) :
    marks (secondary ver k) (segmentTokens n es) = [] := by
  apply Extent.collect (level := .bindings)
  intro q here
  rcases Bool.or_eq_true_iff.mp (valid q here) with localCall | later
  · exact (source.reached visit n _ (part q here)).effect localCall ver k
  rw [source.past init visit (part q here) later]
  exact Extent.nil ..

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

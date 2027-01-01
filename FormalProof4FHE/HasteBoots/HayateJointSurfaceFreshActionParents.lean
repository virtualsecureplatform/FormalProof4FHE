module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionSections

@[expose] public section
/-! Separate the lifted-prefix control condition and recover the checked gaps of the rotation and key calls. -/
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

def PrefixRoute (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) :=
  ∀ {fuel depth x mem xs post ans y a path},
    VisitedFrame machine point input fuel depth 7 x mem xs post ans y a path →
    Follows Caller.prefixed.route (frameEvents point 7 a path)

theorem ActionSource.parent (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth (role b v) start mem xs post ans stop a path)
    (lifted : b = true → v = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input) :
    ActionPath (sessionIndex b) (role b v) (parentPlan b v)
      (frameEvents (decode table point) (role b v) a path) := by
  refine ⟨?_,source.reached visit _⟩
  have order := (library _).certified (frame_control source.boundary visit)
  cases b <;> cases v <;> first | exact order | exact lifted rfl rfl visit

structure RoleTokens.Quiet (key : String) (parts : RoleTokens) : Prop where
  pre : marks key parts.pre = []
  mid : marks key parts.mid = []
  extra : marks key parts.extra = []

theorem Sections.Clean.quiet {s : Sections α T}
    (checks : s.Clean n key) (prior : List Token) : RoleTokens.Quiet key (s.tokens n prior) := by
  constructor
  · simp only [Sections.tokens,marks_append,checks.weights,List.nil_append]
    split
    · rfl
    exact checks.product
  · exact checks.lookup
  simp only [Sections.tokens,marks_append,checks.accumulator,List.nil_append]
  split
  · rfl
  exact checks.last

theorem RecordedRole.quiet (source : ActionSource table obj setup w device)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input b parts)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (ver : Version) (k : Nat) :
    RoleTokens.Quiet (secondary ver k) parts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,_,rfl⟩ := run
  exact ((source.parent visit lifted).sections_clean (parent_sections b input.api.kind) ver k).quiet _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedInterval

@[expose] public section
/-! Locate both child frames in each of the three Rust parents that use folded products. -/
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
set_option maxHeartbeats 9000000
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
open HayateRustRoles (singleGate)
inductive FoldSite where
  | fused
  | prefixed
  | key
  deriving DecidableEq

def foldSite (b : Bool) (v : Entry) : FoldSite :=
  match b,v with
  | true,.batch => .fused
  | true,_ => .prefixed
  | false,_ => .key

def FoldSite.parent : FoldSite → Nat
  | .fused => 6 | .prefixed => 7 | .key => 20

def FoldSite.weight : FoldSite → Nat
  | .fused => 136 | .prefixed => 168 | .key => 164

def FoldSite.product : FoldSite → Nat
  | .fused => 200 | .prefixed => 224 | .key => 251

def FoldSite.main : FoldSite → Bool
  | .fused | .prefixed => true | .key => false

theorem fold_parent (b : Bool) (v : Entry) (many : v ≠ .direct16) :
    role b v = (foldSite b v).parent ∧ b = (foldSite b v).main := by
  cases v <;> cases b <;> first | contradiction | exact ⟨rfl,rfl⟩

set_option maxHeartbeats 52000000 in
theorem fold_locations (b : Bool) (v : Entry) (many : v ≠ .direct16) :
    let i := role b v
    let r := roleSites b v
    let s := foldSite b v
    r.weights ≠ 0 ∧ Located i r.weights s.weight ∧
      ((library i).sites r.weights).target = .body 43 ∧
      r.product ≠ 0 ∧ Located i r.product s.product ∧
      ((library i).sites r.product).target = .body 30 := by
  cases v <;> cases b <;> first | contradiction |
    exact ⟨by decide,by decide +kernel,rfl,by decide,by decide +kernel,rfl⟩

def FoldVisit (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (s : FoldSite) (ops : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path p q ev₁ ev₂ d₁ m₁ d₂ m₂,
    VisitedFrame machine point input fuel depth s.parent start mem xs post ans stop a path ∧
    Occurs path s.weight p ∧ p.event = some ev₁ ∧
    Occurs path s.product q ∧ q.event = some ev₂ ∧
    Frame machine fuel d₁ 43 p.start ev₁.taken ev₁.request.values m₁ ev₁.answer p.stop ∧
    Frame machine fuel d₂ 30 q.start ev₂.taken ev₂.request.values m₂ ev₂.answer q.stop ∧
    passed 30 m₂ ∧ (written p.start).closed.length = sessionIndex s.main ∧
    (written q.start).closed.length = sessionIndex s.main ∧
    ops = issued (sessionIndex s.main) p.start p.stop ++ issued (sessionIndex s.main) q.start q.stop

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

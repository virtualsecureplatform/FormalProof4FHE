module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownChild

@[expose] public section
/-! Link the returned known-input query to the precise point tokens inside its own visited frame. -/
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
def KnownDraw (compute : PairMethod) (num width : Nat) (ops : List Token) (out : Datum) :=
  ∃ w, PointReturned compute knownChallenge num width ops w ∧ out = okValue 592 (value pop w)

theorem known_draw (source : ActionSource table obj setup w device)
    (methods : KnownMethods (monitored table obj setup w device) compute)
    (safe : ReadOnly (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth 59 start mem xs post ans stop a path)
    (now : (written start).closed.length = n)
    (args : KnownArgs (enter 59 mem xs) tr pp num width) (small : num < 2^64) :
    ∃ z, HasReader (monitored table obj setup w device) (decode table point) input n
      inputTrack (issued n start stop) z ∧ KnownDraw compute num width z.body ans.value := by
  obtain ⟨z,p,ev,d,m,c,qs,eq,seen,hit,event,active,part,child⟩ :=
    Focus.knownInput.child_receipt_at source visit now
  obtain ⟨_,_,pos⟩ := List.mem_iff_append.mp hit.member
  obtain ⟨valid,tail⟩ := Loop.at_tail visit.2.2.2 pos
  obtain ⟨v,ret,reply⟩ := known_reply visit.2.1 visit.2.2.1 valid hit.pc event tail
  obtain ⟨wire,tag⟩ := methods.draw safe args (hit.prefix_run visit.2.2.2)
  obtain ⟨values,heap⟩ := receipt_front valid hit.pc event wire
  have frame := child.2.1
  rw [values] at frame
  rw [←heap] at tag
  have draw := (methods.point.returned_point frame tag small ret).2
  rw [active,←part] at draw
  let z' : Window := ⟨[],z.body,[]⟩
  have body : z.body = z'.all := by simp [z',Window.all]
  exact ⟨z.inside z',⟨eq.trans (Window.join body).symm,z,z',seen,
    ⟨rfl,rfl,seen.childFrame⟩,body,rfl⟩,v,draw,reply⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

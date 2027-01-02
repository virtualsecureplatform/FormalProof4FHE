module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceShift

@[expose] public section
/-! Retain the caller and callee receipts for each nested verifier transcript window. -/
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
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
/-- Every nested window is taken from the callee named by the preceding
receipt. The final frame records the actual transcript and the return value. -/
def Descent.Chain (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (fuel n : Nat) :
    {i j : Nat} → Descent i j → State α T → Heap → List Datum → Reply → State α T →
      List Token → Prop
  | _,_,.self i,start,mem,xs,ans,stop,ops =>
    ∃ depth post a path,
      VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
      ops = issued n start stop
  | _,_,.next f track,start,mem,xs,ans,stop,ops =>
    ∃ depth post a path p ev,
      VisitedFrame machine point input fuel depth f.parent start mem xs post ans stop a path ∧
      Occurs path f.block p ∧ p.event = some ev ∧
      (∃ q ∈ frameEvents point f.parent a path, q.data.start = p.start) ∧
      Chain machine point input fuel n track p.start ev.taken ev.request.values ev.answer p.stop ops

theorem Descent.linked (track : Descent i j)
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path) (n : Nat) :
    ∃ z, issued n start stop = z.all ∧
      Reached (monitored table obj setup w device) (decode table point) input n track z ∧
      Chain (monitored table obj setup w device) (decode table point) input fuel n track
        start mem xs ans stop z.body := by
  induction track generalizing depth start mem xs post ans stop a path with
  | self i =>
    let us := issued n start stop
    exact ⟨⟨[],us,[]⟩,by simp [Window.all,us],
      ⟨rfl,rfl,_,_,_,_,_,_,_,_,_,_,visit,rfl⟩,_,_,_,_,visit,rfl⟩
  | next f rest ih =>
    obtain ⟨z,p,ev,_,_,_,_,eq,seen,hit,event,line,child,slice⟩ :=
      f.at_visit boundary ok routing visit n
    obtain ⟨inner,join,later,links⟩ := ih child
    have connected := slice.trans join
    exact ⟨z.inside inner,eq.trans (Window.join connected).symm,
      ⟨_,_,seen,later,connected,rfl⟩,_,_,_,_,_,_,visit,hit,event,line,links⟩

def LinkedBody (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (v : Entry) (lab pc : Nat)
    (track : Descent i j) (ops : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path q p ev,
    VisitedFrame machine point input fuel depth (role b v) start mem xs post ans stop a path ∧
    q ∈ frameEvents point (role b v) a path ∧ q.letter = lab ∧ q.data.start = p.start ∧
    Occurs path pc p ∧ p.event = some ev ∧
    Descent.Chain machine point input fuel (sessionIndex b) track
      p.start ev.taken ev.request.values ev.answer p.stop ops

def LinkedReader (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (v : Entry) (lab pc : Nat)
    (track : Descent i j) (us : List Token) (z : Window) :=
  (us = z.all ∧ LinkedBody machine point input b v lab pc track z.body) ∧
    Descent.Reached machine point input (sessionIndex b) track z

theorem RoleChild.linked (track : Descent i j)
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (child : RoleChild (monitored table obj setup w device) (decode table point)
      input b v l k i us) :
    ∃ z, LinkedReader (monitored table obj setup w device) (decode table point)
      input b v l k track us z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q,p,ev,_,_,_,_,outer,seen,tag,start,hit,event,call,rfl⟩ := child
  obtain ⟨z,eq,walk,links⟩ := track.linked boundary ok routing call (sessionIndex b)
  exact ⟨_,⟨eq,_,_,_,_,_,_,_,_,_,_,q,p,ev,outer,seen,tag,start,hit,event,links⟩,walk⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

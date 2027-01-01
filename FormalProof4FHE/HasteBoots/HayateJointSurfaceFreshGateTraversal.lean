module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateParent

@[expose] public section
/-! Apply the Rust visitor theorem at the site selected in a reached verifier transcript. -/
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
structure Visitor.Source (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (total : Nat) : Prop where
  origin : ∃ packet, KeyOrigin machine input packet total
  counts : RotationNumbers machine point input total
  standard : ∃ radix other, PreludeMethods machine radix other ∧
    ReadOnlyAt machine 19 38 (keyRadix radix)
  fits : total < 2^64

def Visitor.Traversal (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (g : Visitor) (n total : Nat) (us : List Token) :=
  ∃ pin, Calls machine point input g n total (atTranscript pin g) g.extra us

theorem Visitor.traversal
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Source (monitored table obj setup w device) (decode table point) input total)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth g.parent start mem xs post ans stop a path)
    (seen : q ∈ frameEvents (decode table point) g.parent a path)
    (site : q.letter = g.letter) (n : Nat) :
    Traversal (monitored table obj setup w device) (decode table point) input g n total
      (issued n q.data.start q.data.stop) := by
  have link := g.linked
  rw [←site] at link
  obtain ⟨p,_,_,_,_,here,_,args,span,child⟩ := child_at_event boundary visit seen link.1 link.2
  obtain ⟨⟨_,init⟩,counts,⟨_,_,std,read⟩,fit⟩ := src
  obtain ⟨pin,known⟩ := g.parent_data init counts std read visit.1 (here.prefix_run visit.2.2.2)
  have ready := loaded args known fit child.2.1.size
  rw [span]
  exact ⟨pin,calls boundary ok routing init.storage child ready n⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

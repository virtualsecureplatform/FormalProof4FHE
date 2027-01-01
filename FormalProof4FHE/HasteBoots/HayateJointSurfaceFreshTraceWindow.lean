module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceFocus

@[expose] public section
/-! Decompose a reached frame and keep the exact tape of its child. -/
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
/-- The events before a designated private call, the call itself, and the
remaining events up to frame return. All three parts include append operations. -/
structure Window where
  before : List Token
  body : List Token
  after : List Token

def Window.all (z : Window) := z.before ++ (z.body ++ z.after)

def Window.inside (outer inner : Window) : Window :=
  ⟨outer.before ++ inner.before,inner.body,inner.after ++ outer.after⟩

theorem Window.join {outer inner : Window} (eq : outer.body = inner.all) :
    (outer.inside inner).all = outer.all := by
  simp [inside,all,eq,List.append_assoc]

def Cut.window (n : Nat) (c : Cut α T) : Window := ⟨c.before n,c.tokens n,c.after n⟩

def FrameTape (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i n : Nat) (us : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path,
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
    us = issued n start stop

theorem frame_output
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth i start mem xs post ans stop a path) (n : Nat) :
    issued n start stop = segmentTokens n (frameEvents (decode table point) i a path) := by
  obtain ⟨_,frame,ret,trace⟩ := visit
  have across := raw_across boundary frame.top trace (decode table point) a
  exact (emits_across (n := n) across
    fun _ h => (event_tree boundary ok routing frame ret trace h).emits n).read

theorem child_output
    (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path)
    (seen : q ∈ frameEvents point i a path)
    (loc : Located i q.letter j)
    (link : ((library i).sites q.letter).target = .body k) (n : Nat) :
    FrameTape machine point input k n (issued n q.data.start q.data.stop) := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,child⟩ := child_at_event boundary visit seen loc link
  exact ⟨_,_,_,_,_,_,_,_,_,_,child,by rw [eq]; rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupSource

@[expose] public section
/-! Identify the child, top-product, first fold and close operations as reachable Rust frames. -/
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
open Caller.Messages (turnList)
variable {frames : Fin total → Window} {raw : RoleTokens}
    {span : HayateRustRun.Span α (State α T)}
variable {r : GateWindows total}
variable {words : LookupTape} {cuts : LookupCuts α T}
    {part : Window}
structure LookupTape.Methods (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (t : LookupTape) : Prop where
  child : FrameTape machine point input 67 n t.beginChild
  products : FrameTape machine point input 68 n t.requests
  top : FrameTape machine point input 69 n t.top
  finish : FrameTape machine point input 71 n t.close

theorem at_child_cut {c : Cut α T}
    (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path)
    (found : c.Inside (frameEvents point i a path)) (valid : c.Valid l) (nz : l ≠ 0)
    (loc : Located i l j) (link : ((library i).sites l).target = .body k) (n : Nat) :
    FrameTape machine point input k n (c.tokens n) := by
  obtain ⟨q,seen,num,eq⟩ := valid.event found nz n
  rw [eq]
  rw [←num] at loc link
  exact child_output boundary visit seen loc link _

set_option maxHeartbeats 32000000 in
theorem LookupCuts.From.methods (boundary : Cells.Boundary machine)
    (seen : LookupCuts.From machine point input n us cuts) :
    LookupTape.Methods machine point input n (cuts.tape n) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,rfl,steps,_⟩ := seen
  have ⟨child,products,top,_,close⟩ :=
    lookup_members (frameEvents point (algebraFor input.api.kind) a path)
  obtain ⟨opened,first,tree,_,closed⟩ := steps
  refine ⟨at_child_cut (j := 88) boundary visit child opened (by decide) ?_ ?_ n,
    at_child_cut (j := 94) boundary visit products first (by decide) ?_ ?_ n,
    at_child_cut (j := 104) boundary visit top tree (by decide) ?_ ?_ n,
    at_child_cut (j := 223) boundary visit close closed (by decide) ?_ ?_ n⟩
  all_goals cases input.api.kind <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

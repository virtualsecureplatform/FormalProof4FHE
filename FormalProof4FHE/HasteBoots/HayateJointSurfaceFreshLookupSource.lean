module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupTape

@[expose] public section
/-! Attach the recorded lookup cuts to their actual inner algebra method and execution. -/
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
def LookupCuts.From (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (us : List Token) (cuts : LookupCuts α T) :=
  let i := algebraFor input.api.kind
  ∃ fuel depth start mem xs post ans stop a path,
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
    cuts = lookupCuts (frameEvents point i a path) ∧ cuts.Valid ∧ us = (cuts.window n).all

theorem lookup_algebra
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (read : FrameTape (monitored table obj setup w device) (decode table point)
      input (algebraFor input.api.kind) n us) :
    ∃ cuts, LookupCuts.From (monitored table obj setup w device) (decode table point)
      input n us cuts := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,rfl⟩ := read
  let es := frameEvents (decode table point) (algebraFor input.api.kind) a path
  have order := (library _).certified (frame_control boundary visit)
  refine ⟨lookupCuts es,_,_,_,_,_,_,_,_,_,_,visit,rfl,lookup_cuts order,?_⟩
  rw [LookupCuts.all,join_lookup]
  exact frame_output boundary ok routing visit n

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupMethods

@[expose] public section
/-! Preserve every emitted token while isolating the linked lookup from the decomposition wrapper. -/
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
/-- Move the preflight and wrapper messages to their adjacent parent
segments. The child interval starts at child_mult and ends at finish_child. -/
def RoleTokens.lookupAt (p : RoleTokens) (z : Window) : RoleTokens :=
  { p with mid := p.mid ++ z.before, lookup := z.body, extra := z.after ++ p.extra }

theorem RoleTokens.lookup_all (eq : parts.lookup = part.all) :
    (parts.lookupAt part).all = parts.all := by
  simp only [lookupAt,all,eq,Window.all,List.append_assoc]

def LookupRole (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (parts : RoleTokens) (t : LookupTape) :=
  let n := sessionIndex b
  ∃ raw branch cuts, ReaderRole machine point input b raw ∧
    HasReader machine point input n (lookupTrack b input.api.kind) raw.lookup branch ∧
    LookupCuts.From machine point input n branch.body cuts ∧
    t = cuts.tape n ∧ parts = raw.lookupAt (branch.inside (cuts.window n))

theorem LookupRole.body (run : LookupRole machine point input b parts words) :
    parts.lookup = words.all := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := run
  rfl

theorem LookupRole.methods (boundary : Cells.Boundary machine)
    (run : LookupRole machine point input b parts words) :
    LookupTape.Methods machine point input (sessionIndex b) words := by
  obtain ⟨_,_,_,_,_,site,rfl,_⟩ := run
  exact site.methods boundary

theorem lookup_role
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input b parts) :
    ∃ adjusted t, LookupRole (monitored table obj setup w device) (decode table point)
      input b adjusted t ∧ adjusted.all = parts.all := by
  obtain ⟨branch,eq,inside⟩ := (lookupTrack b input.api.kind).read boundary ok routing
    (run.lookup_frame boundary)
  obtain ⟨cuts,site⟩ := lookup_algebra boundary ok routing inside.body
  refine ⟨_,_,⟨parts,branch,cuts,run,⟨eq,inside⟩,site,rfl,rfl⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,join⟩ := site
  exact RoleTokens.lookup_all (eq.trans (Window.join join).symm)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

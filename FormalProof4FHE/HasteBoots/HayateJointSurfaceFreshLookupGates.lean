module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupSession

@[expose] public section
/-! Retain the recovered rotation and switch frame sequences after isolating the GKR child. -/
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
theorem SessionRole.rotation_frames
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Visitor.Source (monitored table obj setup w device) (decode table point) input total)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input true parts)
    (size : input.api.kind = .direct16 → total = 1)
    (fused : input.api.kind ≠ .general17) :
    ∃ r : GateWindows total, RotationFrames (monitored table obj setup w device)
      (decode table point) input parts r := by
  obtain ⟨_,_,_,_,old,_,_,_,rfl⟩ := run
  obtain ⟨windows,seen⟩ := old.rotation_frames boundary ok routing src size fused
  cases seen with
  | direct eq sample zero => exact ⟨_,.direct eq sample zero⟩
  | fused eq sample steps => exact ⟨_,.fused eq sample steps⟩

theorem SessionRole.switch_frames
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Visitor.Source (monitored table obj setup w device) (decode table point) input total)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input false parts)
    (size : input.api.kind = .direct16 → total = 1) :
    ∃ r : GateWindows total, SwitchFrames (monitored table obj setup w device)
      (decode table point) input parts r := by
  obtain ⟨_,_,_,_,old,_,_,_,rfl⟩ := run
  obtain ⟨windows,seen⟩ := old.switch_frames boundary ok routing src size
  cases seen with
  | direct eq sample zero => exact ⟨_,.direct eq sample zero⟩
  | batch eq sample steps => exact ⟨_,.batch eq sample steps⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

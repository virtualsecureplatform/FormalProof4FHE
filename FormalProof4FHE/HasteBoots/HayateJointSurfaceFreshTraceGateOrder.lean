module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceGroup

@[expose] public section
/-! The recorded gate windows imply the entire order, including all point and zero calls. -/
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
theorem RotationFrames.order (run : RotationFrames machine point input parts r)
    (roleRun : ReaderRole machine point input true parts) :
    parts.lead ++ parts.turn = turnList r.lead r.turn := by
  cases run with
  | direct => simp [turnList,flatten,List.ofFn_succ,GateWindows.lead,GateWindows.turn,Window.stream]
  | fused kind _ seq =>
    rw [roleRun.batch (by rw [kind]; intro h; contradiction),List.nil_append]
    exact seq.ordered

theorem RotationFrames.query (run : RotationFrames machine point input parts r) (i : Fin total) :
    PointRead machine point input 0 (r.lead i) (r.queries i) := by
  cases run with
  | direct _ sample => exact sample
  | fused _ sample => exact sample i

theorem RotationFrames.zero_call (run : RotationFrames machine point input parts r) (i : Fin total) :
    FrameTape machine point input 25 0 (r.products i).body := by
  cases run with
  | direct _ _ zero => exact zero
  | fused _ _ seq => exact seq.reader_frame i

theorem SwitchFrames.order (run : SwitchFrames machine point input parts r) :
    parts.digits = flatten r.digits ∧ parts.turn = turnList r.lead r.turn := by
  cases run with
  | direct _ sample =>
    simp [turnList,flatten,List.ofFn_succ,GateWindows.digits,GateWindows.lead,GateWindows.turn,
      Window.stream,sample.all]
  | batch _ known steps => exact ⟨known.all,steps.ordered⟩

theorem SwitchFrames.no_pad (run : SwitchFrames machine point input parts r)
    (boundary : Cells.Boundary machine) (i : Fin total) : r.lead i = [] := by
  cases run with
  | direct => rfl
  | batch _ _ steps => exact steps.no_pad boundary i

theorem SwitchFrames.query (run : SwitchFrames machine point input parts r) (i : Fin total) :
    FrameTape machine point input 51 1 (r.queries i).body := by
  cases run with
  | direct _ sample => exact sample.pointFrame
  | batch _ known => exact known.reader_frame i

theorem SwitchFrames.zero_call (run : SwitchFrames machine point input parts r) (i : Fin total) :
    FrameTape machine point input 25 1 (r.products i).body := by
  cases run with
  | direct _ _ zero => exact zero
  | batch _ _ steps => exact steps.reader_frame i

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceGateOrder

@[expose] public section
/-! Continue the actual section scan through later mandatory events. -/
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
variable {ids js : List Nat}

theorem cut_rest (present : LabelsIn ((l::ids).filter (· != 0) ++ js) es) :
    LabelsIn (ids.filter (· != 0) ++ js) (cutCall l es).rest := by
  apply (cut_call (l := l) (ids := ids.filter (· != 0) ++ js) (es := es) ?_).2
  by_cases h : l = 0 <;> simpa [List.filter_cons,h] using present

theorem sections_rest (r : RoleSites) (expected : LabelsIn (r.labels ++ js) es) :
    LabelsIn js (sections r es).last.rest := by
  rw [RoleSites.labels] at expected
  have later := cut_rest (cut_rest (cut_rest (cut_rest (cut_rest (cut_rest (cut_rest expected))))))
  exact later

theorem last_accumulator (order : Follows prefixed.plan es) :
    LabelsIn [14,15] (sections (roleSites true .general17) es).last.rest := by
  apply sections_rest
  exact calls_present order (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

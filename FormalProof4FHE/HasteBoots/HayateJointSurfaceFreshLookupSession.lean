module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupRole

@[expose] public section
/-! Show that narrowing the lookup does not shift the endpoint inputs, order or prefix samples. -/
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
def SessionRole (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (parts : RoleTokens) :=
  ∃ t, LookupRole machine point input b parts t

theorem SessionRole.rotation (run : SessionRole machine point input true parts) :
    parts.digits = [] := by
  obtain ⟨_,_,_,_,old,_,_,_,rfl⟩ := run
  exact old.rotation

theorem SessionRole.switch (run : SessionRole machine point input false parts) :
    parts.lead = [] := by
  obtain ⟨_,_,_,_,old,_,_,_,rfl⟩ := run
  exact old.switch

theorem SessionRole.batch (run : SessionRole machine point input true parts)
    (many : input.api.kind ≠ .direct16) : parts.lead = [] := by
  obtain ⟨_,_,_,_,old,_,_,_,rfl⟩ := run
  have empty := old.batch many
  exact empty

theorem SessionRole.final_samples (boundary : Cells.Boundary machine)
    (run : SessionRole machine point input true parts) (kind : input.api.kind = .general17) :
    ∃ z, FinalSamples.Source machine point input z ∧ parts.tail = z.window.all := by
  obtain ⟨_,_,_,_,old,_,_,_,rfl⟩ := run
  have result := old.final_samples boundary kind
  exact result

theorem SessionRole.rotation_order (steps : RotationFrames machine point input parts r)
    (run : SessionRole machine point input true parts) :
    parts.lead ++ parts.turn = turnList r.lead r.turn := by
  cases steps with
  | direct => simp [turnList,flatten,List.ofFn_succ,GateWindows.lead,GateWindows.turn,Window.stream]
  | fused kind _ seq =>
    rw [run.batch (by rw [kind]; intro h; contradiction),List.nil_append]
    exact seq.ordered

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

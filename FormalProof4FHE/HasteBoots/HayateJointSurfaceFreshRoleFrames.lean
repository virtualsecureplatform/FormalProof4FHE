module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRequired

@[expose] public section
/-! Every successful projected API call enters the rotation and switching frames. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {k l : Nat} {v : Entry}

theorem Entered.outer (started : Entered lib pick entry s.id)
    (boundary : Cells.Boundary lib) : Entered lib pick entry s.kind.outer := by
  cases s with
  | direct16 | batch16 => exact started
  | nand17 => exact started.child (l := 2) boundary rfl rfl
  | wired17 =>
    have next := started.child (k := v17.id) (l := 2) boundary rfl rfl
    exact next.child (l := 2) boundary rfl rfl

theorem Entered.rotation (started : Entered lib pick entry s.id)
    (boundary : Cells.Boundary lib) : Entered lib pick entry (role true s.kind) := by
  have front := started.outer (s := s) boundary
  cases s <;> exact front.child (l := 12) boundary rfl rfl

theorem Entered.switch (rot : Entered lib pick entry (role true v))
    (boundary : Cells.Boundary lib) : Entered lib pick entry (role false v) := by
  cases v with
  | direct16 =>
    have hand := rot.child (k := handoff.id) (l := 22) boundary rfl rfl
    exact hand.child (l := 1) boundary rfl rfl
  | batch =>
    have hand := rot.child (k := handoffs.id) (l := 15) boundary rfl rfl
    exact hand.child (l := 1) boundary rfl rfl
  | general17 =>
    have hand := rot.child (k := handoffs.id) (l := 20) boundary rfl rfl
    exact hand.child (l := 1) boundary rfl rfl

theorem reached_roles (boundary : Cells.Boundary lib)
    (done : children lib fuel depth (rootId entry.api) entry.start entry.heap
      (Port.arguments entry.api entry.gates) = some (Port.success,entry.stop)) :
    ∀ b, Entered lib pick entry (role b entry.api.kind) := by
  have front := Entered.first (pick := pick) (entry := entry) done
  have main := front.rotation (s := entry.api) boundary
  rintro (_|_)
  · exact main.switch (v := entry.api.kind) boundary
  exact main

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

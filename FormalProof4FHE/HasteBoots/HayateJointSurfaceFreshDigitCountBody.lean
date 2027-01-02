module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountIterator

@[expose] public section
/-! Check the batch loop edges and the lifetime of the gate and range locals. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Loop.Wiring.Scratch (keyMore keyMore_ok)
variable {P : Nat → Prop} {z : Nat}
def digitBody : List Nat :=
  [99,101,103,106,110,114,119,124,129,133,139,144,149,153,155,157]

def digitReturnPath : List Nat := keyMore.drop 3

inductive CountPhase
  | outside | seed | ready | test | finish | item | check
  deriving DecidableEq

def countPhase (j : Nat) : CountPhase :=
  match j with
  | 93 => .seed
  | 94 => .ready
  | 95 => .test
  | 96 => .finish
  | 97 => .item
  | n => if digitBody.contains n then .check else
         if digitReturnPath.contains n then .ready else .outside

def followsGate (j t : Nat) : Prop :=
  countPhase t = .outside ∨
  (j,t) ∈ [(91,93),(93,94),(94,95),(95,96),(95,97),(97,99),(157,160)] ∨
  (countPhase j = .check ∧ countPhase t = .check ∧ j ∈ digitBody) ∨
  (countPhase j = .ready ∧ countPhase t = .ready ∧ j ∈ keyMore)

instance (j t : Nat) : Decidable (followsGate j t) := by
  unfold followsGate
  infer_instance

def simpleGateSteps : List Nat := [99,101,103,106,110,114,119,133,149,153,155,157]

set_option maxHeartbeats 200000000 in
theorem gate_loop_cert :
    edgeChecks 20 (fun j t => decide (followsGate j t)) = true ∧
    simpleGateSteps.all (safeAt [100,105] 20) = true := by decide +kernel

theorem CountMethods.gate_locals (methods : CountMethods lib)
    (edge : OnEdge lib 20 j t mem after) (body : j ∈ digitBody) :
    SavedSlots [100,105] mem after := by
  by_cases usual : j ∈ simpleGateSteps
  · exact (edge.count_hop methods).guarded gate_loop_cert.2 usual
  have rem : j = 124 ∨ j = 129 ∨ j = 139 ∨ j = 144 := by
    simp only [digitBody,simpleGateSteps,List.mem_cons,List.not_mem_nil,or_false] at body usual
    tauto
  rcases rem with rfl | rfl | rfl | rfl
  · exact methods.scan_saved (d := 131) (fn := 156) edge.transition rfl rfl (.inr rfl) rfl (by decide)
  · exact methods.scan_saved (d := 129) (fn := 86) edge.transition rfl rfl (.inl rfl) rfl (by decide)
  · exact methods.scan_saved (d := 139) (fn := 156) edge.transition rfl rfl (.inr rfl) rfl (by decide)
  exact methods.scan_saved (d := 137) (fn := 86) edge.transition rfl rfl (.inl rfl) rfl (by decide)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

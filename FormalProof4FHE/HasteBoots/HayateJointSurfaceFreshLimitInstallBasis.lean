module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitStackedCharge

@[expose] public section
/-! The standard rotation and key-switch guards now protect all three decomposition records. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}

theorem BasisStorage.of_origin {entry : Input α S} {packet : Datum}
    (init : KeyOrigin lib entry packet k) : BasisStorage lib := by
  refine ⟨?_,?_,
    fun _ _ => init.storage.protects (by decide)⟩
  · intro j inside
    have ordinary : rotationBasisPath.all (Parents.outside [60] 6) = true := by decide +kernel
    exact foreign_shield init.host.foreign (List.all_eq_true.mp ordinary j inside)
  intro j inside _
  have ordinary : prefixBasisPath.all (Parents.outside [40] 7) = true := by decide +kernel
  exact foreign_shield init.host.foreign (List.all_eq_true.mp ordinary j inside)

def costFrames : List Nat := [14,16,22,24,62,66,76,77,80,86,87,90,91]

theorem cost_base {ad : StatementAdapters} {r : RosterMethods} {checker : PureFn}
    (active : i ∈ costFrames) : baseSite ad r checker i j = true := by
  simp only [costFrames,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cost_regular (active : i ∈ costFrames) :
    Cells.deferred i j = false ∧ Parents.monitored i = false := by
  simp only [costFrames,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

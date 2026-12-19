module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftSelected

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRegistered

open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirLiftSource (Rep Target Lift Pairs Rows physical merged check equation original entry expand)
open WhirPulled (Lane Vector Source lift base)
open WhirUsedSources (Bank Id source rep)
open WhirGkrTerminal (Data point)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube foldAll)
open NativeRootMessage (Digest)
noncomputable section

variable {m n p u : ℕ} {s : Setup} (a : Memory) (z : K)

open WhirNativeFractionLiftRoute (Routed Route rotation switching moved)
open WhirStageReader (Spec Branch Package resize make)
open WhirHonestWorldReader (reader)
open WhirHonestChainWriter (Flags write)
open WhirHonestPointers (Plan)
open InputIndexedOracle (World)

open WhirHonestNativeStage (branch)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMaskStage (put Init)
open WhirHonestNativeAnchor (attach)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeProjection (Projection)
open WhirHonestNativePacked (Storage Words Consistent stageFrom)
open WhirNativeFractionLiftPreserve (Holds)
open WhirGkrTerminal (Column)
open WhirLookupLayout (Req)
open InputIndexedOracle (Input)
variable {r : ℕ} (proj : Projection s r) (c : Chain s equations gates)
    (cols : Req s.keys → Column (Fin proj.slots))
    (x : Words proj c) (v : Storage proj c x) (same : Consistent proj c x)
    (ok : ∀ b k i, WhirHonestColumns.entry (x b k) (cols i) ∈ (s.keys.get i).table)
    (bl : Blinding r) (init : Init) (hd : Input)

theorem registered (f : Route) (loc : ∀ i j, (v.location i j).map Fin.val = f i.val j.val) :
    Holds (branch (attach (put (install bl (stageFrom proj c cols x v same ok)) init) hd))
      proj.depth proj.alloc.off f :=
  ⟨rfl,fun _ => rfl,fun i j => loc i.val (FlatMatrixFold.index _ j)⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRegistered

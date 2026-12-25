module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPreserve

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftStored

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
variable {q r h k : ℕ} {d : Data s} {c : Chain s n m}
    {cfg : Spec d.shape.extra r}
    (b : Branch c d cfg) (low off : ℕ) (f : Route)

open WhirNativeFractionLiftPreserve (Holds retarget initialized replaced written)
open WhirHonestPackageSampler (Recipe left right fill assemble)
open WhirHonestStageRegistry (payloads entry)
variable {t : Setup} {l : Spec p r} {g : Spec q h} (pkg : Package l g s t n m k)

structure Both : Prop where
  top : Holds pkg.left 16 29000 rotation
  bottom : Holds pkg.right 9 30000 switching

theorem stored (pr : Digest) (fuel : ℕ) (w : World) (x : Recipe l g s t n m k)
    (prev : Both x.base) : Both (entry pr fuel a w x) := by
  let msg := payloads pr fuel a w x
  let y := fill x msg
  exact ⟨written a y.left _ _ _ (left x) x.flags.left
      (replaced x.base.left _ _ _ msg.1 prev.top),
    written a y.right _ _ _ (right x) x.flags.right
      (replaced x.base.right _ _ _ msg.2 prev.bottom)⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftStored

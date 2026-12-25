module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftHeads

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftFinal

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

open WhirNativeFractionLiftRoute (Routed Route rotation switching atRow firstRow routeFold routed)
open WhirNativeFractionLiftCoeff (raw lanes)
open WhirNativeFractionLiftDual (dual form pulled)
open WhirNativeFractionGateLocations (L R)
open WhirNativeFractionTermLayout (reset)
open WhirNativeFractionTermNative (TopValues BottomValues)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeComparisons (br ks)
open WhirNativeFractionMaskRows (geometric)
open ExtensionQuery (coefficients coefficients_encoded evaluate)

open WhirNativeFractionLiftDual (weighted identity added)
open WhirNativeFractionLiftPhysical (last)
open WhirNativeFractionLiftTable (triple)
open WhirNativeFractionLiftRank (Fixed before position)
open WhirStageAllocation (rank)

open WhirNativeFractionLiftSlot (slot Triple weights rotate switch)
open WhirNativeFractionLiftCoeff (contribution)

open WhirNativeFractionLiftGroup (portion gathered group topWeights)
open WhirNativeFractionPbsSlots (coverage)
open WhirLiftSource (Target)
open WhirUsedSources (count)

open WhirNativeFractionLiftBank (bank left right)
open WhirNativeFractionMaskPackage (Placed)
open WhirNativeFractionTermPackage (Native)
open WhirNativeFractionAuxTerminal (lifts)
open WhirStageReader (Spec Package make)
open WhirGkrCircuit (Plan)
variable {q r h k : ℕ} {l : Spec p r} {g : Spec q h}
    (pkg : Package l g L R n m k)
    (uL : Fin 18 → Digest) (uR : Fin 25 → Digest)
local notation "D" => blind uL
local notation "E" => switchBank uR
local notation "BL" => Data.bank D
local notation "BR" => Data.bank E

open WhirNativeFractionLiftPackage (applied column)
open WhirNativeFractionLiftStored (Both)

theorem result (placed : Placed pkg) (routes : Both pkg)
    (native : Native uL uR pkg.job.layout) :
    lifts a z (make pkg) = eval a (column z uL uR pkg.job.layout.plan) :=
  applied a z pkg uL uR placed ⟨routes.top,routes.bottom⟩ native

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftFinal

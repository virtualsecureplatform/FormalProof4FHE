module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftTable

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPhysical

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

variable {m n p : ℕ} {s : Setup} (a : Memory) (z : K)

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

open WhirNativeFractionLiftTable (triple folded)
variable (u : Fin 18 → Digest) (v : Fin 25 → Digest)
local notation "D" => blind u
local notation "E" => switchBank v

def last (c : Chain L n m) (j : Fin 3) : K :=
  point c ⟨2+(j.val+16),by change 2+(j.val+16) < 20+1; omega⟩

theorem top (c : Chain L n m) (f : TopValues)
    (b : Lift c (reset D f)) (h : Routed c (reset D f) b 16 29000 rotation)
    (i : Rep (reset D f)) :
    raw a c (reset D f) b i = basis.equivFun (triple a i.val.val (last c 0) (last c 1)) := by
  rw [routed a c _ b h]
  exact folded a i.val.val (last c)

theorem bottom (c : Chain R n m) (f : BottomValues)
    (b : Lift c (reset E f)) (h : Routed c (reset E f) b 9 30000 switching)
    (i : Rep (reset E f)) :
    raw a c (reset E f) b i = basis.equivFun (pad a (30000+i.val.val*4)) := by
  rw [routed a c _ b h]
  unfold pad
  rw [LinearEquiv.apply_symm_apply]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftPhysical

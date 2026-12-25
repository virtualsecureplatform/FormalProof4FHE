module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRank

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftSlot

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

abbrev Triple := (Fin 4 → K) × (Fin 4 → K) × (Fin 4 → K)
def weights (z x y : K) : Triple :=
  (dual z ((1-x)*(1-y)), dual z (x*(1-y)), dual z ((1-x)*y))

def rows (i : ℕ) (p : K) (w : Triple) :=
  let j := firstRow i
  pulled (29000 + 4*j) p w.1 ++ pulled (29004 + 4*j) p w.2.1 ++
    pulled (29008 + 4*j) p w.2.2

def slot (z : K) (w : Option Triple) (i : ℕ) (p : K) :=
  match w with
  | some v => geometric (15082+4*i) (-p) z ++ rows i p v
  | none => geometric (26727+4*i) (-p) z ++ geometric (30000+4*i) p z

variable (x y : K) (i : ℕ) (q : K)

theorem rotate :
    eval a (slot z (some (weights z x y)) i q) =
      q * (form z (triple a i x y) - form z (pad a (15082+i*4))) := by
  simp only [slot,weights,rows,triple,eval_append,weighted,identity,added]
  rw [show 29004 + 4 * firstRow i = 29000 + (firstRow i+1)*4 by omega,
      show 29008 + 4 * firstRow i = 29000 + (firstRow i+2)*4 by omega,
      Nat.mul_comm 4 i,Nat.mul_comm 4 (firstRow i)]
  ring

theorem switch :
    eval a (slot z none i q) =
      q * (form z (pad a (30000+i*4)) - form z (pad a (26727+i*4))) := by
  simp only [slot,eval_append,identity,Nat.mul_comm 4 i]
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftSlot

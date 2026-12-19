module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxLayer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxBranch

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec full design allRows)
open WhirAuxBuilder (Linear Patch)
open WhirMultiplicity (circuit Lookup)
noncomputable section

variable {n m k : ℕ} {s br ks : Setup} (a : Memory) (z : K)

open WhirGkrLayout (Chain)
open WhirNativeFractionAuxSplit (portion pair)
open WhirNativeFractionAuxTop (topPart top)
open WhirNativeFractionAuxLayer (layerPart layers)

def branch (c : Chain s n m) : Terms := topPart z c ++ layerPart z c

def pairTerms (d : Plan br ks n m k) : Terms := branch z d.left ++ branch z d.right

theorem columns (d : Plan br ks n m k) :
    portion a z (full d) = eval a (pairTerms z d) := by
  have both : portion a z (WhirTopCircuit.both (design d)) =
        eval a (topPart z d.left) + eval a (topPart z d.right) := by
    rw [← top,← top]
    exact pair a z _ _
  rw [full,pair,both,WhirGkrCircuit.inner,pair,layers,layers,pairTerms,branch,branch]
  simp only [eval_append]
  ac_rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxBranch

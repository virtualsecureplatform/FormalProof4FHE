import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAdaptGates

/-! # Exact invariance of mistake probabilities for each error vector -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Active" => {j : Edge k // live k l j}
local notation "Perm" => Equiv.Perm (Fin (dimension l))


theorem loss_eq (h : Room) (i j : Active) (f : Trial k l) (s : Secret l) (X : Batch l) :
    loss k h j.val (reroute k h (move k i j) f) s False X =
    loss k h i.val f (s ∘ move k i j) False (Pair.act (move k i j) X) := by
  simp only [loss,bad,reroute,Function.comp_apply,restored]

theorem risk_eq (h : Room) (i j : Active) (f : Trial k l) :
    exactRisk k h j.val (reroute k h (move k i j) f) = exactRisk k h i.val f := by
  let σ := move k i j
  unfold exactRisk
  apply Fintype.expect_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool))
  intro s
  apply Fintype.expect_equiv (Pair.rows σ)
  intro A
  change _ = flag (loss k h i.val f (s ∘ σ) False
    (Pair.rows σ A,binaryEmbed (s ∘ σ) ᵥ* Pair.rows σ A))
  rw [Pair.mask_eq,loss_eq]
  rfl

theorem mistake_eq (ρ : Flood) (h : Room) (i j : Active) (f : Trial k l) :
    mistake k ρ h j.val (reroute k h (move k i j) f) = mistake k ρ h i.val f := by
  let σ := move k i j
  unfold mistake rate
  apply Fintype.expect_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool))
  intro s
  apply Fintype.expect_equiv (Pair.rows σ)
  intro A
  apply congrArg (expectation _)
  funext e
  change _ = flag (loss k h i.val f (s ∘ σ) False
    (Pair.rows σ A,binaryEmbed (s ∘ σ) ᵥ* Pair.rows σ A + e))
  rw [Pair.mask_eq,loss_eq]
  rfl

end Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

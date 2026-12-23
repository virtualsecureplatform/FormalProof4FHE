import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingLaw

/-! # Transporting errors to the zero orientation -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing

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


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded.Adaptive (left right)

theorem bad (h : Room) (o : Fin n) (F : Plans) (s : Secret l) (Y : Batch l) (x : Vec)
    (ha : (glue k h o (F x)).accept Y = true)
    (hb : ¬ (mag (phase k (liftBits k h s) ((glue k h o (F x)).answer Y) -
      eval k o s x)).natAbs ≤ rootFactor k) :
    wrong k h o F s Y x ∨ wrong k h o F (toggle o s) (mirror o Y) x := by
  change joint k o (F x) Y = true at ha
  change ¬ (mag (((F x).answer Y).2 - dotProduct (binaryEmbed (liftBits k h s))
    ((glue k h o (F x)).answer Y).1 - eval k o s x)).natAbs ≤ rootFactor k at hb
  rw [dot_glue,eval] at hb
  cases hs : s o
  · left
    refine ⟨hs,ha,Or.inl ?_⟩
    simpa [hs] using hb
  · right
    refine ⟨by simp [toggle,hs],?_,Or.inr ?_⟩
    · rw [joint,twice,Bool.and_comm]
      exact ha
    rw [twice,dotProduct_add]
    simp only [hs,ite_true] at hb
    convert hb using 4
    abel

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

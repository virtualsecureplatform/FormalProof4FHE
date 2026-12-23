import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexTransfer

/-! # Disclosure and translation in the reindexed experiment -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


theorem cross_disclosed (hk : ww ≤ width ℓ) (r : Places) (σ : Order d k)
    (F : JointTest k) (x : NoiseT) :
    cross_rowMean k hk r (fun s e A ↦
      flag (F (maskOff k (inside k σ) s) (basicRows k A s (e+x)) = true)) =
    cross_exteriorMean k hk r σ (fun b ↦ F (zeroFill k σ b) ∘ addRows k (fun j ↦ (0,x j))) := by
  have he (t : Secret k) (A : Coefficients k) (s : Secret k) (e : NoiseT) :
      outputValue k (F t ∘ addRows k (fun j ↦ (0,x j)))
        (basicRows k A s e) =
      flag (F t (basicRows k A s (e+x)) = true) := by
    have ht : addRows k (fun j ↦ (0,x j)) (basicRows k A s e) =
        basicRows k A s (e+x) := by
      funext j
      simp [addRows,basicRows,add_assoc]
    unfold outputValue
    rw [Function.comp_apply,ht]
    cases F t (basicRows k A s (e+x)) <;> simp [flag]
  simp only [cross_exteriorMean,zero_disclose,he]

theorem cross_density (σ : Order d k) (F : JointTest k) (Y : System k) :
    (𝔼 b, uniformMean k (F (zeroFill k σ b) ∘ addRows k Y)) =
    outerDensity k (inside k σ) F := by
  rw [← disclose_uniform k σ]
  simp only [zero_disclose,density_add_rows,outerDensity]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

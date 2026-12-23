import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedCap

/-! # An exponential comparison of sampling probabilities -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable (p : Plan k) (f : Guess k) (r : Generator k)

/-- The floor keeps the cap positive even for a secret outside the sampler's range. -/
noncomputable def allowance (s : Secret k) (v : View k) :=
  threshold k * Sampler.prob (r v) s + (1/2:ℝ)^k

theorem allowance_nn (s : Secret k) (v : View k) : 0 ≤ allowance k r s v := by
  have ht : 0 ≤ threshold k := by unfold threshold; positivity
  exact add_nonneg (mul_nonneg ht (Sampler.nn _ _)) (by positivity)

theorem allowance_mean : baseMean k (allowance k r) ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  unfold allowance
  rw [← base_additive,base_constant]
  refine add_le_add (base_light k _ ?_ ?_) le_rfl
  · intro s v
    exact mul_nonneg (by unfold threshold; positivity) (Sampler.nn _ _)
  intro v
  rw [← Finset.mul_sum]
  have h : ∑ s, Sampler.prob (r v) s = 1 := by
    simp only [Sampler.prob,← Finset.expect_sum_comm]
    simp
  rw [h,mul_one]

noncomputable def coveredMass (s : Secret k) (v : View k) :=
  ∑ y ∈ roots (Feedback.step k p f v),
    if Sampler.prob (r v) y ≤ allowance k r s v then Sampler.prob (r v) y else 0

theorem covered_mass_bound (s : Secret k) (v : View k) :
    coveredMass k p f r s v ≤
      Sampler.Capped.mass (Feedback.step k p f v) (r v) (allowance k r s v) := by
  apply Finset.sum_le_sum
  intro y _
  split
  · exact le_min le_rfl ‹_›
  exact le_min (Sampler.nn _ _) (allowance_nn k r s v)

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (U : ∀ j, Generator j) (P B T : Polynomial ℕ)
  (hl : Hard size)
  (hf : ∀ j, Fits j (F j) (P.eval j))
  (hsamp : ∀ j, Sampler.Gates.Small j (U j) B)
include hl hf hsamp

theorem allowance_secure :
    negligible (fun j ↦ ENNReal.ofReal
      (capMean j (plan j) (F j) (U j) (allowance j (U j)))) := by
  apply cap_secure F plan U P B hl hf hsamp _ (fun j ↦ allowance_nn j _)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (allowance_mean j _))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible)

theorem covered_secure :
    negligible (fun j ↦ ENNReal.ofReal
      (baseMean j (coveredMass j (plan j) (F j) (U j)))) := by
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (base_mono j (covered_mass_bound j _ _ _))) (allowance_secure F plan U P B hl hf hsamp)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

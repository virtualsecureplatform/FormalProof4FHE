import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBias

/-! # Statistical simulation given a full opening and bounded leakage about the other -/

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


open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)

theorem leakage_energy (s : Secret k) (leak : Secret k → Label)
    (J : Label → CType → ℝ) (hj : ∀ l C, |J l C| ≤ 1) :
    (expectation secrets fun t ↦ (biasAt k s (J (leak t)) t)^2) ≤ (1/2:ℝ)^k := by
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  have hb : ∑ t, (biasAt k s (J (leak t)) t)^2 ≤ (Fintype.card (Y × Label) : ℝ) := by
    trans ∑ t, ∑ l, (biasAt k s (J l) t)^2
    · exact Finset.sum_le_sum fun t _ ↦ Finset.single_le_sum
        (f := fun l ↦ (biasAt k s (J l) t)^2) (fun l _ ↦ sq_nonneg _) (Finset.mem_univ (leak t))
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ bias_budget k s (J l) (hj l))).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,mul_comm]
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  simpa only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    using capacity_bound k

noncomputable def leakError (s : Secret k) (leak : Secret k → Label)
    (J : Label → CType → ℝ) :=
  expectation secrets fun t ↦ |biasAt k s (J (leak t)) t|

theorem leak_bound (s : Secret k) (leak : Secret k → Label)
    (J : Label → CType → ℝ) (hj : ∀ l C, |J l C| ≤ 1) :
    (leakError k s leak J)^2 ≤ (1/2:ℝ)^k := by
  refine (square_mean _ _).trans ?_
  simp only [sq_abs]
  exact leakage_energy k s leak J hj

abbrev LeakFamily := Secret k → Secret k → Label
abbrev Tests := Secret k → Label → CType → ℝ

noncomputable def simulated (leak : LeakFamily k) (J : Tests k) :=
  expectation secrets fun s ↦ expectation secrets fun t ↦ expectation matrices (J s (leak s t))

noncomputable def actualDraw (leak : LeakFamily k) (J : Tests k) :=
  expectation secrets fun s ↦ expectation secrets fun t ↦ expectation matrices fun C ↦
    J s (leak s t) (plant k s t C)

theorem simulation (leak : LeakFamily k) (J : Tests k) (hj : ∀ s l C, |J s l C| ≤ 1) :
    |actualDraw k leak J - simulated k leak J|^2 ≤ (1/2:ℝ)^k := by
  rw [sq_abs,actualDraw,simulated,← SquaredBias.expectation_sub]
  refine (square_mean _ _).trans ?_
  conv_rhs => rw [← expectation_const secrets ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro s
  rw [← SquaredBias.expectation_sub]
  exact (square_mean _ _).trans (leakage_energy k s (leak s) (J s) (hj s))

theorem simulation_small (leak : ∀ j, LeakFamily j) (J : ∀ j, Tests j)
    (hj : ∀ j s l C, |J j s l C| ≤ 1) : negligible (fun j ↦ ENNReal.ofReal
      |actualDraw j (leak j) (J j) - simulated j (leak j) (J j)|) :=
  SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) (negligible_of_le
    (fun j ↦ ENNReal.ofReal_le_ofReal (simulation j _ _ (hj j)))
    DiscreteGaussianTail.half_pow_negligible)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

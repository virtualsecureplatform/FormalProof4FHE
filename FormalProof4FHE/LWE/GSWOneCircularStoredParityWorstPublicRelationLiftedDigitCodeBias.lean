import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePulse

/-! # Total squared bias of tests on the planted matrix -/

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


noncomputable def biasAt (s : Secret k) (J : CType → ℝ) (t : Secret k) :=
  (expectation matrices fun C ↦ J (plant k s t C)) - expectation matrices J

noncomputable def combination (s : Secret k) (a : Secret k → ℝ) (C : CType) :=
  ∑ t, a t * pulse k s t C

theorem combination_dot (s : Secret k) (a : Secret k → ℝ) (J : CType → ℝ) :
    (expectation matrices fun C ↦ combination k s a C * J C) =
      ∑ t, a t * biasAt k s J t := by
  simp only [combination,Finset.sum_mul,mul_assoc]
  rw [Span.sum_E _ (fun t C ↦ a t * (pulse k s t C * J C))]
  simp only [expectation_const_mul,pulse_bias,biasAt]

theorem combination_energy (s : Secret k) (a : Secret k → ℝ) :
    (expectation matrices fun C ↦ (combination k s a C)^2) ≤ Q * ∑ t, (a t)^2 := by
  simp only [sq,combination_dot,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  unfold biasAt
  rw [← pulse_bias]
  simp_rw [mul_comm (pulse k s t _)]
  rw [combination_dot,Finset.sum_eq_single t]
  · unfold biasAt
    rw [← pulse_bias]
    have h := mul_le_mul_of_nonneg_left (pulse_norm k s t) (sq_nonneg (a t))
    nlinarith only [h]
  · intro u _ hu
    unfold biasAt
    rw [← pulse_bias,pulse_orthogonal k s u t hu,mul_zero]
  simp

theorem bias_budget (s : Secret k) (J : CType → ℝ) (hj : ∀ C, |J C| ≤ 1) :
    ∑ t, (biasAt k s J t)^2 ≤ Q := by
  let a := biasAt k s J
  let U := combination k s a
  have ht : (expectation matrices fun C ↦ 2 * Q * (U C * J C)) ≤
      expectation matrices fun C ↦ (U C)^2 + Q^2 := by
    apply Span.mono_E
    intro C
    have h : (J C)^2 ≤ 1 := by rw [← sq_abs]; nlinarith [hj C,abs_nonneg (J C)]
    nlinarith only [sq_nonneg (U C - Q * J C),mul_le_mul_of_nonneg_left h (sq_nonneg Q)]
  unfold U at ht
  rw [expectation_const_mul,combination_dot,expectation_add,expectation_const] at ht
  have he := combination_energy k s a
  have hh : 0 < Q := by positivity
  apply le_of_mul_le_mul_left _ hh
  change Q * (∑ t, (a t)^2) ≤ Q * Q
  change 2 * Q * (∑ t, a t * a t) ≤ _ at ht
  simp only [← sq] at ht
  nlinarith only [ht,he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

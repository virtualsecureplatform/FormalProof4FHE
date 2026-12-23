import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeAdvice

/-! # Controlling the planting bias on a real subspace of responses -/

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

noncomputable def densityForm (s : Secret k) (C : CType) : SpaceV →ₗ[ℝ] ℝ where
  toFun x := ∑ t, x t * pulse k s t C
  map_add' x y := by simp only [PiLp.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.mul_sum,mul_assoc]

theorem density_energy (s : Secret k) (x : SpaceV) :
    (expectation matrices fun C ↦ (densityForm k s C x)^2) ≤ Q * ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  exact combination_energy k s (fun t ↦ x t)

theorem span_energy (s : Secret k) (U : Submodule ℝ SpaceV) (X : CType → U) :
    (expectation matrices fun C ↦ densityForm k s C (X C).val)^2 ≤
      (expectation matrices fun C ↦ ‖(X C).val‖^2) * (Module.finrank ℝ U * Q) := by
  let b := stdOrthonormalBasis ℝ U
  let φ := fun C ↦ (densityForm k s C).comp U.subtype
  let J := fun C ↦ φ C (X C)
  let g := fun C ↦ ‖X C‖^2
  have hz (C) (h : g C = 0) : J C = 0 := by
    have hx : X C = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    simp only [J,hx,map_zero]
  refine (SearchFiber.cauchy matrices J g (fun _ ↦ sq_nonneg _) hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · trans expectation matrices fun C ↦ ∑ i, (φ C (b i))^2
    · apply Span.mono_E
      intro C
      by_cases h : g C = 0
      · rw [h,div_zero]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)),mul_comm]
      unfold J
      conv_lhs => rw [← b.sum_repr' (X C),map_sum]
      simp only [map_smul,smul_eq_mul]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [b.sum_sq_inner_right]
    rw [Span.sum_E _ (fun i C ↦ (φ C (b i))^2)]
    trans ∑ _i : Fin (Module.finrank ℝ U), Q
    · apply Finset.sum_le_sum
      intro i _
      have ht := density_energy k s (b i).val
      rw [show ‖(b i).val‖ = 1 from b.orthonormal.norm_eq_one i,one_pow,mul_one] at ht
      exact ht
    simp
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  exact Span.mono_E _ fun _ ↦ sq_nonneg _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

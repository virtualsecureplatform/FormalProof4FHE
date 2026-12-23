import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePlant

/-! # Second moment of the number of successes per modular target -/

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



open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)

theorem fiber_energy {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (c : A → B) (f : A → ℝ) :
    (∑ s, f s)^2 ≤ (Fintype.card B : ℝ) *
      ∑ s, ∑ t, if c s = c t then f s * f t else 0 := by
  let u := fun y ↦ ∑ s, if c s = y then f s else 0
  have he : ∑ y, u y = ∑ s, f s := by
    unfold u
    rw [Finset.sum_comm]
    simp
  have ht : ∑ y, (u y)^2 = ∑ s, ∑ t, if c s = c t then f s * f t else 0 := by
    simp only [sq,u,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum,mul_ite,mul_zero]
    simp only [@eq_comm _ (c s)]
  rw [← he,← ht,← Finset.card_univ]
  exact sq_sum_le_card_mul_sum_sq

noncomputable def singleMean (J : CType → Secret k → ℝ) :=
  expectation ($ᵗ CType) fun C ↦ expectation secrets (J C)

noncomputable def twins (J : CType → Secret k → ℝ) :=
  expectation secrets fun s ↦ expectation secrets fun t ↦
    if s = t then 0 else expectation ($ᵗ CType) fun C ↦
      J (plant k s t C) s * J (plant k s t C) t

local notation "Q" => (Fintype.card (Y) : ℝ)

noncomputable def energy (J : CType → Secret k → ℝ) (C : CType) (s t : Secret k) :=
  Q * (if imageOf k C s = imageOf k C t then J C s * J C t else 0)

theorem energy_lower (J : CType → Secret k → ℝ) :
    singleMean k J ^ 2 ≤ expectation ($ᵗ CType) fun C ↦
      expectation secrets fun s ↦ expectation secrets (energy k J C s) := by
  refine (square_mean _ _).trans ?_
  apply Span.mono_E
  intro C
  simp only [SquaredBias.expectation_uniform_eq_sum_div,energy,← Finset.sum_div,
    ← Finset.mul_sum,div_pow,div_div,← sq]
  exact div_le_div_of_nonneg_right (fiber_energy (imageOf k C) (J C)) (by positivity)

theorem twins_lower (J : CType → Secret k → ℝ) (hj : ∀ C s, |J C s| ≤ 1) :
    singleMean k J ^ 2 ≤ twins k J + (1/2:ℝ)^k := by
  refine (energy_lower k J).trans ?_
  rw [swap ($ᵗ CType) secrets]
  unfold twins
  conv_rhs => rhs; rw [← expectation_const secrets ((1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  rw [swap ($ᵗ CType) secrets]
  have he : expectation secrets (fun t ↦ if s = t then Q else 0) ≤ (1/2:ℝ)^k := by
    simpa only [SquaredBias.expectation_uniform_eq_sum_div,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      using sparse_target k
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← expectation_add]
  apply Span.mono_E
  intro t
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl,ite_eq_left rfl,zero_add]
    conv_rhs => rw [← expectation_const ($ᵗ CType) Q]
    apply Span.mono_E
    intro C
    simp only [energy,ite_true]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← sq,← sq_abs]; nlinarith [hj C s,abs_nonneg (J C s)])
  rw [ite_eq_right h,ite_eq_right h,add_zero]
  unfold energy
  rw [expectation_const_mul]
  exact (plant_law k s t h (fun C ↦ J C s * J C t)).ge

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

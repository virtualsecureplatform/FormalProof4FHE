import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeExtension

/-! # A linear rank bound on events supported on the planted constraint -/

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

def SupportedOn (s : Secret k) (J : Panel k) : Prop :=
  ∀ C t, J C t = 1 → t ∈ alternatives k s C

theorem planted_scaling (s : Secret k) (J : Panel k)
    (hj : BitPanel k J) (hs : SupportedOn k s J) :
    plantedMean k s J = Q * singleMean k J := by
  rw [singleMean,swap matrices secrets,← expectation_const_mul,plantedMean]
  apply congrArg (expectation _)
  funext t
  have hz (C) (hn : ¬(s ≠ t ∧ imageOf k C s = imageOf k C t)) : J C t = 0 :=
    (hj C t).resolve_right fun h ↦ hn (Finset.mem_filter.mp (hs C t h)).2
  by_cases h : s = t
  · have he (C) : J C t = 0 := hz C (by simp [h])
    simp only [he,expectation_const,mul_zero]
  rw [plant_law k s t h (fun C ↦ J C t)]
  apply congrArg (fun x : ℝ ↦ Q * x)
  apply congrArg (expectation _)
  funext C
  split
  · rfl
  next he => exact (hz C (by simp [he])).symm

theorem planted_rank (s : Secret k) (J : Panel k)
    (hj : BitPanel k J) (hs : SupportedOn k s J) :
    plantedMean k s J * (Q - 1)^2 ≤ (panelRank k J : ℝ) := by
  have hh := panel_bound k s J hj
  rw [planted_scaling k s J hj hs] at hh ⊢
  have hn : 0 ≤ singleMean k J := by
    conv_lhs => rw [← expectation_const matrices (0:ℝ)]
    apply Span.mono_E
    intro C
    conv_lhs => rw [← expectation_const secrets (0:ℝ)]
    apply Span.mono_E
    intro t
    rcases hj C t with h|h <;> norm_num [h]
  rcases hn.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
    positivity
  apply le_of_mul_le_mul_right _ h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  exact le_trans (by apply le_of_eq; ring) hh

theorem planted_fraction (s : Secret k) (J : Panel k)
    (hj : BitPanel k J) (hs : SupportedOn k s J) :
    plantedMean k s J ≤ 4 * ((panelRank k J : ℝ) / Dcard) := by
  have hq : 2 ≤ Q := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    have hv : 2 ≤ modulus k ^ D := by
      unfold modulus size
      rw [← pow_mul]
      exact Nat.le_self_pow (by unfold scale; positivity) _
    exact_mod_cast hv
  have hn : 0 ≤ plantedMean k s J := by
    conv_lhs => rw [← expectation_const secrets (0:ℝ)]
    apply Span.mono_E
    intro t
    conv_lhs => rw [← expectation_const matrices (0:ℝ)]
    apply Span.mono_E
    intro C
    rcases hj (plant k s t C) t with h|h <;> norm_num [h]
  rw [size_identity,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ht : Q^2 ≤ 4*(Q-1)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left ht hn,planted_rank k s J hj hs]

noncomputable def incidence (s : Secret k) : Panel k := fun C t ↦
  if t ∈ alternatives k s C then 1 else 0

theorem incidence_barrier (s : Secret k) :
    (1 - 1 / Dcard) * (Q-1)^2 ≤ (panelRank k (incidence k s) : ℝ) := by
  have he : plantedMean k s (incidence k s) = 1 - 1 / Dcard := by
    have hm (t : Secret k) (C : CType) :
        incidence k s (plant k s t C) t = 1 - (if s = t then (1:ℝ) else 0) := by
      by_cases h : s = t
      · simp [incidence,alternatives,h]
      simp [incidence,alternatives,h,plant_eq k s t h C]
    simp only [plantedMean,hm,expectation_const,SquaredBias.expectation_sub]
    rw [SquaredBias.expectation_uniform_eq_sum_div]
    simp
  rw [← he]
  apply planted_rank
  · intro C t
    unfold incidence
    split <;> simp
  intro C t h
  by_contra hn
  simp [incidence,hn] at h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

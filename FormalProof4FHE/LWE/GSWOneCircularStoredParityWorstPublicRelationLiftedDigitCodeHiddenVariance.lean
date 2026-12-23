import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenCovariance

/-! # Variance of arbitrary anchored subsets with partially disclosed LWE entries -/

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

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

theorem hidden_cov_row (hj : j ∉ T) (S : Finset (Secret k)) (hs : S ⊆ side k j true)
    (t : Secret k) (ht : t ∈ S) :
    (∑ u ∈ S, hiddenMean k T (fun C ↦ centeredHit k 0 t C * centeredHit k 0 u C)) ≤
      Q + (2:ℝ)^T.card * modulus k := by
  refine (Finset.sum_le_sum (fun u hu ↦ hidden_cov_le k T j hj t u
    (Finset.mem_filter.mp (hs ht)).2 (Finset.mem_filter.mp (hs hu)).2)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left ht,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast agreements_card k T t S) (Nat.cast_nonneg _))

theorem hidden_square {I : Type} (S : Finset I) (f : I → CType → ℝ) :
    hiddenMean k T (fun C ↦ (∑ t ∈ S, f t C)^2) =
      ∑ t ∈ S, ∑ u ∈ S, hiddenMean k T (fun C ↦ f t C * f u C) := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [hidden_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [hidden_sum]
  simp_rw [mul_comm _ (f t _)]

theorem hidden_variance (hj : j ∉ T) (S : Finset (Secret k)) (hs : S ⊆ side k j true) :
    hiddenMean k T (fun C ↦ (∑ t ∈ S, centeredHit k 0 t C)^2) ≤
      (S.card:ℝ) * (Q + (2:ℝ)^T.card * modulus k) := by
  rw [hidden_square k T S (centeredHit k 0)]
  conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  exact hidden_cov_row k T j hj S hs t ht

noncomputable def anchoredCount (C : CType) :=
  ((side k j true).filter fun t ↦ imageOf k C t = 0).card

noncomputable def anchoredMass (C : CType) := (anchoredCount k j C : ℝ) / Q

theorem centered_count (C : CType) :
    (∑ t ∈ side k j true, centeredHit k 0 t C) = Q^2 * (anchoredMass k j C - 1/2) := by
  simp only [centeredHit,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one,sides_half,hit,← Finset.sum_filter,anchoredMass,anchoredCount]
  have hq : 0 < Q := by positivity
  field_simp

noncomputable def varianceBound :=
  1/Q + (2:ℝ)^T.card * modulus k / Q^2

theorem mass_variance (hj : j ∉ T) :
    hiddenMean k T (fun C ↦ (anchoredMass k j C - 1/2)^2) ≤ varianceBound k T := by
  have h := hidden_variance k T j hj (side k j true) (Finset.Subset.refl _)
  simp only [centered_count,mul_pow,hidden_factor,sides_half] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Q^2)^2)
  refine h.trans ?_
  unfold varianceBound
  have hq : 0 < Q := by positivity
  field_simp
  nlinarith [show 0 ≤ (2:ℝ)^T.card * modulus k by positivity]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

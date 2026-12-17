import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePower

/-! # Low rank approximation of the actual exact recovery indicator -/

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

theorem supported_gap (s : Secret k) (J : Panel k) (hj : BitPanel k J)
    (hs : SupportedOn k s J) :
    plantedMean k s J ^ 2 ≤ 4 * gapOf k s J ^ 2 := by
  have hq : 2 ≤ Q := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    have hv : 2 ≤ modulus k ^ D := by
      unfold modulus size
      rw [← pow_mul]
      exact Nat.le_self_pow (by unfold scale; positivity) _
    exact_mod_cast hv
  rw [gapOf,planted_scaling k s J hj hs,← sub_one_mul,mul_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem approximate_bound (s : Secret k) (J A : Panel k)
    (hj : BitPanel k J) (hs : SupportedOn k s J) :
    plantedMean k s J ^ 2 ≤ 8 * ((panelRank k A : ℝ) / Dcard + powerOf k (J - A)) := by
  let U := panelSpace k A
  have hv (C) : profile k A C ∈ U := Submodule.subset_span (Set.mem_range_self C)
  have ht : powerOf k J ≤ 1 := by
    rw [supported_power k s J hj hs]
    conv_rhs => rw [← expectation_const secrets (1:ℝ)]
    apply Span.mono_E
    intro t
    conv_rhs => rw [← expectation_const matrices (1:ℝ)]
    apply Span.mono_E
    intro C
    rcases hj (plant k s t C) t with h|h <;> norm_num [h]
  have hp : gapOf k s (projected k U J) ^ 2 ≤ (panelRank k A : ℝ) / Dcard := by
    have hu (C) : profile k (projected k U J) C ∈ U :=
      (U.orthogonalProjectionOnto (profile k J C)).property
    refine (gap_power k s _ U hu).trans ?_
    exact mul_le_of_le_one_right (by positivity) ((projected_power k J U).trans ht)
  have hr := (gap_unrestricted k s (remainder k U J)).trans (error_power k J U A hv)
  refine (supported_gap k s J hj hs).trans ?_
  rw [gap_split k s J U]
  nlinarith only [hp,hr,sq_nonneg (gapOf k s (projected k U J) - gapOf k s (remainder k U J))]

abbrev Approximation := Context k → Panel k

noncomputable def expense (f : Guess k) (A : Approximation k) :=
  contextMean k fun u ↦ (panelRank k (A u) : ℝ) / Dcard + powerOf k (exactPanel k f u - A u)

theorem exact_mean (f : Guess k) :
    paired k (rightAnswer k f) =
      contextMean k fun u ↦ plantedMean k u.2.2.2 (exactPanel k f u) := by
  unfold paired contextMean
  apply congrArg (average k)
  funext H E e
  apply congrArg (expectation _)
  funext s
  unfold plantedMean
  apply congrArg (expectation _)
  funext t
  by_cases h : s = t
  · subst t
    simp [exactPanel,alternatives,expectation_const]
  rw [ite_eq_right h]
  apply congrArg (expectation _)
  funext C
  have he := plant_eq k s t h C
  simp only [exactPanel,alternatives,Finset.mem_filter,Finset.mem_univ,true_and,he,Ne,
    h,not_false_eq_true,and_self,rightAnswer,predict_query,evaluateAt]
  split_ifs <;> first | norm_num; done | grind

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)

theorem context_square (J : Context k → ℝ) :
    contextMean k J ^ 2 ≤ contextMean k (fun u ↦ (J u)^2) := by
  unfold contextMean average
  refine (square_mean _ _).trans (Span.mono_E _ fun H ↦ ?_)
  refine (square_mean _ _).trans (Span.mono_E _ fun E ↦ ?_)
  refine (square_mean _ _).trans (Span.mono_E _ fun e ↦ ?_)
  exact square_mean _ _

theorem expense_bound (f : Guess k) (A : Approximation k) :
    (paired k (rightAnswer k f))^2 ≤ 8 * expense k f A := by
  rw [exact_mean]
  refine (context_square k _).trans ?_
  simp only [expense,contextMean,average,← expectation_const_mul]
  exact Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
    Span.mono_E _ fun s ↦ approximate_bound k s _ (A (H,E,e,s)) (exact_bit k f (H,E,e,s))
      (exact_support k f (H,E,e,s))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelAnchor

/-! # Comparing arbitrary binary payoffs under row randomization and isolation -/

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


theorem single_sum (J : BoundedPanel k) :
    singleMean k J.val = (∑ t, expectation matrices (fun C ↦ J.val C t)) / Q^2 := by
  rw [singleMean,swap matrices secrets,SquaredBias.expectation_uniform_eq_sum_div,size_identity]

theorem panel_pos (J : BoundedPanel k) (t : Secret k) :
    0 ≤ expectation matrices (fun C ↦ J.val C t) := by
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  exact Span.mono_E _ fun C ↦ (J.property _ _).1

theorem unique_le_single (J : BoundedPanel k) (j : Fin N) :
    uniqueMean k j J ≤ singleMean k J.val := by
  refine (unique_comparison k j J).1.trans ?_
  rw [single_sum,anchoredMean]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun t _ _ ↦ panel_pos k J t) (by positivity)

theorem single_upper (J : BoundedPanel k) :
    singleMean k J.val ≤ 1 / Q + ∑ j : Fin N, anchoredMean k j J := by
  rw [single_sum]
  let a := fun t ↦ expectation matrices (fun C ↦ J.val C t)
  have h (t : Secret k) :
      a t ≤ (if t = blank k then (1:ℝ) else 0) + ∑ j, if t j then a t else 0 := by
    by_cases he : t = blank k
    · rw [ite_eq_left he]
      refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
      · conv_rhs => rw [← expectation_const matrices (1:ℝ)]
        exact Span.mono_E _ fun C ↦ (J.property _ _).2
      split
      · exact panel_pos k J _
      exact le_rfl
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    have hu : t j = true := by simpa [blank] using hj
    rw [ite_eq_right he,zero_add]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ if t i then a t else 0)
      (fun i _ ↦ ?_) (Finset.mem_univ j))
    · simp [hu]
    split
    · exact panel_pos k J _
    exact le_rfl
  have hh := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ h t
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_comm] at hh
  refine (div_le_div_of_nonneg_right hh (sq_nonneg Q)).trans ?_
  rw [add_div,Finset.sum_div]
  refine add_le_add ?_ ?_
  · apply one_div_le_one_div_of_le (by positivity)
    have hq : 1 ≤ Q := by exact_mod_cast (Fintype.card_pos (α := Y))
    exact le_self_pow₀ hq (by decide)
  simp only [anchoredMean,side,Finset.sum_filter,a]
  exact le_rfl

theorem unique_best (J : BoundedPanel k) :
    ∃ j : Fin N, singleMean k J.val ≤ 1/Q + (N:ℝ) * (4 * uniqueMean k j J + 4 * (1/Q)) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun l ↦ uniqueMean k l J) Finset.univ_nonempty
  refine ⟨j,(single_upper k J).trans (add_le_add le_rfl ?_)⟩
  conv_rhs => lhs; rw [← Fintype.card_fin N,← Finset.card_univ]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro l hl
  exact (unique_comparison k l J).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left (hj l hl) (by norm_num)) (by exact le_of_eq (by ring)))

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem unique_decay (J : ∀ j, BoundedPanel j) :
    negligible (fun j ↦ ENNReal.ofReal (singleMean j (J j).val)) ↔
    ∀ l : ∀ j, Fin (dimension j),
      negligible (fun j ↦ ENNReal.ofReal (uniqueMean j (l j) (J j))) := by
  constructor
  · exact fun h l ↦ negligible_of_le
      (fun j ↦ ENNReal.ofReal_le_ofReal (unique_le_single j _ (l j))) h
  intro h
  choose l hl using fun j ↦ unique_best j (J j)
  let p : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_le ?_ (negligible_ofReal_add inverse_small (scaled p
    (negligible_ofReal_add (scaled 4 (h l)) (scaled 4 inverse_small))))
  intro j
  have hn : p.eval j = dimension j := by
    simp [p,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn]
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hl j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

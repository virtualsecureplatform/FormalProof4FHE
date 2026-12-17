import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitClusters

/-! # Dense records required for finding short relations on fresh matrices -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Rigidity.Public.Rows.Projection (raw)

theorem parity_bound (hk : 3 ≤ k) (G : Algorithm k) :
    success k G ≤ wins k (reader k G) + ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  rw [original,mean_score]
  conv_rhs => rhs; rw [← expectation_const secrets ((1/2:ℝ)^k + (1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  simp only [reader,encode,raw,readView_storeTranscript]
  refine le_trans ?_ (add_le_add le_rfl (unique_bound k hk s))
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  change good k G X ≤ (if result k G X = s then (1:ℝ) else 0) +
      if ¬uniqueSigns k s X then 1 else 0
  unfold good
  by_cases hu : uniqueSigns k s X
  · by_cases hv : validVec k (table k X) (G (table k X))
    · have h : result k G X = s := exact_bits k s X _ hu hv
      simp [h,hu,hv]
    simp [hv,hu]
    split <;> norm_num
  simp only [ite_eq_left hu]
  split_ifs <;> norm_num

theorem necessary (hl : Hard size) (B : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (G j) (B.eval j))
    (hs : ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j)))) :
    ¬negligible (fun j ↦ ENNReal.ofReal (clusters j (reader j (G j)))) := by
  intro hc
  apply hs
  have hw : negligible (fun j ↦ ENNReal.ofReal (wins j (reader j (G j)))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add (cluster_transfer hl B
      (fun j ↦ reader j (G j)) (fun j ↦ small j _ (hg j))) hc)
    intro j
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hw (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (parity_bound j hj _)

theorem failure_iff_dense (hl : Hard size) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j))) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (clusters j (reader j (G j)))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [failure_iff_matrix hn]
  constructor
  · rintro ⟨B,G,hg,hs⟩
    exact ⟨B,G,hg,hs,necessary hl B G hg hs⟩
  rintro ⟨B,G,hg,hs,_⟩
  exact ⟨B,G,hg,hs⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

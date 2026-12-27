import FormalProof4FHE.LWE.GSWOneCircularResponseRankTranslate

/-! # Mean rank over the full mask and the fresh decision game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open ResponseEnergy (signal rate average baseline point bias energy origin)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D

def shifted (A : Mask) (w : Body) : ProbComp (Body) := do
  let s ← $ᵗ K
  let e ← tape
  return signal k s A e + w

theorem contraction (d : offer) (A : Mask) :
    (translates (bias k d A)).rank ≤ (translates (rate k d A)).rank := by
  refine lift_rank _ (shifted k A) _ fun i j ↦ ?_
  have he : expectation ($ᵗ (Body)) (translates (rate k d A) i) = baseline k d A := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact Fintype.expect_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
  rw [he]
  simp only [shifted,SquaredBias.expectation_bind_nested,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,ResponseEnergy.bias,
    ResponseEnergy.average,point,translates,of_apply,add_sub_assoc]

noncomputable def meanRank (d : offer) := 𝔼 A, ((translates (rate k d A)).rank:ℝ)

/-- Translation rank after averaging over the secret and original error, then centering. -/
noncomputable def activeRank (d : offer) := 𝔼 A, ((translates (bias k d A)).rank:ℝ)

theorem active_le (d : offer) : activeRank k d ≤ meanRank k d :=
  Finset.expect_le_expect fun A _ ↦ Nat.cast_le.mpr (contraction k d A)

theorem recovery (d : offer) : (origin k d)^2 ≤ activeRank k d * energy k d :=
  mean (bias k d) _ (fun _ ↦ le_rfl)

theorem square_le (d : offer) {C : ℝ} (hc : activeRank k d ≤ C) :
    (origin k d)^2 ≤ C * energy k d := by
  refine (recovery k d).trans (mul_le_mul_of_nonneg_right hc ?_)
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem active (hl : Hard dimension) (P B : Polynomial ℕ) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (hr : ∀ᶠ i in atTop, activeRank i (d i) ≤ ((B.eval i:ℕ):ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) := by
  apply (ResponseEnergy.original_iff hl P d hd).mpr
  apply SearchFiber.decay_of_square _ (fun i ↦ abs_nonneg _)
  obtain ⟨ε,he,h⟩ := ResponseEnergy.secure hl P
  refine negligible_of_eventuallyLE ?_ (scaled B he)
  filter_upwards [hr,h] with i hi ht
  exact ENNReal.ofReal_le_ofReal ((square_le i (d i) hi).trans
    (mul_le_mul_of_nonneg_left (ht (d i) (hd i)) (Nat.cast_nonneg _)))

/-- The ranks are averaged over all masks. No circuit for the rank decomposition is needed. -/
theorem original (hl : Hard dimension) (P B : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (hr : ∀ᶠ i in atTop, meanRank i (d i) ≤ ((B.eval i:ℕ):ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) := by
  apply active hl P B d hd
  filter_upwards [hr] with i hi
  exact (active_le i (d i)).trans hi

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseRank

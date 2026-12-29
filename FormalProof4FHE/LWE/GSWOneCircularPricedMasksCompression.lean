import FormalProof4FHE.LWE.GSWOneCircularMaskBoundsComparison

/-! # Transport of a variable upper bound through a shared binary compression -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PricedMasks
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshEntropy (reserve)
open VisibleBodies (Fits)
open InsideBudget (rows)

open BinaryAux (compressedView)
open PairBalance (test)
open NativeHints (translated record adjust)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open JointCompression (Close gap selected project)
open InternalCounts (Ordinary reader reader_bound active)
open MaskBounds (Given)

/-! ## Averaging a variable charge together with a conditional gap -/

section

variable {S X : Type} [Fintype S] [Fintype X]

theorem convex (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (P : ProbComp X) (F R : X → S → ℝ)
    {δ : ℝ} (h : ∀ x ∈ support P, (∑ s, μ s * |F x s|) ≤ δ + ∑ s, μ s * R x s) :
    (∑ s, μ s * |expectation P (fun x ↦ F x s)|) ≤
      δ + ∑ s, μ s * expectation P (fun x ↦ R x s) := by
  refine (Finset.sum_le_sum (fun s _ ↦
    mul_le_mul_of_nonneg_left (abs_mean _ _) (hμ s))).trans ?_
  have hh := Mini.Remix.Roll.Wet.supported P (f := fun x ↦ ∑ s, μ s * |F x s|)
    (g := fun x ↦ δ + ∑ s, μ s * R x s) h
  rw [expectation_add,expectation_const,sum_expect,sum_expect] at hh
  simpa only [expectation_const_mul] using hh

omit [Fintype X] in
theorem weighted (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (r t : S → ℝ)
    {ε : ℝ} (h : ∀ s, |r s - t s| ≤ ε) :
    (∑ s, μ s * t s) ≤ (∑ s, μ s) * ε + ∑ s, μ s * r s := by
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (h s)).1]) (hμ s)

end

/-! ## Transporting the cost of a uniform completion through the compression -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "obs" => HelperEntropy.Observation k
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)
variable {S : Type} [Fintype S]
variable {m d b r g : ℕ} {ε ρ e : ℝ}

theorem compress {δ : ℝ} (h : Close k r g ε)
    (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (x : S → Ks) (z : S → obs) (D E G : S → offer)
    (hD : ∀ s, Mixture wire (D s) g) (hE : ∀ s, Mixture wire (E s) g)
    (hG : ∀ s, Mixture wire (G s) g)
    (ht : ∀ (C : mat r) (V : im r → obs),
      selected k μ x z D E C V ≤ δ + ∑ s, μ s * test k (G s) (V (BinaryAux.code C (x s)) + z s)) :
    gap k μ x z D E ≤ (∑ s, μ s) * (ε+ε) +
      (δ + ((∑ s, μ s)*ε + ∑ s, μ s * score (translated k (x s) (z s)) (G s))) := by
  unfold gap
  refine ClassRank.replace_sum μ hμ _ _
    (fun s ↦ score (compressedView k r (x s) (z s)) (D s))
    (fun s ↦ score (compressedView k r (x s) (z s)) (E s))
    (fun s ↦ h _ (hD s) _ _) (fun s ↦ h _ (hE s) _ _) ?_
  have hr := weighted μ hμ (fun s ↦ score (translated k (x s) (z s)) (G s))
    (fun s ↦ score (compressedView k r (x s) (z s)) (G s)) (fun s ↦ h _ (hG s) _ _)
  refine le_trans ?_ (add_le_add le_rfl hr)
  simp_rw [JointCompression.rewrite,← SquaredBias.expectation_sub]
  refine convex μ hμ (BinaryAux.draw k r)
    (fun X s ↦ test k (D s) (X (x s) + z s) - test k (E s) (X (x s) + z s))
    (fun X s ↦ test k (G s) (X (x s) + z s)) ?_
  intro X hX
  obtain ⟨C,f,he⟩ := project k r X hX
  simp only [he]
  exact ht C f

end

end FormalProof4FHE.LWE.GSWOneCircular.PricedMasks

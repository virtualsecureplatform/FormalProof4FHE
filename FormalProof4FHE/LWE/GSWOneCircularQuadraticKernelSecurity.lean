import FormalProof4FHE.LWE.GSWOneCircularQuadraticKernelReconstruction

/-! # Response reconstruction to arbitrary inverse-polynomial accuracy -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticKernel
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

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticEnergy (centered origin energy)
open ResponseEnergy (rate)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Errors measured on the public acceptance table -/

section

abbrev Coefficients (i : ℕ) := PlantedMasks.Mask i →
  Matrix (Fin (dimension i)) (Fin (dimension i)) (ZMod (modulus i)) → ℝ

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "Coeff" => Coefficients k

noncomputable def normSq (p : Coeff) := 𝔼 A, 𝔼 w, (p A w)^2

noncomputable def predicted (d : offer) (p : Coeff) :=
  |𝔼 A, 𝔼 w, p A w * centered (average k d A) w|

/-- The average reconstruction error over masks is measured uniformly over responses. -/
def Fits (d : offer) (p : Coeff) (δ : ℝ) :=
  ∃ e : Mask → ℝ, (𝔼 A, e A) ≤ δ ∧
    ∀ A y, |rate k d A y - 𝔼 w, p A w * rate k d A (y+embed k w)| ≤ e A

theorem predicted_sq (d : offer) (p : Coeff) :
    (predicted k d p)^2 ≤ normSq k p * energy k d :=
  cauchy p (fun A ↦ centered (average k d A))

theorem averaged (d : offer) (p : Coeff) (A : Mask) {e : ℝ}
    (h : ∀ y, |rate k d A y - 𝔼 w, p A w * rate k d A (y+embed k w)| ≤ e)
    (t : Slot) :
    |average k d A t - mix (p A) (average k d A) t| ≤ e := by
  simp only [mix,QuadraticSpace.ordinary,ResponseEnergy.average,ResponseEnergy.point,map_add,
    ← add_assoc,Finset.mul_expect,← expectation_const_mul]
  rw [Finset.expect_comm (s := (Finset.univ : Finset (Slot))) (t := (Finset.univ : Finset K))]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← HelperEntropy.exchange]
  exact iid_average _ _ _ fun f _ ↦ h _

theorem estimate (d : offer) (p : Coeff) {δ : ℝ} (h : Fits k d p δ) :
    origin k d ≤ δ+δ+predicted k d p := by
  obtain ⟨e,he,hh⟩ := h
  have hb (A : Mask) := centered_error (p A) (average k d A) (averaged k d p A (hh A))
  unfold origin predicted
  have tri (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa only [sub_zero] using abs_sub_le x y 0
  refine (tri _ _).trans (add_le_add ?_ le_rfl)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun A _ ↦ hb A).trans ?_)
  rw [Finset.expect_add_distrib]
  exact add_le_add he he

end

end

/-! ## Separate approximations for each accuracy exponent -/

section

open scoped Topology

abbrev Weights := ∀ i, Coefficients i

theorem small (hl : Hard dimension) (P B : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (p : Weights)
    (hp : ∀ᶠ i in atTop, normSq i (p i) ≤ ((B.eval i:ℕ):ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal (predicted i (d i) (p i))) := by
  apply SearchFiber.decay_of_square _ (fun i ↦ abs_nonneg _)
  obtain ⟨ε,he,h⟩ := QuadraticEnergy.secure hl P
  refine negligible_of_eventuallyLE ?_ (scaled B he)
  filter_upwards [hp,h] with i hi ht
  refine ENNReal.ofReal_le_ofReal ((predicted_sq i (d i) (p i)).trans
    (mul_le_mul hi (ht (d i) (hd i)) ?_ (Nat.cast_nonneg _)))
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

noncomputable def error (a i : ℕ) := 1 / ((i:ℝ)+1)^(a+1)

/-- Allow a different signed rule and polynomial second moment at each accuracy. -/
def Approximable (d : ∀ i, ViewObserver i) :=
  ∀ a : ℕ, ∃ (B : Polynomial ℕ) (p : Weights), ∀ᶠ i in atTop,
    normSq i (p i) ≤ ((B.eval i:ℕ):ℝ) ∧ Fits i (d i) (p i) (error a i)

theorem error_limit (a : ℕ) :
    Tendsto (fun i : ℕ ↦ (i:ℝ)^a * error a i) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ ↦ 1 / ((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i : ℕ ↦ show (i:ℝ) ≤ i + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun i ↦ by unfold error; positivity) ?_ h
  intro i
  rw [error,← mul_div_assoc,mul_one,pow_succ,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (hr : Approximable d) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply (QuadraticEnergy.original_iff hl P d hd).mpr
  rw [negligible_ofReal_iff (fun i ↦ show 0 ≤ origin i (d i) from abs_nonneg _)]
  intro a
  obtain ⟨B,p,h⟩ := hr a
  have hc := small hl P B d hd p (h.mono fun _ hi ↦ hi.1)
  have hs := (negligible_ofReal_iff (fun i ↦ abs_nonneg _)).mp hc a
  have ht := ((error_limit a).add (error_limit a)).add hs
  rw [zero_add,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (abs_nonneg _)) ?_ ht
  filter_upwards [h] with i hi
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (estimate i (d i) (p i) hi.2) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticKernel

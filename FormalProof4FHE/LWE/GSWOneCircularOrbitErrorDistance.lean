import FormalProof4FHE.LWE.GSWOneCircularOrbitErrorBest

/-! # Approximation error on a typical orbit and fresh GSW advantage -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrbitError
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean act weight bias energy average)
open NativeSpan (applyRow matrix_kernel)
open NativeProtocol (Approx)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open ProjectionSize (low)
open ProjectionConcentration (actualScore baseline matching prior)
open NativeHybrid (negate relabel subset_shift)
open NativeOrientation (shiftedMean)
open NativeDisclosure (showBits)
open OrbitCover (Good gap)
open FormalProof4FHE.BlockBinary

/-! ## The two centers for the full observer of a fresh key -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k) 1
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k
local notation "Poly" => Polynomial ℕ
local notation "costAdd" => NativeOrientation.charge
local notation "gapOf" => advantage (native k) N pub (fresh k)

local notation "limitR" => 2 ^ (MaskOrbit.allowance d k)
local notation "block" => MaskOrbit.single (dimension k)

open ProjectionConcentration (Concentrated Ordinary transfer probability)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller)

noncomputable def table (hk : scaleOK) (D : offer) :=
  symmetrize (response k d hk (restored k D)) 0

noncomputable def optimum (hk : scaleOK) (D : offer) :=
  best block (table k d hk D) limitR

noncomputable def distance (D : offer) :=
  if hk : scaleOK then 𝔼 u, |optimum k d hk D u - gapOf D| else 0

theorem centered (hr : room) (hk : scaleOK) (hc : MaskOrbit.overhead d k ≤ N) (P : Poly) {ε δ : ℝ}
    (ht : Concentrated k d hk H ((costAdd+NativeFlip.cost P).eval k) ε)
    (hu : Ordinary k ((costAdd+NativeFlip.cost P).eval k) δ)
    (D : offer) (hD : Mixture S D (P.eval k)) :
    (𝔼 u, |optimum k d hk D u -
      (|shiftedMean k (showBits k (restored k D)) - baseline k (restored k D)|)|) ≤
      ((loss + ε) + (Half + (ε + δ))) + Half + Half := by
  let F := restored k D
  have hf := NativeDisclosure.restored_size k P D hD
  let a := actualScore k F
  have ha : |𝔼 t, a t| ≤ 1 := by
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
    unfold a actualScore
    rw [abs_of_nonneg (probability _ _).1]
    exact (probability _ _).2
  have hz : low k d H 0 = 0 := by
    funext i
    simp [low]
  have hm (t) := matching k d hk _ ht F hf t 0
  simp only [hz] at hm
  have hp := prior k d hr hk _ ht hu F hf
  exact compare block (table k d hk D) _ (baseline k F) ha
    (by positivity : 0 < limitR) (by positivity)
    (OrbitCover.room k d _ _ (MaskOrbit.fit k d hc))
    (on_sum _ _ a hm) (on_prior _ _ _ hp)

end

/-! ## The optimal joint error tracks the original advantage -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "Q" => ZMod (modulus k)

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k) 1
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k
local notation "Poly" => Polynomial ℕ
local notation "costAdd" => NativeOrientation.charge
local notation "gapOf" => advantage (native k) N pub (fresh k)

local notation "Input" => (Fin (dimension k) → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))) ×
  (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

open ProjectionConcentration (Concentrated Ordinary transfer probability)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller)

theorem finite (hr : room) (hk : scaleOK) (hc : MaskOrbit.overhead d k ≤ N) (P : Poly) {ε δ : ℝ}
    (ht : Concentrated k d hk H ((costAdd+NativeFlip.cost P).eval k) ε)
    (hu : Ordinary k ((costAdd+NativeFlip.cost P).eval k) δ)
    (D : offer) (hD : Mixture S D (P.eval k)) :
    distance k d D ≤
      (((loss + ε) + (Half + (ε + δ))) + Half + Half) + (NativeFlip.retryCost k + (loss + δ)) := by
  let F := restored k D
  have hf := NativeDisclosure.restored_size k P D hD
  let t := shiftedMean k (showBits k F) - baseline k F
  have hh : |gapOf D - (|t|)| ≤ NativeFlip.retryCost k + (loss + δ) := by
    rw [← NativeDisclosure.restored_eq k D]
    refine (abs_sub_le _ _ _).trans (add_le_add
      (NativeOrientation.unpacked_gap k (showBits k F)) ?_)
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    unfold t
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    refine OrientationResidual.raw_le k ?_ F hf
    intro f h
    simpa only [NativeWindow.observe_zero] using hu f h
  rw [distance,dite_eq_left hk]
  have he := centered k d hr hk hc P ht hu D hD
  refine le_trans ?_ (add_le_add he (Finset.expect_le (ι := Input)
    Finset.univ_nonempty fun _ _ ↦ hh))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun u _ ↦ ?_
  rw [abs_sub_comm (gapOf D)]
  exact abs_sub_le _ _ _

theorem distance_small (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (D : ∀ i, ViewObserver i) (hD : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (distance i d (D i))) := by
  let Q' := NativeOrientation.charge + NativeFlip.cost P
  obtain ⟨ε,he,ht⟩ := transfer d hd hl Q'
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl) Q'
  have ha := DiscreteGaussianTail.half_pow_negligible
  have hb := NativePivot.unit_loss
  have hx := negligible_ofReal_add NativeFlip.retry_small (negligible_ofReal_add hb hδ)
  have hy := negligible_ofReal_add hb he
  have hz := negligible_ofReal_add ha (negligible_ofReal_add he hδ)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (negligible_ofReal_add (negligible_ofReal_add hy hz) ha) ha) hx)
  filter_upwards [ht,hu,smaller,eventually_ge_atTop (2^20), MaskOrbit.vanishing d hd 1]
    with i hi hu' hk hh hc
  rw [one_mul] at hc
  have hr := OrientationBudget.minimum i d (hd _) (hh.trans (Nat.le_succ i))
  apply ENNReal.ofReal_le_ofReal
  refine finite i d hr hk hc P (hi hk _ (OrientationBudget.enough i d hr)) ?_ _ (hD i)
  intro f h
  simpa only [NativeWindow.observe_zero] using hu' _ h (blank i)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitError

import FormalProof4FHE.LWE.GSWOneCircularProjectionConcentrationScores

/-! # The typical conditional gap is close to the full GSW advantage -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean)
open NativeDisclosure (showBits restored)
open NativeWindow (sample sample_size)
open OrientationBudget (rounds ratio)
open ProjectionSize (Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean)
open HelperEntropy (exchange)

open NativeBias (replace coins refresh columns shortMask takeRows)
open NativeAux (abs_average)
open Amplify (swapE pure_flag)
open NativeHints (translated)
open HelperEntropy (modulus_split)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## Averaging the fixed-secret scores at each reported value -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "S" => StoredParity.Circuit.wires k

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k) 1
local notation "bitPrice" => OrientationBudget.price d k
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k
local notation "Poly" => Polynomial ℕ
local notation "costAdd" => NativeOrientation.charge

local notation "budget" => (bitPrice-2)*N

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

open ProjectionCells (atValue cell conditionalChange)

theorem actual_mean (hr : room) (F : Family) (z : im) :
    (𝔼 T : Tmat, |(𝔼 s, ProjectionCells.weight (low k d H) z T s * actualScore k F s) -
        shiftedMean k (showBits k F)|) ≤ Half := by
  let G := fun (_ : Tmat) s ↦ (1:ℝ) * actualScore k F s
  have hG : NativeSparse.Random bitPrice budget G := by
    apply NativeWindow.randomized
    refine .leaf (fun _ ↦ 1) (actualScore k F) (fun _ ↦ by simp) ?_
    intro s
    unfold actualScore
    rw [abs_of_nonneg (probability _ _).1]
    exact (probability _ _).2
  have hh := ProjectionCells.small k d hr z _ hG
  simp only [cell,G,one_mul] at hh
  exact hh

theorem matching_mean (hr : room) (hk : scaleOK) (P : Poly) {ε : ℝ}
    (ht : Concentrated k d hk H ((costAdd+P).eval k) ε)
    (F : Family) (hf : ∀ s, Mixture S (F s) (P.eval k)) :
    (𝔼 z, 𝔼 T, |(𝔼 s, ProjectionCells.weight (low k d H) z T s * atValue k d hk F z T s) -
        shiftedMean k (showBits k F)|) ≤ loss + ε + Half := by
  let w := ProjectionCells.weight (n := N) (low k d H)
  have hh : (𝔼 z, 𝔼 T, 𝔼 s, w z T s * |actualScore k F s - atValue k d hk F z T s|) ≤
      loss + ε := by
    rw [change_order _ (fun T z s ↦ |actualScore k F s - atValue k d hk F z T s|)]
    exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
      Finset.expect_le Finset.univ_nonempty fun u _ ↦ matching k d hk P ht F hf s u
  have hm := Finset.expect_le Finset.univ_nonempty fun z _ ↦ actual_mean k d hr F z
  refine le_trans ?_ (add_le_add hh hm)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (ProjectionCells.nonnegative _ _ _ _)]

theorem prior_mean (hr : room) (hk : scaleOK) (P : Poly) {ε δ : ℝ}
    (ht : Concentrated k d hk H ((costAdd+P).eval k) ε) (hu : Ordinary k ((costAdd+P).eval k) δ)
    (F : Family) (hf : ∀ s, Mixture S (F s) (P.eval k)) :
    (𝔼 z, 𝔼 T, |(𝔼 s, atValue k d hk F z T s) - baseline k F|) ≤ Half + (ε + δ) := by
  have hh := Finset.expect_le Finset.univ_nonempty fun s _ ↦ prior k d hr hk P ht hu F hf s
  rw [Finset.expect_comm] at hh
  refine le_trans ?_ hh
  refine Finset.expect_le_expect fun z _ ↦ ?_
  rw [Finset.expect_comm (Finset.univ : Finset (Ks))]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (baseline k F)]
  rw [← Finset.expect_sub_distrib]
  apply Finset.abs_expect_le

theorem sub_center (a b c y z : ℝ) :
    |a - (y-z)| ≤ |a - (b-c)| + (|b-y|+|c-z|) := by
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem centered (hr : room) (hk : scaleOK) (P : Poly) {ε δ : ℝ}
    (ht : Concentrated k d hk H ((costAdd+P).eval k) ε) (hu : Ordinary k ((costAdd+P).eval k) δ)
    (F : Family) (hf : ∀ s, Mixture S (F s) (P.eval k)) :
    (𝔼 z, 𝔼 T, |conditionalChange k d hk F z T -
      (shiftedMean k (showBits k F) - baseline k F)|) ≤
        Half + ((loss + ε + Half) + (Half + (ε + δ))) := by
  have hm := matching_mean k d hr hk P ht F hf
  have hp := prior_mean k d hr hk P ht hu F hf
  have he := Finset.expect_le Finset.univ_nonempty fun z _ ↦ ProjectionCells.discrepancy k d hr hk F z
  refine le_trans ?_ (add_le_add he (add_le_add hm hp))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ ↦ ?_
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  rw [abs_sub_comm (cell _ _ _ _)]
  exact sub_center _ _ _ _ _

end

/-! ## Average absolute distance from the original advantage -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k) 1
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k
local notation "Poly" => Polynomial ℕ
local notation "costAdd" => NativeOrientation.charge
local notation "gapOf" => advantage (native k) N pub (fresh k)

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

open ProjectionCells (conditionalChange)

noncomputable def difference (hk : scaleOK) (D : offer) (z : im) (T : Tmat) :=
  conditionalChange k d hk (restored k D) z T

noncomputable def distance (D : offer) :=
  if hk : scaleOK then
    𝔼 z, 𝔼 T, |gapOf D - (|difference k d hk D z T|)|
  else 0

noncomputable def typical (D : offer) :=
  if hk : scaleOK then 𝔼 z, 𝔼 T, |difference k d hk D z T| else 0

theorem finite (hr : room) (hk : scaleOK) (P : Poly) {ε δ : ℝ}
    (ht : Concentrated k d hk H ((costAdd+NativeFlip.cost P).eval k) ε)
    (hu : Ordinary k ((costAdd+NativeFlip.cost P).eval k) δ)
    (D : offer) (hD : Mixture S D (P.eval k)) :
    distance k d D ≤
      (NativeFlip.retryCost k + (loss + δ)) + (Half + ((loss + ε + Half) + (Half + (ε + δ)))) := by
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
  have h₀ := Finset.expect_le Finset.univ_nonempty fun (_ : im) _ ↦
    Finset.expect_le Finset.univ_nonempty fun (_ : Tmat) _ ↦ hh
  rw [distance,dite_eq_left hk]
  refine le_trans ?_ (add_le_add h₀ (centered k d hr hk _ ht hu _ hf))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub _ _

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
  have hy := negligible_ofReal_add (negligible_ofReal_add hb he) ha
  have hz := negligible_ofReal_add ha (negligible_ofReal_add he hδ)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hx
    (negligible_ofReal_add ha (negligible_ofReal_add hy hz)))
  filter_upwards [ht,hu,smaller,eventually_ge_atTop (2^20)] with i hi hu' hk hh
  have hr := OrientationBudget.minimum i d (hd _) (hh.trans (Nat.le_succ i))
  apply ENNReal.ofReal_le_ofReal
  refine finite i d hr hk P (hi hk _ (OrientationBudget.enough i d hr)) ?_ _ (hD i)
  intro f h
  simpa only [NativeWindow.observe_zero] using hu' _ h (blank i)

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration

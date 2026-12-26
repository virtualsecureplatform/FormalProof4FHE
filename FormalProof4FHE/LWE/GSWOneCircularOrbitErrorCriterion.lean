import FormalProof4FHE.LWE.GSWOneCircularOrbitErrorDistance

/-! # Security from inverse-polynomial accuracy on a fraction of orbits -/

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

/-! ## A sufficient fraction of successful approximations -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "scaleOK" => atRoot k ≤ k

local notation "gapOf" => advantage (native k) N pub (fresh k)

local notation "Input" => (Fin (dimension k) → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))) ×
  (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "limitR" => 2 ^ (MaskOrbit.allowance d k)
local notation "block" => MaskOrbit.single (dimension k)

open ProjectionConcentration (Concentrated Ordinary transfer probability)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller)

theorem distance_pos (D : offer) : 0 ≤ distance k d D := by
  unfold distance
  split
  · exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  exact le_rfl

/-- A separate mixture of low-rank matrices can be chosen at each
matrix and target. Only the two mean absolute errors are charged. -/
def Fits (hk : scaleOK) (D : offer) (u : Input) (t : ℝ) :=
  ∃ B, Approx B limitR 0 ∧ cost block (table k d hk D) u B ≤ t

noncomputable def proportion (hk : scaleOK) (D : offer) (t : ℝ) :=
  𝔼 u, if Fits k d hk D u t then (1:ℝ) else 0

theorem from_proportion (hk : scaleOK) (D : offer) (t : ℝ) (p : ℕ)
    (h : 1 ≤ (p:ℝ) * proportion k d hk D t) :
    gapOf D ≤ t + p * distance k d D := by
  by_cases ha : gapOf D ≤ t
  · exact ha.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (distance_pos k d D)))
  have hb : proportion k d hk D t * (gapOf D - t) ≤ distance k d D := by
    rw [proportion,distance,dite_eq_left hk,Finset.expect_mul]
    refine Finset.expect_le_expect fun u _ ↦ ?_
    split
    · rename_i hf
      obtain ⟨B,hB,he⟩ := hf
      have ht : optimum k d hk D u ≤ t := (best_le _ _ _ _ hB).trans he
      rw [one_mul,abs_sub_comm]
      exact (sub_le_sub_left ht _).trans (le_abs_self _)
    rw [zero_mul]
    exact abs_nonneg _
  have hc := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge ha))
  rw [one_mul,mul_assoc] at hc
  exact sub_le_iff_le_add'.mp (hc.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem most (hk : scaleOK) (D : offer) (t : ℝ) (ht : 0 < t)
    (h : 2 * (gapOf D + distance k d D) ≤ t) :
    1 ≤ 2 * proportion k d hk D t := by
  have he : (1 - proportion k d hk D t) * t ≤ gapOf D + distance k d D := by
    rw [distance,dite_eq_left hk,proportion]
    conv_rhs => lhs; rw [← Finset.expect_const (ι := Input) Finset.univ_nonempty (gapOf D)]
    rw [← Finset.expect_const (ι := Input) Finset.univ_nonempty (1:ℝ),← Finset.expect_sub_distrib,
      Finset.expect_mul,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun u _ ↦ ?_
    have hp : 0 ≤ gapOf D := abs_nonneg _
    split
    · rw [Finset.expect_const Finset.univ_nonempty,sub_self,zero_mul]
      exact add_nonneg hp (abs_nonneg _)
    rename_i hf
    rw [sub_zero,one_mul]
    have hu : t ≤ optimum k d hk D u := by
      by_contra! hh
      obtain ⟨B,hB,hc⟩ := attain block (table k d hk D) (by positivity : 0 < limitR)
        u (sub_pos.mpr hh)
      apply hf
      exact ⟨B,hB,hc.trans (add_sub_cancel _ _).le⟩
    linarith only [hu,le_abs_self (optimum k d hk D u - gapOf D)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [he,h]

end

/-! ## Equivalence with inverse-polynomial accuracy on a fraction of orbits -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
variable (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)

/-- At each precision, any inverse-polynomial fraction of the independent
matrix and reported value pairs may have small joint error. -/
def Frequent :=
  ∀ a : ℕ, ∃ B : Polynomial ℕ, ∀ᶠ i in atTop, ∀ hk,
    1 ≤ ((B.eval i : ℕ) : ℝ) * proportion i d hk (D i) (1/(i:ℝ)^(a+1))

theorem precision_iff (g e : ℕ → ℝ) (f : ∀ i : ℕ, atRoot i ≤ i → ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hp : ∀ i, 0 ≤ e i)
    (he : negligible (fun i ↦ ENNReal.ofReal (e i)))
    (hn : ∀ i hi t, 0 < t → 2 * (g i + e i) ≤ t → 1 ≤ 2 * f i hi t)
    (hb : ∀ i hi t (p : ℕ), 1 ≤ (p:ℝ) * f i hi t → g i ≤ t + p * e i) :
    negligible (fun i ↦ ENNReal.ofReal (g i)) ↔
    ∀ a : ℕ, ∃ B : Polynomial ℕ, ∀ᶠ i in atTop, ∀ hk,
      1 ≤ ((B.eval i : ℕ) : ℝ) * f i hk (1/(i:ℝ)^(a+1)) := by
  constructor
  · intro h a
    have hc := (negligible_ofReal_iff (fun i ↦
      add_nonneg (hg i) (hp i))).mp (negligible_ofReal_add h he) (a+1)
    refine ⟨2,?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_ge_atTop 1] with i hi hi'
    intro hk
    simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
    apply hn i hk _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    change (i:ℝ)^(a+1) * (g i + e i) < 1/2 at hi
    linarith only [hi]
  intro h
  apply (negligible_ofReal_iff hg).mpr
  intro a
  obtain ⟨B,hB⟩ := h a
  have hε := scaled B he
  have he' := (negligible_ofReal_iff (fun i ↦ mul_nonneg (Nat.cast_nonneg (B.eval i))
    (hp i))).mp hε a
  have hc := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add he'
  rw [zero_add] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hc (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (hg i)) ?_
  filter_upwards [hB,smaller,eventually_ge_atTop 1] with i hi hk hx
  have hh := mul_le_mul_of_nonneg_left
    (hb i hk _ (B.eval i) (hi hk)) (by positivity : 0 ≤ (i:ℝ)^a)
  rw [mul_add,show (i:ℝ)^a * (1/(i:ℝ)^(a+1)) = 1/(i:ℝ) by rw [pow_succ]; field_simp] at hh
  exact hh

include hd hl hD in
theorem test_iff :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) ↔
    Frequent d D :=
  precision_iff _ _ (fun i hi ↦ proportion i d hi (D i)) (fun _ ↦ abs_nonneg _)
    (fun i ↦ distance_pos i d (D i)) (distance_small d hd hl P D hD)
    (fun i hi ↦ most i d hi (D i)) (fun i hi ↦ from_proportion i d hi (D i))

include hd hl in
theorem circular_iff :
    Circular ↔ ∀ (B : Polynomial ℕ) (E : ∀ i, ViewObserver i), Small E B → Frequent d E :=
  ⟨fun h B E hE ↦ (test_iff d hd hl B E hE).mp (h B E hE),
   fun h B E hE ↦ (test_iff d hd hl B E hE).mpr (h B E hE)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrbitError

import FormalProof4FHE.LWE.GSWOneCircularProjectionConcentrationDistance

/-! # An equivalent small-gap condition on a fraction of projection values -/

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

/-! ## Any inverse-polynomial share of the projection values suffices -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "scaleOK" => atRoot k ≤ k

local notation "gapOf" => advantage (native k) N pub (fresh k)

open NativeBias (evaluate dither errors_bound)
open ProjectionSize (simulate low)
open Mini.Remix (index_negligible)

theorem distance_pos (D : offer) : 0 ≤ distance k d D := by
  unfold distance
  split
  · exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  exact le_rfl

theorem typical_pos (D : offer) : 0 ≤ typical k d D := by
  unfold typical
  split
  · exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  exact le_rfl

theorem typical_le (hk : scaleOK) (D : offer) : |gapOf D - typical k d D| ≤ distance k d D := by
  rw [distance,dite_eq_left hk,typical,dite_eq_left hk]
  conv_lhs => arg 1; lhs; rw [← Finset.expect_const (ι := (im)) Finset.univ_nonempty (gapOf D)]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun z _ ↦ ?_)
  conv_lhs => arg 1; lhs; rw [← Finset.expect_const (ι := (Tmat)) Finset.univ_nonempty (gapOf D)]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

noncomputable def proportion (hk : scaleOK) (D : offer) (t : ℝ) :=
  𝔼 z, 𝔼 T, if |difference k d hk D z T| ≤ t then (1:ℝ) else 0

theorem from_proportion (hk : scaleOK) (D : offer) (t : ℝ) (p : ℕ)
    (h : 1 ≤ (p:ℝ) * proportion k d hk D t) :
    gapOf D ≤ t + p * distance k d D := by
  by_cases ha : gapOf D ≤ t
  · exact ha.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (distance_pos k d D)))
  have hb : proportion k d hk D t * (gapOf D - t) ≤ distance k d D := by
    rw [proportion,distance,dite_eq_left hk,Finset.expect_mul]
    refine Finset.expect_le_expect fun z _ ↦ ?_
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun T _ ↦ ?_
    split
    · rw [one_mul]
      exact (sub_le_sub_left (by assumption) _).trans (le_abs_self _)
    rw [zero_mul]
    exact abs_nonneg _
  have hc := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge ha))
  rw [one_mul,mul_assoc] at hc
  exact sub_le_iff_le_add'.mp (hc.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem most (hk : scaleOK) (D : offer) (t : ℝ) (ht : 0 < t)
    (h : 2 * typical k d D ≤ t) :
    1 ≤ 2 * proportion k d hk D t := by
  have he : (1 - proportion k d hk D t) * t ≤ typical k d D := by
    rw [typical,dite_eq_left hk,proportion]
    rw [← Finset.expect_const (ι := (im)) Finset.univ_nonempty (1:ℝ),← Finset.expect_sub_distrib,
      Finset.expect_mul]
    refine Finset.expect_le_expect fun z _ ↦ ?_
    rw [← Finset.expect_const (ι := (Tmat)) Finset.univ_nonempty (1:ℝ),← Finset.expect_sub_distrib,
      Finset.expect_mul]
    refine Finset.expect_le_expect fun T _ ↦ ?_
    split
    · simpa only [Finset.expect_const Finset.univ_nonempty,sub_self,zero_mul]
        using abs_nonneg (difference k d hk D z T)
    rw [sub_zero,one_mul]
    exact le_of_not_ge (by assumption)
  apply le_of_mul_le_mul_right _ ht
  linarith only [he,h]

end

/-! ## An equivalent test using any inverse-polynomial fraction -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
variable (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)

/-- At each precision, any inverse-polynomial fraction of the independent
matrix and reported value pairs may witness the small conditional gap. -/
def Frequent :=
  ∀ a : ℕ, ∃ B : Polynomial ℕ, ∀ᶠ i in atTop, ∀ hk,
    1 ≤ ((B.eval i : ℕ) : ℝ) * proportion i d hk (D i) (1/(i:ℝ)^(a+1))

include hd hl hD in
theorem typical_iff :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (typical i d (D i))) := by
  have he := distance_small d hd hl P D hD
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
    filter_upwards [smaller] with i hi
    exact ENNReal.ofReal_le_ofReal (by linarith only [(neg_le_abs _).trans (typical_le i d hi (D i))])
  intro h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
  filter_upwards [smaller] with i hi
  exact ENNReal.ofReal_le_ofReal (by linarith only [(le_abs_self _).trans (typical_le i d hi (D i))])

include hd hl hD in
theorem test_iff :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) ↔
    Frequent d D := by
  constructor
  · intro h a
    have he := (typical_iff d hd hl P D hD).mp h
    have hc := (negligible_ofReal_iff (fun i ↦ typical_pos i d (D i))).mp he (a+1)
    refine ⟨2,?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_ge_atTop 1] with i hi hi'
    intro hk
    simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
    apply most i d hk _ _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    change (i:ℝ)^(a+1) * typical i d (D i) < 1/2 at hi
    linarith only [hi]
  intro h
  let g := fun i ↦ advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)
  have hg (i) : 0 ≤ g i := abs_nonneg _
  apply (negligible_ofReal_iff hg).mpr
  intro a
  obtain ⟨B,hB⟩ := h a
  have hε := scaled B (distance_small d hd hl P D hD)
  have he := (negligible_ofReal_iff (fun i ↦ mul_nonneg (Nat.cast_nonneg (B.eval i))
    (distance_pos i d (D i)))).mp hε a
  have hc := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add he
  rw [zero_add] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hc (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (hg i)) ?_
  filter_upwards [hB,smaller,eventually_ge_atTop 1] with i hi hk hp
  have hh := mul_le_mul_of_nonneg_left
    (from_proportion i d hk (D i) _ (B.eval i) (hi hk)) (by positivity : 0 ≤ (i:ℝ)^a)
  rw [mul_add,show (i:ℝ)^a * (1/(i:ℝ)^(a+1)) = 1/(i:ℝ) by rw [pow_succ]; field_simp] at hh
  exact hh

include hd hl in
theorem circular_iff :
    Circular ↔ ∀ (B : Polynomial ℕ) (E : ∀ i, ViewObserver i), Small E B → Frequent d E :=
  ⟨fun h B E hE ↦ (test_iff d hd hl B E hE).mp (h B E hE),
   fun h B E hE ↦ (test_iff d hd hl B E hE).mpr (h B E hE)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration

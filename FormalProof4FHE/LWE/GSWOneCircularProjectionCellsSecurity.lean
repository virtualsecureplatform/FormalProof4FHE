import FormalProof4FHE.LWE.GSWOneCircularProjectionCellsEstimate

/-! # Fresh GSW security with a uniform matrix and reported value -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionCells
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
open NativeOrientation (unpacked shiftedMean rawMean maskedGap)
open NativeDisclosure (showBits restored)
open NativeWindow (Clean Shared Wide sample sample_size)
open OrientationBudget (rounds price ratio)
open ProjectionSize (marked reference Transfer Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean deviation)
open HelperEntropy (exchange)

/-! ## Uniform pairs with a prescribed dithered sum -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => (Fintype.card G : ℝ)
local notation "Rows" => Fin n → G
local notation "Fn" => (Fin n → G) → Bits n → ℝ

local notation "B" => (Fintype.card (Bits n) : ℝ)

/-- Use pairs to preserve multiplicities of the low digits. -/
noncomputable def solutions (D : G → G) (z : G) (T : Rows) :=
  Finset.univ.filter fun p : Bits n × G ↦ z = binarySubsetSum T p.1 + D p.2

noncomputable def fraction (D : G → G) (z : G) (T : Rows) : ℝ :=
  (solutions D z T).card / B

noncomputable def posterior (D : G → G) (z : G) (F : Fn) (T : Rows) :=
  𝔼 p ∈ solutions D z T, F T p.1

theorem total (D : G → G) (z : G) (F : Fn) (T : Rows) :
    (𝔼 s, weight D z T s * F T s) = (∑ p ∈ solutions D z T, F T p.1) / B := by
  simp only [weight_eq,Fintype.expect_eq_sum_div_card,solutions,
    Finset.sum_filter,Fintype.sum_prod_type]
  refine congrArg (· / B) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [mul_div_cancel₀ _ (by positivity : K ≠ 0),Finset.sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

theorem fraction_eq (D : G → G) (z : G) (T : Rows) :
    (𝔼 s, weight D z T s) = fraction D z T := by
  simpa only [mul_one,Finset.sum_const,nsmul_eq_mul,fraction] using
    total D z (fun _ _ ↦ 1) T

theorem normalize (D : G → G) (z : G) (F : Fn) (T : Rows) :
    (𝔼 s, weight D z T s * F T s) = fraction D z T * posterior D z F T := by
  rw [total,fraction,posterior,div_mul_eq_mul_div,Finset.card_mul_expect]

theorem error (D : G → G) (z : G) (F : Fn) (T : Rows)
    (h : ∀ s, Compatible D z T s → |F T s| ≤ 1) :
    |cell D z F T - (posterior D z F T - 𝔼 s, F T s)| ≤ |fraction D z T - 1| := by
  rw [cell,sub_sub_sub_cancel_right,normalize,← sub_one_mul,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases (solutions D z T).eq_empty_or_nonempty with hh|hh
  · simp [posterior,hh]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le hh fun p hp ↦ ?_)
  exact h _ ⟨p.2, (Finset.mem_filter.mp hp).2⟩

end

/-! ## Replacing the projected experiment by a conditional probability -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k

open ProjectionSize (payoff low)
open OrientationResidual (dependent separate)

theorem range_u {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : (𝔼 x, f x) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg fun _ _ ↦ (h _).1, Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (h _).2⟩

theorem range_l {X : Type} [Fintype X] (μ : ProbComp X) {f : X → ℝ}
    (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : expectation μ f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(expectation_const μ 0).symm.le.trans (Span.mono_E μ (fun x ↦ (h x).1)),
    (Span.mono_E μ (fun x ↦ (h x).2)).trans_eq (expectation_const μ 1)⟩

theorem atValue_range (hk : scaleOK) (F : Family) (z : im) (T : Tmat) (s : Ks) :
    atValue k d hk F z T s ∈ Set.Icc (0:ℝ) 1 := by
  refine range_u fun b ↦ range_u fun c ↦ range_l _ fun x ↦ range_l _ fun e ↦ ?_
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem count_close (hr : room) (z : im) :
    (𝔼 T : Tmat, |fraction (low k d H) z T - 1|) ≤ Half := by
  simpa only [fraction_eq] using mass k d hr z

noncomputable def conditionalChange (hk : scaleOK) (F : Family) (z : im) (T : Tmat) :=
  posterior (low k d H) z (atValue k d hk F z) T - 𝔼 s, atValue k d hk F z T s

theorem discrepancy (hr : room) (hk : scaleOK) (F : Family) (z : im) :
    (𝔼 T, |cell (low k d H) z (atValue k d hk F z) T - conditionalChange k d hk F z T|) ≤ Half := by
  refine le_trans (Finset.expect_le_expect fun T _ ↦ error _ _ _ _ ?_) (count_close k d hr z)
  intro s _
  obtain ⟨ha,hb⟩ := atValue_range k d hk F z T s
  exact (abs_of_nonneg ha).trans_le hb

noncomputable def gap (F : Family) :=
  if hk : scaleOK then |𝔼 z, 𝔼 T, conditionalChange k d hk F z T| else 0

theorem gap_close (hr : room) (F : Family) :
    |OrientationResidual.residual k d F - gap k d F| ≤ Half := by
  by_cases hk : scaleOK
  · rw [gap,dite_eq_left hk,residual_eq k d hk]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (uniform_average _ _ fun z ↦ ?_)
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (discrepancy k d hr hk F z)
  rw [gap,dite_eq_right hk,OrientationResidual.residual,dite_eq_right hk,sub_zero,abs_zero]
  positivity

theorem absolute_mean (hr : room) (hk : scaleOK) (F : Family) {ε : ℝ}
    (h : Covered k d hk F ε) :
    (𝔼 z, 𝔼 T, |conditionalChange k d hk F z T|) ≤ Half + Half + ε + Half := by
  have hm := Finset.expect_le Finset.univ_nonempty fun z _ ↦ discrepancy k d hr hk F z
  refine le_trans ?_ (add_le_add (cell_bound k d hr hk F h) hm)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  let a := cell (low k d H) z (atValue k d hk F z) T
  have he := abs_sub_abs_le_abs_sub (conditionalChange k d hk F z T) a
  rw [abs_sub_comm _ a] at he
  exact (sub_le_iff_le_add'.mp he)

end

/-! ## The circular game after conditioning on the common projection -/

section

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
variable (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)

include hd hl hD in
theorem close :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        gap i d (restored i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (OrientationResidual.close d hd hl P D hD) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop (2^20)] with i hi
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans (add_le_add le_rfl
    (gap_close i d (OrientationBudget.minimum i d (hd _) (hi.trans (Nat.le_succ i))) _)))

include hd hl hD in
theorem test_iff :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (gap i d (restored i (D i)))) := by
  have he := close d hd hl P D hD
  constructor
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h he)
    linarith only [neg_le_abs (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (D i) - gap i d (restored i (D i)))]
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h he)
    linarith only [le_abs_self (advantage (native i) (dimension i) (publicSamples i) (fresh i)
      (D i) - gap i d (restored i (D i)))]

include hd hl in
/-- Both branches choose the same uniform T and z. One averages over
compatible pairs, while the other uses an independent secret. -/
theorem circular_iff :
    Circular ↔ ∀ (Q : Polynomial ℕ) (E : ∀ i, ViewObserver i), Small E Q →
      negligible (fun i ↦ ENNReal.ofReal (gap i d (restored i (E i)))) :=
  ⟨fun h Q E hE ↦ (test_iff d hd hl Q E hE).mp (h Q E hE),
   fun h Q E hE ↦ (test_iff d hd hl Q E hE).mpr (h Q E hE)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionCells

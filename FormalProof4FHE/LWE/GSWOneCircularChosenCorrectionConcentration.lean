import FormalProof4FHE.LWE.GSWOneCircularPhaseFormCoverage
import FormalProof4FHE.LWE.GSWOneCircularRepeatedTestsMoments

/-! # Concentration of an observer on individual ordinary LWE inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ChosenCorrection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (encode)

open VectorOnly (useRange)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open RepeatedTests (both accept_both joint)
open Sketch (accept)

/-! ## Acceptance at one fixed input from two ordinary comparisons -/

section

variable {S R X : Type} [Fintype S] [Fintype R] [Fintype X]
    [Nonempty S] [Nonempty R] [Nonempty X]
local notation "test" => X → ProbComp Bool
local notation "fair" F:arg => (𝔼 x, accept (F x))

theorem range (x : ProbComp Bool) : accept x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

omit [Fintype X] [Nonempty X] in
theorem moments (F : test) (y : R → X) (a : ℝ) :
    (𝔼 r, (accept (F (y r)) - a)^2) = (𝔼 r, accept (both F F (y r))) -
      2*a*(𝔼 r, accept (F (y r))) + a^2 := by
  simp_rw [accept_both,sub_sq]
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sub_distrib,Finset.mul_expect]
  simp only [sq]
  congr 1
  congr 1
  exact Finset.expect_congr rfl fun _ _ ↦ by ring

theorem move (F : test) (y : R → X) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 r, (accept (F (y r)) - a)^2) ≤
      |(𝔼 r, accept (both F F (y r))) - fair (both F F)| +
        2*|(𝔼 r, accept (F (y r))) - fair F| + (𝔼 x, |accept (F x) - a|) := by
  have hh : (𝔼 x, (accept (F x) - a)^2) ≤ 𝔼 x, |accept (F x) - a| := by
    refine Finset.expect_le_expect fun x _ ↦ ?_
    obtain ⟨hn,ht⟩ := range (F x)
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_iff.mpr
      ⟨by linarith [ha.1],by linarith [ha.2]⟩)
  rw [moments F (fun x ↦ x)] at hh
  have ht := le_abs_self ((𝔼 r, accept (both F F (y r))) - fair (both F F))
  have hn := neg_le_abs ((𝔼 r, accept (F (y r))) - fair F)
  rw [moments]
  nlinarith only [ht,hh,mul_le_mul_of_nonneg_left hn ha.1,
    mul_le_of_le_one_left (abs_nonneg ((𝔼 r, accept (F (y r))) - fair F)) ha.2]

omit [Nonempty R] [Nonempty S] [Nonempty X] in
noncomputable def bias (Y : S → R → X) (F : S → (test)) :=
  𝔼 s, |(𝔼 r, accept (F s (Y s r))) - fair (F s)|

theorem absolute (Y : S → R → X) (F : S → (test)) (a : S → ℝ)
    (ha : ∀ s, a s ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 s, 𝔼 r, |accept (F s (Y s r)) - a s|)^2 ≤
      bias Y (fun s ↦ both (F s) (F s)) + 2*bias Y F +
        (𝔼 s, 𝔼 x, |accept (F s x) - a s|) := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [bias,bias,Finset.mul_expect,← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [sq_abs]
  exact move (F s) (Y s) (ha s)

end

/-! ## Transferring a pointwise uniform comparison to one ordinary batch -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "Test" => NativeTriangle.Table m k → ProbComp Bool
local notation "Wire" => NativeTriangle.signals m k
local notation "Y" => fun s ↦ Associated.build m k s false
local notation "eta" => NativeTriangle.cost m k
local notation "bill" => 𝔼 X, TableSeed.total m k X
local notation "fee" => 𝔼 A, TableSeed.charge m k A

theorem deviation_eq (s : Ks) (F : Test) :
    |(𝔼 r, accept (F (Associated.build m k s false r))) - (𝔼 x, accept (F x))| =
      VectorOnly.deviation k s 0 F := by
  rw [VectorOnly.deviation,NativePad.avg_prod,score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simp only [Associated.build,TableSeed.table,TableSeed.entry,encode,Recycle.batch,
    Bool.false_eq_true,ite_false,add_zero,VectorOnly.assemble,VectorOnly.increment]
  rfl

theorem transfer {b j : ℕ} {ε : ℝ} (h : VectorOnly.Bound k (m.len k) b j ε)
    {L : Type} [Fintype L] (hj : Fintype.card L ≤ j)
    (z : Ks → L) (F : L → (Test)) (hf : ∀ x, Mixture Wire (F x) b) :
    bias Y (F ∘ z) ≤ ε := by
  simp only [bias,Function.comp_apply,deviation_eq]
  exact h L hj z (fun _ ↦ 0) F hf

theorem finite {b j : ℕ} {ε δ : ℝ} (h : VectorOnly.Bound k (m.len k) b j ε)
    (h' : VectorOnly.Bound k (m.len k) (b+b+1) j δ)
    {L : Type} [Fintype L] (hj : Fintype.card L ≤ j)
    (z : Ks → L) (F : L → (Test)) (hf : ∀ x, Mixture Wire (F x) b)
    (a : L → ℝ) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ x t, |accept (F x t) - a x| ≤ TableSeed.total m k t) :
    (𝔼 s, 𝔼 r, |accept (F (z s) (Associated.build m k s false r)) - a (z s)|)^2 ≤
      δ + 2*ε + (bill) := by
  refine (absolute Y (F ∘ z) (a ∘ z) (fun s ↦ ha (z s))).trans ?_
  refine add_le_add (add_le_add
    (transfer m k h' hj z (fun l ↦ both (F l) (F l)) (fun l ↦ joint (hf l) (hf l)))
    (mul_le_mul_of_nonneg_left (transfer m k h hj z F hf) (by norm_num))) ?_
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
    Finset.expect_le_expect fun t _ ↦ hu (z s) t

theorem price (hk : idx ≤ k) : (bill) ≤ eta := by
  have h : 0 ≤ (fee) := by
    refine Finset.expect_nonneg fun A _ ↦ ?_
    unfold TableSeed.charge
    have hn : 0 ≤ TableSeed.realCost (2^(scale k + atRoot k))
        (errorCount (native k) (dimension k) (publicSamples k)) A := by
      unfold TableSeed.realCost
      exact TableSeed.nonneg _
    unfold Reduction.loss
    positivity
  exact le_trans (le_add_of_nonneg_left h) (TableSeed.costs m k hk)

end

/-! ## A uniform bound at each polynomial budget -/

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "test" i:arg => NativeTriangle.Table (useRange u) i → ProbComp Bool
local notation "wire" i:arg => NativeTriangle.signals (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r
local notation "eta" i:arg => NativeTriangle.cost (useRange u) i

def Concentrated (i b j : ℕ) (ε : ℝ) :=
  ∀ (L : Type) [Fintype L], Fintype.card L ≤ j →
    ∀ (z : (keys i) → L) (F : L → (test i)), (∀ x, Mixture (wire i) (F x) b) →
      ∀ a : L → ℝ, (∀ x, a x ∈ Set.Icc (0:ℝ) 1) →
        (∀ x t, |accept (F x t) - a x| ≤ TableSeed.total m i t) →
          (𝔼 s, 𝔼 r, |accept (F (z s) (low i s r)) - a (z s)|) ≤ ε

theorem concentration (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Concentrated u i (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := VectorOnly.estimate u hl P J
  obtain ⟨δ,hd,h'⟩ := VectorOnly.estimate u hl (P+P+1) J
  refine ⟨fun i ↦ Real.sqrt (δ i + (ε i + ε i) + eta i),?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (negligible_ofReal_add hd (negligible_ofReal_add he he)) (NativeTriangle.cost_small m))
    filter_upwards [smaller] with i hi
    generalize δ i + (ε i + ε i) + eta i = t
    rcases le_total 0 t with ha|ha
    · rw [Real.sq_sqrt ha]
    simp [Real.sqrt_eq_zero_of_nonpos ha]
  filter_upwards [h,h',smaller] with i hi hv hk
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one] at hv
  intro L hL hj z F hf a ha hu
  refine Real.le_sqrt_of_sq_le ?_
  rw [← two_mul]
  exact (finite m i hi hv hj z F hf a ha hu).trans (add_le_add le_rfl (price m i hk))

end

end FormalProof4FHE.LWE.GSWOneCircular.ChosenCorrection

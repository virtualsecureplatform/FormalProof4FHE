import FormalProof4FHE.LWE.GSWOneCircularPairedConditionalProjection

/-! # Binary approximation characterizes full GSW security -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedConditional

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard width)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open StoredParity.Circuit (Circular)
open NativeCoupled (mirror layout unwrap unfoldMask response sample)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open NativeLinearHint (offset coeffs combine test)
open Sketch (accept)
open Extrapolate (score)
open BoundedMoment

/-! ## Negligible cost under binary LWE -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open PairedSecurity (innerNoise innerRadius inner_bound price price_eval cost_small)
open NativeCoupled (samples length_eq)
open PairedCompression (errorCost switchCost)
local notation "half" k:arg => (1 / 2 : ℝ)^k

noncomputable def loss (k : ℕ) :=
  errorCost (dimension k) (cubic k) (count k) (radius k) (retries k) (innerRadius k)

theorem loss_small : negligible (fun k ↦ ENNReal.ofReal (loss k)) := by
  refine negligible_of_le ?_ cost_small
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold PairedSecurity.cost switchCost loss
  exact le_add_of_nonneg_left (by unfold errorCost Reduction.loss; positivity)

theorem close (hl : Hard cubic) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧ ∀ i, Close i (D i) (ε i) := by
  obtain ⟨δ,hδ,hh⟩ := PairedSecurity.single hl samples (price+(NativeLinearHint.overhead+P))
  have ht := scaled size hδ
  refine ⟨fun i ↦ ((dimension i:ℝ) * δ i + (dimension i:ℝ) * δ i) + loss i,?_,?_⟩
  · simpa only [size_eq] using negligible_ofReal_add (negligible_ofReal_add ht ht) loss_small
  intro i
  have h := hh i
  rw [length_eq,Polynomial.eval_add,price_eval] at h
  exact PairedAverage.compare_sample
    (show modulus i = 2^width i by unfold modulus; rfl) (innerNoise i)
    (radius i) (retries i) (innerRadius i) (offset i) (test i (D i)) (inner_bound i)
    (NativeLinearHint.efficient P D hd i)
    (h _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (fits i)))) (h _ le_rfl)

theorem tiny : negligible (fun i ↦ ENNReal.ofReal (4 * half (dimension i))) := by
  refine negligible_of_le ?_ (scaled 4 DiscreteGaussianTail.half_pow_negligible)
  intro i
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hi : i ≤ dimension i :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (fits i))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi) (by norm_num)

theorem comparison (hl : Hard cubic) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      |PairedBits.conditional (PairedAverage.response i (offset i) (test i (D i))) -
        NativeConditional.gap i (NativeMeasure.self i) (D i)|) := by
  obtain ⟨ε,hε,he⟩ := close hl P D hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hε NativeLinearHint.rate_small)
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (negligible_ofReal_add hε tiny)))
  filter_upwards [eventually_ge_atTop 4] with i hi
  exact ENNReal.ofReal_le_ofReal (finite i hi _ (he i))

end

/-! ## The binary approximation property is necessary and sufficient -/

section

open PairedBits (Approximable approximable_iff)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

/-- For this observer, a good independent-input approximation is equivalent
to small mean absolute conditional error against the uniform stored view. -/
theorem observer_iff (hl : Hard cubic) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) :
    Approximable offset (fun i ↦ test i (D i)) ↔
    negligible (fun i ↦ ENNReal.ofReal (NativeConditional.gap i (NativeMeasure.self i) (D i))) := by
  rw [approximable_iff]
  exact PairedAverage.equivalent (comparison hl P D hd)

/-- The unrestricted real versus zero experiment on the original key,
including its public samples, is equivalent to the L¹ approximation property. -/
theorem circular_iff (hl : Hard cubic) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      Approximable offset (fun i ↦ test i (D i)) := by
  rw [NativeConditional.circular_iff (raise_dimension fits hl),NativeConditional.Secure]
  exact forall_congr' fun P ↦ forall_congr' fun D ↦ forall_congr' fun hd ↦
    (observer_iff hl P D hd).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedConditional

import FormalProof4FHE.LWE.GSWOneCircularSwitchOwners
import FormalProof4FHE.LWE.GSWOneCircularSwitchAverage

/-! # Combining the assigned endpoint and matching restrictions -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined
open Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n k t : ℕ} (o : Oriented.Plan n) (F G : Flags n → ℝ) (x : Flags n)

theorem subtract :
    weighted o F x t - weighted o G x t = weighted o (F-G) x t := by
  simp only [weighted,coefficient,Pi.sub_apply,mul_sub,Finset.expect_sub_distrib,
    sub_mul,Finset.sum_sub_distrib]

theorem stable (ht : 2 ≤ t) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ z, |F z| ≤ a) :
    |weighted o F x t| ≤ (1 + (t:ℝ)^8) * a := by
  have hp (S : Groups n) : |probe o F x S| ≤ a :=
    (Ball.probe_bound _ _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hf _)
  have he (i : ℕ) : |blend (probe o F x) (pointAt t i)| ≤ a := by
    have hx := (rate ht (Polynomial.Chebyshev.node (reach t) i)
      Polynomial.Chebyshev.node_mem_Icc).1
    unfold blend
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ S : Groups n, massAt (pointAt t i) S * a := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        have hs : 0 ≤ massAt (pointAt t i) S := mul_nonneg (pow_nonneg hx.1 _)
          (pow_nonneg (sub_nonneg.mpr hx.2) _)
        rw [abs_mul,abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left (hp S) hs
      _ = a := by rw [← Finset.sum_mul,sum_mass,one_mul]
  have hs := breakdown t (probe o F x)
  rw [← remainder_eq,show remainder t (probe o F x) =
    probe o F x ∅ - forecast t (blend (probe o F x)) by rw [← hs,sub_sub_cancel],add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add (hp ∅) ?_)
  unfold forecast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (reach t+1), |lag (reach t) (edgePoint t) i| * a := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,edgePoint,total_lag]
      exact mul_le_mul_of_nonneg_right (growth ht) ha

theorem inverse (f : Flags n → ℝ) (z : Flags n) :
    coefficient (transform f) z = f z := by
  have comm (u v : Flags n) : Parity.walsh u v = Parity.walsh v u := by
    simp [Parity.walsh,Bool.and_comm]
  have he (w : Flags n) : (𝔼 a, (Parity.walsh z a : ℝ) * Parity.walsh w a) =
      if z = w then 1 else 0 := by
    simp only [comm z,comm w,Fintype.expect_eq_sum_div_card,SearchFiber.orthogonal]
    split <;> simp
  simp only [coefficient,transform,Finset.mul_sum,← mul_assoc,Finset.expect_sum_comm,
    ← Finset.expect_mul,he]
  simp

theorem nonzero (z : Flags (dimension k)) (h : Averaged.factorMean k z ≠ 0) :
    Internal.hasMatching (k+1) (edgesOf z) := by
  by_contra hn
  apply h
  have he (e : PartitionAt k) : Averaged.factorAt e z = 0 := by
    unfold Averaged.factorAt
    split
    next hs => exact (hn (matching e z hs)).elim
    · rfl
  simp [Averaged.factorMean,he]

noncomputable def scaled (D : ViewObserver k) (y z : Flags (dimension k)) :=
  coefficient (edgeGap k D) z * Averaged.factorMean k (Parity.combine y z)

theorem scaled_eq (D : ViewObserver k) (y a : Flags (dimension k)) :
    transform (scaled D y) a = (Parity.walsh a y : ℝ) *
      transform (Averaged.power k (Averaged.shiftedCoeff k D y) 1) a := by
  have comm (w : Flags (dimension k)) : Parity.walsh w a = Parity.walsh a w := by
    simp [Parity.walsh,Bool.and_comm]
  rw [transform,transform,Finset.mul_sum]
  refine Fintype.sum_equiv (Parity.flipBy y) _ _ fun z ↦ ?_
  have he : Parity.combine y (Parity.combine y z) = z := by funext i; simp [Parity.combine]
  simp only [scaled,Averaged.power,Averaged.shiftedCoeff,Parity.flipBy,Equiv.coe_fn_mk,he,
    pow_one,comm,multiplicative]
  rcases Parity.unit a y with h|h <;> simp [h]

theorem used_subset (z : Flags n) :
    used o x z ⊆ Internal.vertices (edgesOf (Parity.combine x z)) := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  have hv : u ∈ edgesOf (Parity.combine x z) := by
    have hn := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Parity.combine]
    cases hx : x u <;> cases hz : z u <;> simp_all
  unfold Oriented.owner
  split
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hv,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,hv,rfl⟩)

open scoped Classical in
noncomputable def residual (D : ViewObserver k) (p : Oriented.Plan (dimension k))
    (u v : Flags (dimension k)) :=
  ∑ z ∈ Finset.univ.filter (fun z ↦ reach (k+1) < (used p u z).card ∧
    Internal.hasMatching (k+1) (edgesOf (Parity.combine v z))),
    scaled D v z * Ball.weightAt (k+1) (used p u z).card

theorem identity (D : ViewObserver k) (p : Oriented.Plan (dimension k))
    (u v : Flags (dimension k)) :
    weighted p (transform (scaled D v)) u (k+1) = residual D p u v := by
  classical
  simp only [weighted,residual,Finset.sum_filter,inverse]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : Averaged.factorMean k (Parity.combine v z) = 0
  · simp [scaled,h]
  · simp [nonzero _ h]

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (p : ∀ k, Oriented.Plan (dimension k)) (u v : ∀ k, Flags (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (residual (D k) (p k) (u k) (v k))|) := by
  obtain ⟨ε,hε,h⟩ := Owners.cutoff P hl
  obtain ⟨b,hb,hbnd⟩ := Averaged.uniform hl D hd 1
  have hn : negligible (fun k ↦ ENNReal.ofReal ((1 + ((k+1 : ℕ) : ℝ)^8) * b k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hb (1+(Polynomial.X+1)^8))
    intro k
    rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    exact le_rfl
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε hn)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have he (a : Flags (dimension k)) :
      |(edgeGap k (D k) - transform (scaled (D k) (v k))) a| ≤ b k := by
    have hx := hbnd k (v k) a
    rw [Averaged.transformed] at hx
    rw [Pi.sub_apply,scaled_eq]
    rcases Parity.unit a (v k) with hs|hs
    · simpa [hs] using hx
    · rw [← abs_neg]
      simpa [hs,neg_sub,sub_eq_add_neg,add_comm] using hx
  rw [← Layers.origin_sum,origin_value,← identity]
  apply ENNReal.ofReal_le_ofReal
  refine ((abs_abs_sub_abs_le _ _).trans (abs_sub_le _
    (weighted (p k) (edgeGap k (D k)) (u k) (k+1)) _)).trans ?_
  refine add_le_add (h k hk _ (hd k) _ _) ?_
  rw [subtract]
  exact stable _ _ _ (by omega) ((abs_nonneg _).trans (he Parity.emptyBits)) he

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined

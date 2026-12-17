import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleUpperTest

/-! # A single challenge with lower and upper split-count cutoffs -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
open Interaction Prediction GSWSampling Tangent Tangent.Clique Extrapolate Sides

variable {q m n d l : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n) (χ : ProbComp (ZMod q))
    (fit : d * (m*m) ≤ n) (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ)
    (D : Observer g n p) (r t u : ℕ)
local notation "M" => errorCount g n p
local notation "X" => LearningWithErrors.distr (binary d M χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary d M χ)

def experiment := runLine u (Shared.stack (d+d) u
  (Extrapolate.signed 0 (Paired.test e fit h g p D r t) (fun _ ↦ pure false))
  (subtest e fit g p D r t))

def middle (l t u : ℕ) := Finset.univ.filter fun x : Bits l ↦
  t ≤ (support x).card ∧ (support x).card + u ≤ l

noncomputable def rest :=
  ∑ x ∈ middle l t u, bucket e χ fit g p D r x * Sides.multiplier d t (support x) *
    Sides.multiplier (d+d) u (support x)ᶜ

theorem filtered (ht : d*t^2 ≤ l) (hu : (d+d)*u^2 ≤ l) :
    line u (fun i ↦ mean (part e χ fit g p D r t) (node (d+d) u i)) =
      rest e χ fit g p D r t u := by
  let c := fun x ↦ bucket e χ fit g p D r x * Sides.multiplier d t (support x)
  change line u (fun i ↦ mean (fun W ↦ ∑ x, c x * avoid (support x)ᶜ W) (node (d+d) u i)) = _
  simp_rw [mean_weighted c (fun x ↦ avoid (support x)ᶜ)]
  rw [line_weighted u c (fun x i ↦ mean (avoid (support x)ᶜ) (node (d+d) u i))]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx he ↦ ?_
  change _ * Sides.multiplier (d+d) u (support x)ᶜ = 0
  simp only [middle,Finset.mem_filter,hx,true_and,not_and,not_le] at he
  by_cases hl : t ≤ (support x).card
  · have hc : (support x)ᶜ.card < u := by
      have hm : (support x).card ≤ l := by simpa using Finset.card_le_univ (support x)
      rw [Finset.card_compl,Fintype.card_fin]
      have := he hl
      omega
    rw [multiplier_zero _ _ hu _ hc,mul_zero]
  rw [multiplier_zero _ _ ht _ (lt_of_not_ge hl),mul_zero,zero_mul]

theorem identity (hr : r^2 ≤ m) (hp : 0 < r) (ht : d*t^2 ≤ l) (hu : (d+d)*u^2 ≤ l) :
    4 * (factor r : ℝ)^2 * factor t * factor u * delta X Y (experiment e fit h g p D r t u) =
      rest e χ fit g p D r t u + (-1:ℝ)^(u+t) * Direct.curve g p χ D ∅ := by
  rw [← filtered e χ fit g p D r t u ht hu, pow_add, mul_assoc ((-1:ℝ)^u)]
  refine Shared.stack_delta X Y _ _ hu _ _ _ _ _ ?_ (subtest_eq e χ fit g p D r t hr ht)
  have he := Paired.identity e fit h g p χ D r t hr hp ht
  rw [Paired.truncate e fit g p χ D r t hr ht,regroup e χ fit g p D r hr t ht] at he
  rw [show (4:ℝ)* (factor r:ℝ)^2 * factor t = 2 * (factor r:ℝ)^2 * factor t * 2 by ring,
    mul_assoc, signed_delta, pow_zero, one_mul, he]
  simp [part,avoid,monomialAt]

theorem comparison (hr : r^2 ≤ m) (hp : 0 < r) (ht : d*t^2 ≤ l) (hu : (d+d)*u^2 ≤ l) :
    |Direct.curve g p χ D ∅ - -((-1:ℝ)^(u+t) * rest e χ fit g p D r t u)| =
      (4 * (factor r : ℝ)^2 * factor t * factor u) *
        LearningWithErrors.realAdvantage (binary d M χ) (experiment e fit h g p D r t u) := by
  have he := identity e χ fit h g p D r t u hr hp ht hu
  have hs : (-1:ℝ)^(u+t) * (-1)^(u+t) = 1 := by rw [← mul_pow]; simp
  rw [advantage_eq_boolDistAdvantage, ← abs_of_nonneg (show 0 ≤ 4 * (factor r : ℝ)^2 *
    factor t * factor u by positivity)]
  change _ = |4 * (factor r : ℝ)^2 * factor t * factor u| * |delta X Y (experiment e fit h g p D r t u)|
  rw [← abs_mul, he, sub_neg_eq_add]
  have ha (x : ℝ) : |x| = |(-1:ℝ)^(u+t) * x| := by rw [abs_mul]; simp
  conv_rhs => rw [ha]
  rw [mul_add, ← mul_assoc ((-1:ℝ)^(u+t)) ((-1:ℝ)^(u+t)), hs, one_mul,add_comm]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top

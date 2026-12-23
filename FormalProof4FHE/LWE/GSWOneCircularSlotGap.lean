import FormalProof4FHE.LWE.GSWOneCircularSlotEnergy

/-! # Comparing the original digit prediction with its early rows -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Slot
open Prediction BoundedMoment

variable {q d : ℕ} [NeZero q] (a h L : ℕ) [NeZero L]
  (K : Exterior.Table q d → ProbComp Bool) (χ : ProbComp (ZMod q))
local notation "I" => Index h L
local notation "U" => ($ᵗ Index h L)
local notation "X" => Query.joint a χ d
local notation "C" => Query.correlation a K h L

theorem decompose (x : Draw q d) :
    C x = expectation U (corr a h K x) := by
  let W := ($ᵗ (Fin d → Span.F₂))
  have he : evalDist (W >>= Span.agreement (Query.predictor a K h L x.2) (Query.form x.1)) =
      evalDist (U >>= fun i ↦ W >>= Span.agreement (answer a h K i x.2) (Query.form x.1)) := by
    rw [evalDist_bind_bind_swap U W]
    refine evalDist_bind_congr' _ fun v ↦ ?_
    conv_rhs => rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product,
      ← evalDist_bind]
    simp only [Query.predictor, Query.oracle, answer, Span.agreement, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
  unfold Query.correlation Span.bias Span.meanVote
  rw [expectation_congr_evalDist he, Span.bind_E]
  rfl

noncomputable def early (t : ℕ) (x : Draw q d) :=
  expectation U fun i ↦ if i.1.val < t.choose 2 then corr a h K x i else 0

theorem pointwise (t : ℕ) (x : Draw q d) :
    (C x - early a h L K t x)^2 ≤ total a h L K t x := by
  let f := fun i : I ↦ if i.1.val < t.choose 2 then 0 else corr a h K x i
  have he : C x - early a h L K t x = expectation U f := by
    rw [decompose]
    unfold early expectation
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    by_cases hi : i.1.val < t.choose 2 <;> simp [hi]
  rw [he]
  refine (Query.jensen _ _).trans ?_
  conv_rhs => rw [← expectation_const U (total a h L K t x)]
  refine Span.mono_E _ fun i ↦ ?_
  unfold f
  split
  · simpa using total_nonneg a h L K t x
  next hi => exact slot_le a h L K t x i (Nat.le_of_not_lt hi)

noncomputable def earlyBias (t : ℕ) := |expectation X (early a h L K t)| / 2

theorem comparison (t : ℕ) :
    |High.predictionBias a χ K h L - earlyBias a h L K χ t| ≤
      Real.sqrt (mean a h L K χ t) := by
  have he : High.predictionBias a χ K h L = |expectation X C| / 2 := by
    rw [Query.correlation_eq, High.predictionBias]
    conv_rhs => arg 2; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← abs_div]
    congr 1
    ring
  have hs : (expectation X C - expectation X (early a h L K t))^2 ≤ mean a h L K χ t := by
    have hd : expectation X C - expectation X (early a h L K t) =
        expectation X (fun x ↦ C x - early a h L K t x) := by
      simp only [expectation, mul_sub, Finset.sum_sub_distrib]
    rw [hd]
    exact (Query.jensen _ _).trans (Span.mono_E _ (pointwise a h L K t))
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs] at hr
  rw [he, earlyBias, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (half_le_self (abs_nonneg _)).trans ((abs_abs_sub_abs_le _ _).trans hr)

end FormalProof4FHE.LWE.GSWOneCircular.Slot

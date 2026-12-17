import FormalProof4FHE.LWE.GSWOneCircularSlotPad

/-! # Simultaneous control of the correlations on the actual, unerased table -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Slot
open Prediction BoundedMoment

variable {q d m t : ℕ} [NeZero q] (hm : m ≤ d) (ht : t ≤ m)
  (a h L : ℕ) [NeZero L] (K : Exterior.Table q d → ProbComp Bool) (χ : ProbComp (ZMod q))

noncomputable def total (t : ℕ) (x : Draw q d) :=
  ∑ i : Index h L, if t.choose 2 ≤ i.1.val then (corr a h K x i)^2 else 0

omit [NeZero L] in
theorem total_eq (t : ℕ) (x : Draw q d) :
    total a h L K t (Exterior.remove a t x) = total a h L K t x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  next hi => rw [invariant a t h K x i hi]
  · rfl

omit [NeZero L] in
theorem total_nonneg (t : ℕ) (x : Draw q d) : 0 ≤ total a h L K t x :=
  Finset.sum_nonneg fun _ _ ↦ by split <;> positivity

omit [NeZero L] in
theorem slot_le (t : ℕ) (x : Draw q d) (i : Index h L) (hi : late h t i) :
    (corr a h K x i)^2 ≤ total a h L K t x := by
  unfold total
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : Index h L ↦
    if t.choose 2 ≤ j.1.val then (corr a h K x j)^2 else 0)
    (fun j _ ↦ by split <;> positivity) (Finset.mem_univ i))
  unfold late at hi
  rw [ite_eq_left hi]

def loss (m t h L : ℕ) := 2^(m-t) * ((h.choose 2+1) * L)

theorem guess_bound (x : Draw q d) :
    total a h L K t (simulated hm ht a x (target hm ht x.1)) ≤
      loss m t h L * average hm ht a h L K x := by
  have hc : (loss m t h L : ℝ) =
      (Fintype.card (Bits (m-t)) : ℝ) * Fintype.card (Index h L) := by
    simp [loss, Bits, Index]
  rw [hc, average, SquaredBias.expectation_uniform_eq_sum_div, mul_comm
    (Fintype.card (Bits (m-t)) : ℝ), mul_assoc, mul_div_cancel₀ _ (by positivity)]
  simp_rw [SquaredBias.expectation_uniform_eq_sum_div]
  rw [← Finset.sum_div, mul_div_cancel₀ _ (by positivity)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun g ↦
    ∑ i : Index h L, (corr a h K (simulated hm ht a x g) i)^2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (target hm ht x.1)))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split <;> first | exact le_rfl | exact sq_nonneg _

noncomputable def mean (t : ℕ) :=
  expectation (Query.joint a χ d) (total a h L K t)

noncomputable def budget :=
  expectation (Pair.instanceDraw d (d.choose 2) χ) (average hm ht a h L K)

theorem mean_le :
    mean a h L K χ t ≤ loss m t h L * budget hm ht a h L K χ := by
  have he : mean a h L K χ t = expectation (Exterior.sample a χ d t) (total a h L K t) := by
    simp only [mean, Exterior.sample, expectation_map, total_eq]
  rw [he, expectation_congr_evalDist (joint hm ht a χ), expectation_map, budget,
    ← expectation_const_mul]
  exact Span.mono_E _ (guess_bound hm ht a h L K)

end FormalProof4FHE.LWE.GSWOneCircular.Slot

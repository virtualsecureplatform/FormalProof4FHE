import FormalProof4FHE.LWE.GSWOneCircularDirectPredict

/-! # Accounting for the bounded ticket sampler at the two endpoints -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
open GSWSampling Prediction Interaction Extrapolate

variable {q n m : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p R rounds : ℕ)
  (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

theorem score_distance (s : Bits n) (K : BatchTranscript (ZMod q) n m → ProbComp Bool) :
    |score (Twin.fixed W m s) K - score (Twin.fixed U m s) K| ≤
      (m:ℝ) * (1/2:ℝ)^rounds := by
  unfold score
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ((tvDist_bind_right_le K _ _).trans ?_)
  unfold Twin.fixed
  apply tvDist_bind_left_le_const'
  intro A
  refine (tvDist_bind_right_le _ _ _).trans ?_
  unfold ProbComp.sampleIID
  refine (FiniteProduct.tvDist_fin_mOfFn_le_sum _ _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ (α := Fin m))
    (fun _ _ ↦ UniformInterval.sample_tvDist_le q R rounds)

theorem curve_distance (S : Groups n) :
    |curve g p W D S - curve g p U D S| ≤ 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [curve, curve, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (score_distance R rounds s _) (score_distance R rounds s _))

theorem mean_distance (j : ℕ) :
    |mean (curve g p W D) j - mean (curve g p U D) j| ≤
      2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  have h := Internal.Shuffle.mean_bound (fun S ↦ curve g p W D S - curve g p U D S)
    _ (by positivity : 0 ≤ 2 * ((M:ℝ) * (1/2:ℝ)^rounds)) (curve_distance g p R rounds D) j
  simpa only [mean, Finset.sum_sub_distrib, sub_div] using h

theorem sum_layer (h : ℕ) (hh : h ≤ n) :
    (∑ j ∈ Finset.range h, layerBias g p R D j) = curve g p U D ∅ - mean (curve g p U D) h := by
  have he : (∑ j ∈ Finset.range h, layerBias g p R D j) =
      ∑ j ∈ Finset.range h, (mean (curve g p U D) j - mean (curve g p U D) (j+1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [layer_eq, Square.star_eq _ _ ((Finset.mem_range.mp hj).trans_le hh)]
  rw [he, Finset.sum_range_sub']
  simp [mean, layer]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip

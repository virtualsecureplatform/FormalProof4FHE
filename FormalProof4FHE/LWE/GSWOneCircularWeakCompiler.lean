import FormalProof4FHE.LWE.GSWOneCircularStoredParityConverse

/-! # Removing dependence on the secret of a successful simulation -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
open GSWSampling GSWStoredSecurityView GSWMixedStoredView Prediction Reduction
  GSWBinaryRandomization BoundedMoment

variable {q n r : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds
local notation "T" => target g n p
variable (D : Observer g n p)
local notation "K" => liftObserver g n p D


def retarget (X : Raw) : ProbComp Bool := do
  let b ← $ᵗ Bits n
  K (transformTranscript (shape g n p) (GSWMixedStoredView.weight g n p) b X)

theorem uniform :
    evalDist (($ᵗ Raw) >>= retarget g p D) = evalDist (ideal g n p >>= D) := by
  unfold retarget
  simp only [ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits n) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  exact evalDist_bind_bijective_uniform_cross _
    (transformTranscript_bijective (shape g n p) (GSWMixedStoredView.weight g n p) b) K

theorem exact_law (s : Bits n) :
    evalDist (fixedRealView g U s >>= retarget g p D) = evalDist (real g n p U >>= D) := by
  have hs : evalDist ((fun x ↦ -x) <$> U) = evalDist U :=
    Tangent.Clique.Direct.Flip.symmetry R (some ((0 : Fin 1), (0 : ZMod q)))
  have hx := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p U) D
  refine Eq.trans ?_ hx.symm
  unfold retarget
  rw [evalDist_bind_bind_swap]
  simp only [bind_assoc, pure_bind]
  have he := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (flip_uniform_evalDist s)
    (fun t ↦ fixedRealView g U t >>= K)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at he
  refine Eq.trans ?_ he
  refine evalDist_bind_congr' _ fun b ↦ ?_
  have ht := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (transformTranscript_realView_evalDist (shape g n p) (GSWMixedStoredView.weight g n p) b
      (ProbComp.sampleIID M U) s (transformError_sampleIID_evalDist (shape g n p) b U hs)) K
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at ht
  exact ht

theorem ticket (s : Bits n) :
    tvDist (fixedRealView (n := n) (p := p) g W s) (fixedRealView g U s) ≤
      (M:ℝ) * (1/2:ℝ)^rounds := by
  unfold fixedRealView GSWBinaryRandomization.realView
  apply tvDist_bind_left_le_const'
  intro A
  refine (tvDist_bind_right_le _ _ _).trans ?_
  unfold ProbComp.sampleIID
  refine (FiniteProduct.tvDist_fin_mOfFn_le_sum _ _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ (α := Fin M))
    (fun _ _ ↦ UniformInterval.sample_tvDist_le q R rounds)

theorem fixed_law (s : Bits n) :
    draw T R rounds s 0 = fixedRealView (p := p) g W s := by
  have hs := Layout.signal_eq g n p s
  unfold shape GSWMixedStoredView.weight at hs
  simp only [fixedRealView, GSWBinaryRandomization.realView, draw, emit, zero_add, target, hs]

theorem retarget_le (s : Bits n) :
    (Pr[= true | real g n p W >>= D]).toReal -
      (Pr[= true | draw T R rounds s 0 >>= retarget g p D]).toReal ≤
        2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [fixed_law, two_mul]
  have hu := probOutput_congr (rfl : true = true) (exact_law g p R D s)
  rw [← sub_add_sub_cancel _ (Pr[= true | real g n p U >>= D]).toReal _]
  apply add_le_add
  · have hw := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p W) D
    have hv := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p U) D
    rw [probOutput_congr rfl hw, probOutput_congr rfl hv]
    simp only [bind_assoc, pure_bind]
    refine (le_abs_self _).trans ((abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_)
    apply tvDist_bind_left_le_const'
    intro t
    exact (tvDist_bind_right_le K _ _).trans (ticket g p R rounds t)
  · rw [← hu]
    refine (le_abs_self _).trans ((abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_)
    rw [tvDist_comm]
    exact (tvDist_bind_right_le _ _ _).trans (ticket g p R rounds s)

end FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler

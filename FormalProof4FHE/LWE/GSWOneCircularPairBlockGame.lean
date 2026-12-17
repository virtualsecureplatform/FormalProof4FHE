import FormalProof4FHE.LWE.GSWOneCircularPairBlock

/-! # A fixed-secret acceptance bound for the original fresh stored view -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block
open GSWSampling Prediction Reduction Restriction

variable {q d l n r : ℕ} [NeZero q] (u v : Fin d) (a T : ℕ) (S : Solver q d r)
  (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (E R rounds : ℕ) (D : Observer g n p)
local notation "N" => d.choose 2
local notation "H" => (d.choose 2 * (1+r))
local notation "M" => errorCount g n p
local notation "F" => internal e g p
local notation "C" => compile u v a S e g p
local notation "K" => Restriction.reduce e g p D
local notation "Wide" => UniformInterval.sample q R rounds
local notation "ρ" => ENNReal.toReal (rate χ u v a T S) ^ N

def trial := Reduction.reduce C R rounds K

theorem pointwise (hq : 2 ∣ q) (hu : u ≠ v) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2^(j.val-a)*T ≤ 2^a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (s : Bits d) :
    ρ * (Pr[= true | draw F R rounds s 0 >>= K]).toReal ≤
      (Pr[= true | aux χ H M s >>= fun z ↦
        draw F R rounds s (Reduction.residual C F (s,z)) >>= K]).toReal +
      loss M R rounds (E+2^a) := by
  refine (mul_le_mul_of_nonneg_right
    (conditional_rate u v a T S e g p χ E hq hu hb hs hχ s) ENNReal.toReal_nonneg).trans ?_
  refine WeakCompiler.weighted _ _ _ _ _ (by unfold loss; positivity) fun z hz ↦ ?_
  have ha := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le K _ _).trans (good C F R rounds (E+2^a) (s,z) hz))
  linarith [(abs_le.mp ha).1]

variable (R' : ℕ) (c δ : ℝ) (hlocal : ∀ s : Bits d,
    c * (Pr[= true | draw (internal e g p) R rounds s 0 >>= (Restriction.reduce e g p D)]).toReal ≤
      (Pr[= true | aux χ (d.choose 2 * (1+r)) (errorCount g n p) s >>= fun z ↦
        draw (internal e g p) R' rounds s (Reduction.residual (compile u v a S e g p) (internal e g p) (s,z)) >>= (Restriction.reduce e g p D)]).toReal + δ)

include hlocal in
theorem lower :
    c * (Pr[= true | real g n p Wide >>= D]).toReal ≤
      (Pr[= true | LearningWithErrors.realExperiment (binary d (H+M) χ)
        (trial u v a S e g p R' rounds D)]).toReal + δ := by
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (normalized C F χ R' rounds) K
  simp only [bind_assoc] at hr
  unfold LearningWithErrors.realExperiment trial Reduction.reduce
  rw [probOutput_congr rfl hr, ← probOutput_congr rfl (Core.block_law e g p R rounds D)]
  simp only [Core.block, tapes, bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card,
    Finset.mul_expect]
  conv_rhs => rhs; rw [← Finset.expect_const (ι := Bits d) Finset.univ_nonempty
    (δ)]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ hlocal s

include hlocal in
theorem transfer :
    c * (Pr[= true | real g n p Wide >>= D]).toReal ≤
      LearningWithErrors.realAdvantage (binary d (H+M) χ) (trial u v a S e g p R' rounds D) +
        (Pr[= true | ideal g n p >>= D]).toReal + δ := by
  refine (lower u v a S e g p χ R rounds D R' c δ hlocal).trans (add_le_add ?_ le_rfl)
  have he : evalDist (LearningWithErrors.randomExperiment (binary d (H+M) χ)
      (trial u v a S e g p R' rounds D)) = evalDist (ideal g n p >>= D) := by
    unfold LearningWithErrors.randomExperiment
    rw [show LearningWithErrors.uniformDistr (binary d (H+M) χ) =
      ($ᵗ BatchTranscript (ZMod q) d (H+M)) from
        AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
    have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
      (Reduction.uniform C R' rounds) K
    rw [bind_assoc] at h
    exact h.trans (Core.uniform_law e g p D)
  rw [advantage_eq_boolDistAdvantage, ← probOutput_congr rfl he]
  exact sub_le_iff_le_add.mp (le_abs_self _)

theorem upper (hq : 2 ∣ q) (hu : u ≠ v) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2^(j.val-a)*T ≤ 2^a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    ρ * (Pr[= true | real g n p Wide >>= D]).toReal ≤
      LearningWithErrors.realAdvantage (binary d (H+M) χ) (trial u v a S e g p R rounds D) +
        (Pr[= true | ideal g n p >>= D]).toReal + loss M R rounds (E+2^a) := by
  exact transfer u v a S e g p χ R rounds D R _ _
    (pointwise u v a T S e g p χ E R rounds D hq hu hb hs hχ)

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block

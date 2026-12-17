import FormalProof4FHE.LWE.GSWOneCircularIntervalCover

/-! # A multiplicative comparison for the actual bounded sampler -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

variable {q n r : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p R rounds B : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds
local notation "T" => target g n p
variable (D : Observer g n p)
local notation "K" => liftObserver g n p D

variable {m : ℕ}

theorem sampled (d : Fin m → ZMod q) (F : (Fin m → ZMod q) → ProbComp Bool) :
    |(Pr[= true | ProbComp.sampleIID m W >>= fun e ↦ F (d+e)]).toReal -
      (Pr[= true | ProbComp.sampleIID m U >>= fun e ↦ F (d+e)]).toReal| ≤
        (m:ℝ) * (1/2:ℝ)^rounds := by
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ((tvDist_bind_right_le _ _ _).trans ?_)
  unfold ProbComp.sampleIID
  refine (FiniteProduct.tvDist_fin_mOfFn_le_sum _ _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ (α := Fin m))
    (fun _ _ ↦ UniformInterval.sample_tvDist_le q R rounds)

theorem bounded (d : Fin m → ZMod q) (F : (Fin m → ZMod q) → ProbComp Bool)
    (h : 2*m*B ≤ R) (hd : ∀ i, (LatticeCrypto.centeredRepr (d i)).natAbs ≤ B) :
    (Pr[= true | ProbComp.sampleIID m W >>= fun e ↦ F (0+e)]).toReal / 2 ≤
      (Pr[= true | ProbComp.sampleIID m (UniformInterval.sample q (R+B) rounds) >>=
        fun e ↦ F (d+e)]).toReal + 2 * ((m:ℝ) * (1/2:ℝ)^rounds) := by
  have hu := (abs_le.mp (sampled R rounds 0 F)).2
  have hv := (abs_le.mp (sampled (R+B) rounds d F)).1
  simp only [zero_add] at hu ⊢
  linarith [dominate R B d h F hd, show 0 ≤ (m:ℝ) * (1/2:ℝ)^rounds by positivity]

theorem fixed (s : Bits n) (d : Fin M → ZMod q) (h : 2*M*B ≤ R)
    (hd : ∀ i, (LatticeCrypto.centeredRepr (d i)).natAbs ≤ B) :
    (Pr[= true | real g n p W >>= D]).toReal / 2 ≤
      (Pr[= true | draw T (R+B) rounds s d >>= retarget g p D]).toReal +
      3 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  have ht := retarget_le g p R rounds D s
  suffices he : (Pr[= true | draw T R rounds s 0 >>= retarget g p D]).toReal / 2 ≤
      (Pr[= true | draw T (R+B) rounds s d >>= retarget g p D]).toReal +
      2 * ((M:ℝ) * (1/2:ℝ)^rounds) by linarith
  simp only [draw, bind_assoc, pure_bind]
  rw [PartialSearch.event, PartialSearch.event, div_eq_mul_one_div, mul_comm,
    ← expectation_const_mul, ← expectation_const ($ᵗ Matrix (Fin n) (Fin M) (ZMod q))
      (2 * ((M:ℝ) * (1/2:ℝ)^rounds)), ← expectation_add]
  refine Span.mono_E _ fun A ↦ ?_
  rw [mul_comm, ← div_eq_mul_one_div]
  exact bounded R rounds B d (fun e ↦ retarget g p D (emit T s A e)) h hd

variable (C : GSWTranscriptCompiler.Compiler (ZMod q) n r (errorCount g n p))
  (χ : ProbComp (ZMod q))

noncomputable def signedGap :=
  (Pr[= true | LearningWithErrors.realExperiment (binary n (r+M) χ)
    (test g p (R+B) rounds D C)]).toReal -
  (Pr[= true | LearningWithErrors.randomExperiment (binary n (r+M) χ)
    (test g p (R+B) rounds D C)]).toReal

theorem signed_upper (h : 2*M*B ≤ R) :
    rate g p C χ B * ((Pr[= true | real g n p W >>= D]).toReal / 2) ≤
      signedGap g p R rounds B D C χ +
      (Pr[= true | ideal g n p >>= D]).toReal +
      3 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  let L := binary n (r+M) χ
  let A := test g p (R+B) rounds D C
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (normalized C T χ (R+B) rounds) (retarget g p D)
  simp only [bind_assoc] at hr
  refine le_trans (b := (Pr[= true | LearningWithErrors.realExperiment L A]).toReal +
    3 * ((M:ℝ) * (1/2:ℝ)^rounds)) ?_ (add_le_add ?_ le_rfl)
  · unfold L A LearningWithErrors.realExperiment test reduce
    rw [probOutput_congr rfl hr, rate]
    refine weighted _ _ _ _ _ (by positivity) fun t ht ↦ ?_
    exact fixed g p R rounds B D t.1 _ h fun i ↦ Nat.le_of_not_gt (fun hi ↦ ht ⟨i,hi⟩)
  have hu : evalDist (LearningWithErrors.randomExperiment L A) = evalDist (ideal g n p >>= D) := by
    unfold L LearningWithErrors.randomExperiment
    rw [show LearningWithErrors.uniformDistr (binary n (r+M) χ) =
      ($ᵗ BatchTranscript (ZMod q) n (r+M)) from
        AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
    have hx := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
      (Reduction.uniform C (R+B) rounds) (retarget g p D)
    rw [bind_assoc] at hx
    exact hx.trans (WeakCompiler.uniform g p D)
  rw [signedGap, ← probOutput_congr rfl hu]
  exact (sub_add_cancel _ _).symm.le

theorem upper (h : 2*M*B ≤ R) :
    rate g p C χ B * ((Pr[= true | real g n p W >>= D]).toReal / 2) ≤
      LearningWithErrors.realAdvantage (binary n (r+M) χ) (test g p (R+B) rounds D C) +
      (Pr[= true | ideal g n p >>= D]).toReal +
      3 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  refine (signed_upper g p R rounds B D C χ h).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [advantage_eq_boolDistAdvantage]
  exact le_abs_self _

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover

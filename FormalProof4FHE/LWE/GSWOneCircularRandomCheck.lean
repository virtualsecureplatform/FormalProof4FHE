import FormalProof4FHE.LWE.GSWOneCircularSearchFamily
import FormalProof4FHE.LWE.GSWOneCircularValidation

/-! # Checking a randomized solver against an independent last LWE row -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.RandomCheck
open GSWQuadraticPreimage Prediction BoundedMoment

variable {q n r : ℕ} [NeZero q]
local notation "Raw" => BatchTranscript (ZMod q) n r
local notation "Last" => BatchTranscript (ZMod q) n 1
variable (S : BatchTranscript (ZMod q) n r → ProbComp (Bits n)) (E : ℕ) (χ : ProbComp (ZMod q))

def check (x : Bits n × Last) : Bool :=
  decide ((LatticeCrypto.centeredRepr
    (x.2.2 0 - vecMul (GSWSelfKey.binaryEmbed x.1) x.2.1 0)).natAbs ≤ E)

def sample (x : View (ZMod q) n r 1) := (fun s ↦ (s,x.2)) <$> S x.1

def test (x : BatchTranscript (ZMod q) n (r+1)) :=
  check E <$> sample S (splitEquiv (ZMod q) n r 1 x)

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (binary n (r+1) χ) (test S E)) =
      evalDist (check E <$> (Pair.instanceDraw n r χ >>= fun x ↦
        Validation.extra χ x >>= sample S)) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist n r 1 ($ᵗ (Bits n)) GSWSelfKey.binaryEmbed χ)
    (fun x ↦ check E <$> sample S (TwoBlock.toTranscriptPair x))
  simp only [bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def, Pair.instanceDraw]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun bits ↦ ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [Validation.extra, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary n (r+1) χ) (test S E)) =
      evalDist (check E <$> (do
        let X ← $ᵗ Raw
        let t ← S X
        let A ← $ᵗ Matrix (Fin n) (Fin 1) (ZMod q)
        let b ← $ᵗ (Fin 1 → ZMod q)
        return (t,A,b))) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary n (r+1) χ) =
    ($ᵗ BatchTranscript (ZMod q) n (r+1)) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  let e := splitEquiv (ZMod q) n r 1
  have h := evalDist_map_bijective_uniform_cross (α := BatchTranscript (ZMod q) n (r+1))
    e e.bijective
  have ht := SharedRandomness.evalDist_bind_eq_of_evalDist_eq h
    (fun x ↦ check E <$> sample S x)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at ht
  simp only [test, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine ht.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [sample, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun t ↦ ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc, pure_bind]

theorem uniform_le :
    Pr[= true | LearningWithErrors.randomExperiment (binary n (r+1) χ) (test S E)] ≤
      (2*E+1 : ℝ≥0∞) / q := by
  rw [probOutput_congr rfl (uniform_law S E χ), probOutput_map]
  apply probEvent_bind_le_of_forall_le
  intro X _
  apply probEvent_bind_le_of_forall_le
  intro t _
  apply probEvent_bind_le_of_forall_le
  intro A _
  let e := Equiv.funUnique (Fin 1) (ZMod q)
  have hu := evalDist_map_bijective_uniform_cross (α := Fin 1 → ZMod q) e e.bijective
  let P := fun b : ZMod q ↦ (LatticeCrypto.centeredRepr
    (b - vecMul (GSWSelfKey.binaryEmbed t) A 0)).natAbs ≤ E
  have hm := probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) hu
  rw [probEvent_map] at hm
  refine le_trans (probEvent_bind_pure_comp _ (fun b ↦ (t,A,b)) (fun y ↦ check E y = true)).le ?_
  simp only [check, decide_eq_true_eq]
  exact hm.le.trans (GSWQuadraticPreimageRowSupport.uniform_verification_acceptance_le E _)


theorem indicator {A : Type} [Fintype A] [DecidableEq A] (P : ProbComp A) (x : A) :
    expectation P (fun t ↦ if t = x then 1 else 0) = (Pr[= x | P]).toReal := by
  simp [expectation]

noncomputable def score :=
  expectation (Pair.instanceDraw n r χ) (fun X ↦ (Pr[= X.1 | S X.2]).toReal)

theorem real_le (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    score S χ ≤
    (Pr[= true | LearningWithErrors.realExperiment (binary n (r+1) χ) (test S E)]).toReal := by
  rw [probOutput_congr rfl (real_law S E χ), ← indicator, expectation_map, Span.bind_E]
  apply Span.mono_E
  intro X
  rw [Span.bind_E]
  simp only [Validation.extra, Span.bind_E, expectation_pure, sample, expectation_map]
  rw [← expectation_const ($ᵗ Matrix (Fin n) (Fin 1) (ZMod q)) (Pr[= X.1 | S X.2]).toReal]
  apply Span.mono_E
  intro A
  rw [← expectation_const (ProbComp.sampleIID 1 χ) (Pr[= X.1 | S X.2]).toReal]
  unfold expectation
  refine Finset.sum_le_sum fun f _ ↦ ?_
  by_cases hf : f ∈ support (ProbComp.sampleIID 1 χ)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    rw [← indicator]
    apply Span.mono_E
    intro t
    by_cases ht : t = X.1
    · subst t
      simp [check, hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf 0)]
    · simp only [ite_eq_right ht]; split <;> norm_num
  · simp [probOutput_eq_zero_of_not_mem_support hf]

theorem bound (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    ENNReal.ofReal (score S χ) ≤ (2*E+1 : ℝ≥0∞) / q +
      ENNReal.ofReal (LearningWithErrors.realAdvantage (binary n (r+1) χ) (test S E)) := by
  refine (ENNReal.ofReal_le_ofReal (real_le S E χ hχ)).trans ?_
  rw [ENNReal.ofReal_toReal probOutput_ne_top, advantage_eq_boolDistAdvantage]
  exact (ProbComp.probOutput_true_le_add_ofReal_boolDistAdvantage _ _).trans
    (add_le_add (uniform_le S E χ) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.RandomCheck

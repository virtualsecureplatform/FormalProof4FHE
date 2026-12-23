import FormalProof4FHE.LWE.GSWOneCircularGrid
import FormalProof4FHE.LWE.GSWQuadraticPreimageRowSupport

/-! # Check a public binary key list on one held-out row -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Validation
open GSWQuadraticPreimage

variable {q n r : ℕ} [NeZero q]

abbrev Extractor (q n r : ℕ) := BatchTranscript (ZMod q) n r → List (List Bool)

def readBits (xs : List Bool) (i : Fin n) : Bool := xs[i.val]?.getD false

theorem read_map (s : Fin n → Bool) : readBits (n := n) ((List.finRange n).map s) = s := by
  funext i
  simp [readBits, i.isLt]

variable (L : Extractor q n r) (E : ℕ) (χ : ProbComp (ZMod q))

def check (x : View (ZMod q) n r 1) : Bool :=
  decide (∃ i : Fin (L x.1).length, (LatticeCrypto.centeredRepr
    (x.2.2 0 - vecMul (GSWSelfKey.binaryEmbed (readBits ((L x.1).get i))) x.2.1 0)).natAbs ≤ E)

def test (x : BatchTranscript (ZMod q) n (r + 1)) : ProbComp Bool :=
  pure (check L E (splitEquiv (ZMod q) n r 1 x))

def extra (x : (Fin n → Bool) × BatchTranscript (ZMod q) n r) :
    ProbComp (View (ZMod q) n r 1) := do
  let A ← $ᵗ Matrix (Fin n) (Fin 1) (ZMod q)
  let e ← ProbComp.sampleIID 1 χ
  return (x.2, A, vecMul (GSWSelfKey.binaryEmbed x.1) A + e)

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (binary n (r + 1) χ) (test L E)) =
    evalDist (check L E <$> (Pair.instanceDraw n r χ >>= extra χ)) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist n r 1 ($ᵗ (Fin n → Bool)) GSWSelfKey.binaryEmbed χ)
    (fun x ↦ pure (check L E (TwoBlock.toTranscriptPair x)))
  simp only [bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def, Pair.instanceDraw]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun bits ↦ ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [extra, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem reject_le (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    Pr[= false | LearningWithErrors.realExperiment (binary n (r + 1) χ) (test L E)] ≤
      Pr[fun x ↦ (List.finRange n).map x.1 ∉ L x.2 | Pair.instanceDraw n r χ] := by
  rw [probOutput_congr rfl (real_law L E χ), probOutput_map]
  apply probEvent_bind_le_probEvent
  intro x _ h
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (not_not.mp h)
  apply probEvent_eq_zero_iff.mpr
  intro y hy
  simp only [extra, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨A, _, e, he, rfl⟩ := hy
  simp only [check, decide_eq_false_iff_not, not_not]
  refine ⟨i, ?_⟩
  rw [hi, read_map, Pi.add_apply, add_sub_cancel_left]
  exact hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he 0)

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary n (r + 1) χ) (test L E)) =
    evalDist (check L E <$> ($ᵗ View (ZMod q) n r 1)) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary n (r + 1) χ) =
    ($ᵗ BatchTranscript (ZMod q) n (r + 1)) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  let e := splitEquiv (ZMod q) n r 1
  have h := evalDist_map_bijective_uniform_cross (α := BatchTranscript (ZMod q) n (r + 1))
    e e.bijective
  simpa only [Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind] using! evalDist_map_eq_of_evalDist_eq h (check L E)

theorem uniform_le (N : ℕ) (hN : ∀ x, (L x).length ≤ N) :
    Pr[= true | LearningWithErrors.randomExperiment (binary n (r + 1) χ) (test L E)] ≤
      (N : ℝ≥0∞) * ((2 * E + 1 : ℝ≥0∞) / q) := by
  rw [probOutput_congr rfl (uniform_law L E χ), probOutput_map]
  have h := FiniteProduct.evalDist_independent_uniform_product
    (first := BatchTranscript (ZMod q) n r) (second := BatchTranscript (ZMod q) n 1)
  refine le_trans (le_of_eq (probEvent_congr' (fun _ _ ↦ Iff.rfl) h.symm)) ?_
  apply probEvent_bind_le_of_forall_le
  intro X _
  have h' := FiniteProduct.evalDist_independent_uniform_product
    (first := Matrix (Fin n) (Fin 1) (ZMod q)) (second := Fin 1 → ZMod q)
  have hb := SharedRandomness.evalDist_bind_eq_of_evalDist_eq h'.symm (fun x ↦ pure (X, x))
  refine le_trans (le_of_eq (probEvent_congr' (fun _ _ ↦ Iff.rfl) hb)) ?_
  simp only [bind_assoc, pure_bind]
  apply probEvent_bind_le_of_forall_le
  intro A _
  let P := fun (i : Fin (L X).length) (b : ZMod q) ↦ (LatticeCrypto.centeredRepr
    (b - vecMul (GSWSelfKey.binaryEmbed (readBits ((L X).get i))) A 0)).natAbs ≤ E
  let e := Equiv.funUnique (Fin 1) (ZMod q)
  have hu := evalDist_map_bijective_uniform_cross (α := Fin 1 → ZMod q) e e.bijective
  have hm := probEvent_congr' (p := fun b ↦ ∃ i ∈ Finset.univ, P i b)
    (q := fun b ↦ ∃ i ∈ Finset.univ, P i b) (fun _ _ ↦ Iff.rfl) hu
  rw [probEvent_map] at hm
  refine le_trans ?_ (hm.le.trans ((probEvent_exists_finset_le_sum _ _ P).trans ?_))
  · refine le_trans (probEvent_bind_pure_comp _ (fun x ↦ (X, A, x)) (fun y ↦ check L E y = true)).le ?_
    apply probEvent_mono''
    intro b hcheck
    simpa [P, check, e] using hcheck
  · refine (Finset.sum_le_sum (fun i _ ↦
      GSWQuadraticPreimageRowSupport.uniform_verification_acceptance_le E
        (vecMul (GSWSelfKey.binaryEmbed (readBits ((L X).get i))) A 0))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN X)) (by positivity)

theorem gap (N : ℕ) (hN : ∀ x, (L x).length ≤ N)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    1 ≤ Pr[fun x ↦ (List.finRange n).map x.1 ∉ L x.2 | Pair.instanceDraw n r χ] +
      ((N : ℝ≥0∞) * ((2 * E + 1 : ℝ≥0∞) / q) +
        ENNReal.ofReal (LearningWithErrors.realAdvantage (binary n (r + 1) χ) (test L E))) := by
  have hr := reject_le L E χ hχ
  rw [probOutput_false_eq_sub, probFailure_eq_zero, tsub_zero] at hr
  rw [advantage_eq_boolDistAdvantage]
  exact (tsub_le_iff_right.mp hr).trans (add_le_add le_rfl
    ((ProbComp.probOutput_true_le_add_ofReal_boolDistAdvantage _ _).trans
      (add_le_add (uniform_le L E χ N hN) le_rfl)))

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def accidental (k : ℕ) : ℝ≥0∞ :=
  (dimension k + 1 : ℝ≥0∞) * ((2 * narrowPrecision k + 1 : ℝ≥0∞) / modulus k)

theorem accidental_negligible : negligible accidental := by
  let P : Polynomial ℕ :=
    (2 * (Polynomial.X + 1) ^ 5 + 1) * (2 * (Polynomial.X + 1) ^ 4 + 1)
  refine negligible_of_le ?_ (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible P)
  intro k
  have he : P.eval k = (dimension k + 1) * (2 * narrowPrecision k + 1) := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, narrowPrecision, scale]
  unfold accidental
  rw [he, div_eq_mul_inv, ← mul_assoc]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm : 2 ^ k ≤ modulus k := by
    unfold modulus
    exact Nat.pow_le_pow_right (by decide) (parameter_le_retries k)
  rw [div_pow, one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hm)

variable {rows : ℕ → ℕ} (S : ∀ k, Algorithm k (rows k))

noncomputable def validationCost (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (LearningWithErrors.realAdvantage
    (binary (dimension k) (rows k + 1) (narrow k))
    (test (Grid.recover S k) (narrowPrecision k)))

open scoped Topology in
theorem grid_obstruction (hard : negligible (validationCost S)) :
    ¬negligible (pairError (fun k ↦ Grid.combine (S k))) := by
  intro hp
  have h := negligible_add (Grid.listFailure_negligible S hp)
    (negligible_add accidental_negligible hard)
  have ht : Filter.Tendsto (Grid.listFailure S + (accidental + validationCost S))
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using h 0
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  apply hk.not_ge
  simpa only [Nat.cast_add, Nat.cast_one, Pi.add_apply, Grid.listFailure, accidental,
    validationCost] using gap (Grid.recover S k) (narrowPrecision k) (narrow k)
      (dimension k + 1) (Grid.recover_length S k) (narrow_support_bound k)

end FormalProof4FHE.LWE.GSWOneCircular.Validation

import FormalProof4FHE.LWE.GSWOneCircularStoredParityCorrection

/-! # Secret-affine body shifts for whole-key recovery on the native batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine
open GSWSelfKey Prediction BoundedMoment
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Secret (k : ℕ) := Bits (dimension k)
abbrev Body (k : ℕ) := Fin (count k) → ZMod (modulus k)

def applyShift (k : ℕ) (z : Batch k) (s : Secret k) : Batch k :=
  (0,vecMul (binaryEmbed s) z.1 + z.2)

noncomputable def response (k : ℕ) (f : Guess k) (x : Sample k) (z : Batch k) :=
  reward k f x (applyShift k z x.1)

theorem reindex (k : ℕ) (f : Guess k) (z : Batch k) :
    expectation (source k) (fun x ↦ response k f x z) = fixed k f (-z.1,z.2) := by
  simp only [fixed,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun t : ℝ ↦ t / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight z.1) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  simp only [response,applyShift,reward,Prod.mk_add_mk,Equiv.coe_addRight,
    add_zero,add_neg_cancel_right,vecMul_add]
  simp only [add_assoc,add_left_comm e (vecMul _ z.1)]

variable (f : ∀ k, Guess k) {P : Polynomial ℕ}

theorem uniform_affine (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k)) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k z, expectation (source k) (fun x ↦ response k (f k) x z) ≤ ε k := by
  obtain ⟨ε,he,hu⟩ := uniform f hl hf
  exact ⟨ε,he,fun k z ↦ (reindex k (f k) z).le.trans (hu k _)⟩

def genuine (k : ℕ) : Batch k :=
  (Layout.affine (native k) (dimension k) (publicSamples k),0)

def cross (k : ℕ) (s : Secret k) : Body k :=
  Layout.cross (native k) (dimension k) (publicSamples k) (binaryEmbed s)

theorem split_signal (k : ℕ) (x : Sample k) :
    actual k x = applyShift k (genuine k) x.1 + (0,cross k x.1) := by
  unfold actual signal
  rw [Layout.signal_eq]
  simp only [applyShift,genuine,cross,Prod.mk_add_mk,add_zero]

theorem nonneg (k : ℕ) (x : Sample k) (z : Batch k) :
    0 ≤ response k (f k) x z := by
  unfold response reward
  split <;> norm_num

noncomputable def total (k : ℕ) (Z : Finset (Batch k)) (x : Sample k) :=
  ∑ z ∈ Z, response k (f k) x z

theorem sum_bound (k : ℕ) (Z : Finset (Batch k)) {ε : ℝ}
    (hu : ∀ z, expectation (source k) (fun x ↦ response k (f k) x z) ≤ ε) :
    expectation (source k) (total f k Z) ≤ Z.card * ε := by
  unfold expectation total
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [expectation,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := Z)
    (fun z _ ↦ hu z)

theorem menu (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k))
    (Z : ∀ k, Finset (Batch k)) (Q : Polynomial ℕ)
    (hz : ∀ᶠ k in Filter.atTop, (Z k).card ≤ Q.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (expectation (source k) (total f k (Z k)))) := by
  obtain ⟨ε,he,hu⟩ := uniform_affine f hl hf
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he Q)
  filter_upwards [hz] with k hk
  refine (ENNReal.ofReal_le_ofReal (sum_bound f k _ (hu k))).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast hk) _

theorem adaptive (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k))
    (Z : ∀ k, Finset (Batch k)) (Q : Polynomial ℕ)
    (hz : ∀ᶠ k in Filter.atTop, (Z k).card ≤ Q.eval k)
    (pick : ∀ k, Sample k → Batch k) (hp : ∀ k x, pick k x ∈ Z k) :
    negligible (fun k ↦ ENNReal.ofReal (expectation (source k)
      (fun x ↦ response k (f k) x (pick k x)))) := by
  refine negligible_of_le ?_ (menu f hl hf Z Q hz)
  intro k
  apply ENNReal.ofReal_le_ofReal
  apply Span.mono_E
  intro x
  exact Finset.single_le_sum (fun z _ ↦ nonneg f k x z) (hp k x)

/-- The genuine signal succeeds but no member of the list does on this very draw. -/
noncomputable def exclusive (k : ℕ) (Z : Finset (Batch k)) :=
  expectation (source k) (fun x ↦ if total f k Z x = 0 then
    reward k (f k) x (actual k x) else 0)

theorem sandwich (k : ℕ) (Z : Finset (Batch k)) :
    exclusive f k Z ≤ wins k (f k) ∧
    wins k (f k) ≤ exclusive f k Z + expectation (source k) (total f k Z) := by
  rw [diagonal,exclusive,← expectation_add]
  constructor
  · apply Span.mono_E
    intro x
    split
    · exact le_rfl
    unfold reward
    split <;> norm_num
  apply Span.mono_E
  intro x
  by_cases h : total f k Z x = 0
  · simp [h]
  rw [ite_eq_right h, zero_add]
  obtain ⟨z,hz,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine le_trans ?_ (Finset.single_le_sum (fun u _ ↦ nonneg f k x u) hz)
  unfold response reward at hn ⊢
  split at hn
  · rename_i he
    rw [ite_eq_left he]
    split <;> norm_num
  · contradiction

theorem equivalence (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k))
    (Z : ∀ k, Finset (Batch k)) (Q : Polynomial ℕ)
    (hz : ∀ᶠ k in Filter.atTop, (Z k).card ≤ Q.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (wins k (f k))) ↔
      negligible (fun k ↦ ENNReal.ofReal (exclusive f k (Z k))) := by
  constructor
  · exact fun h ↦ negligible_of_le (fun k ↦
      ENNReal.ofReal_le_ofReal (sandwich f k (Z k)).1) h
  · exact fun h ↦ negligible_of_le (fun k ↦
      ENNReal.ofReal_le_ofReal (sandwich f k (Z k)).2)
      (negligible_ofReal_add h (menu f hl hf Z Q hz))

theorem circular_iff_exclusive (hl : Hard dimension)
    (Z : ∀ k, Finset (Batch k)) (Q : Polynomial ℕ)
    (hz : ∀ᶠ k in Filter.atTop, (Z k).card ≤ Q.eval k) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (exclusive F k (Z k))) := by
  rw [circular_iff_oneWay hl]
  exact ⟨fun h B F hf ↦ (equivalence F hl hf Z Q hz).mp (h B F hf),
    fun h B F hf ↦ (equivalence F hl hf Z Q hz).mpr (h B F hf)⟩

open Tangent.Clique Interaction

def tangent (k : ℕ) (y : Secret k) : Batch k :=
  let z := Direct.correction (native k) (publicSamples k) y
  (z.1,-z.2)

theorem mismatch (k : ℕ) (s : Secret k) (S : Groups (dimension k)) :
    applyShift k (tangent k (guessAt s S)) s =
      (0,Direct.signal (native k) (publicSamples k) s S) := by
  rw [Direct.phase]
  simp only [applyShift,tangent,sub_eq_add_neg]

theorem clique_bound (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k))
    (Y : ∀ k, Finset (Secret k)) (Q : Polynomial ℕ)
    (hy : ∀ᶠ k in Filter.atTop, (Y k).card ≤ Q.eval k)
    (S : ∀ k, Sample k → Groups (dimension k))
    (hs : ∀ k x, guessAt x.1 (S k x) ∈ Y k) :
    negligible (fun k ↦ ENNReal.ofReal (expectation (source k)
      (fun x ↦ reward k (f k) x (0, Direct.signal (native k) (publicSamples k) x.1 (S k x))))) := by
  have h := adaptive f hl hf (fun k ↦ (Y k).image (tangent k)) Q
    (hy.mono fun _ hk ↦ Finset.card_image_le.trans hk)
    (fun k x ↦ tangent k (guessAt x.1 (S k x)))
    (fun k x ↦ Finset.mem_image_of_mem _ (hs k x))
  simp only [response,mismatch] at h
  exact h

/-- Probability of a successful affine choice on the part of its law
dominated by B times an independent reference law. -/
noncomputable def overlap (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) :=
  expectation (source k) fun x ↦ ∑ z,
    min Pr[= z | K x].toReal ((B:ℝ) * Pr[= z | μ].toReal) * response k (f k) x z

noncomputable def excess (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) :=
  expectation (source k) fun x ↦ ∑ z,
    max (Pr[= z | K x].toReal - (B:ℝ) * Pr[= z | μ].toReal) 0 * response k (f k) x z

noncomputable def chosen (k : ℕ) (K : Sample k → ProbComp (Batch k)) :=
  expectation (source k) (fun x ↦ expectation (K x) (response k (f k) x))

theorem decompose (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) :
    chosen f k K = overlap f k K μ B + excess f k K μ B := by
  unfold chosen overlap excess
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext x
  rw [← Finset.sum_add_distrib]
  unfold expectation
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← add_mul]
  congr 1
  exact (show ∀ a b : ℝ, a = min a b + max (a-b) 0 by
    intro a b
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring) _ _

theorem overlap_bound (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) {ε : ℝ}
    (hu : ∀ z, expectation (source k) (fun x ↦ response k (f k) x z) ≤ ε) :
    overlap f k K μ B ≤ B * ε := by
  have h : expectation (source k) (fun x ↦ expectation μ (response k (f k) x)) ≤ ε := by
    have he : expectation (source k) (fun x ↦ expectation μ (response k (f k) x)) =
        expectation μ (fun z ↦ expectation (source k) (fun x ↦ response k (f k) x z)) := by
      unfold expectation
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    rw [he,← expectation_const μ ε]
    exact Span.mono_E _ hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B))
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro x
  unfold expectation
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (nonneg f k x z)

theorem excess_iff (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k))
    (K : ∀ k, Sample k → ProbComp (Batch k))
    (μ : ∀ k, ProbComp (Batch k)) (Q : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (chosen f k (K k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (excess f k (K k) (μ k) (Q.eval k))) := by
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [decompose f k (K k) (μ k) (Q.eval k)]
    apply le_add_of_nonneg_left
    unfold overlap expectation
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg
        (le_min ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))
        (nonneg f k x z))
  intro h
  obtain ⟨ε,he,hu⟩ := uniform_affine f hl hf
  have hm : negligible (fun k ↦ ENNReal.ofReal (((Q.eval k : ℕ) : ℝ) * ε k)) := by
    simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact negligible_polynomial_mul he Q
  refine negligible_of_le ?_ (negligible_ofReal_add hm h)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [decompose f k (K k) (μ k) (Q.eval k)]
  exact add_le_add (overlap_bound f k _ _ _ (hu k)) le_rfl

def simulate (k : ℕ) (K : Sample k → ProbComp (Batch k)) : ProbComp (Sample k) := do
  let x ← source k
  let z ← K x
  return (x.1, x.2 + applyShift k z x.1)

def target (k : ℕ) : ProbComp (Sample k) :=
  (fun x ↦ (x.1, x.2 + actual k x)) <$> source k

/-- A joint law suffices. The coupling need not preserve the error tape. -/
theorem exact_law (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (hk : evalDist (simulate k K) = evalDist (target k)) :
    chosen f k K = wins k (f k) := by
  let F : Sample k → ℝ := fun y ↦
    if f k (GSWStoredSecurityView.storeTranscript (native k) y.2) = y.1 then 1 else 0
  have he : expectation (simulate k K) F = expectation (target k) F :=
    expectation_congr_evalDist hk _
  simp only [simulate,target,Span.bind_E,expectation_pure,expectation_map] at he
  rw [diagonal]
  exact he

theorem circular_iff_excess (hl : Hard dimension)
    (K : ∀ k, Sample k → ProbComp (Batch k))
    (hk : ∀ k, evalDist (simulate k (K k)) = evalDist (target k))
    (μ : ∀ k, ProbComp (Batch k)) (Q : Polynomial ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (excess F k (K k) (μ k) (Q.eval k))) := by
  rw [circular_iff_oneWay hl]
  have h (B : Polynomial ℕ) (F : ∀ k, Guess k)
      (hf : ∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) :=
    excess_iff F hl hf K μ Q
  simp_rw [fun F k ↦ exact_law F k (K k) (hk k)] at h
  exact ⟨fun hw B F hf ↦ (h B F hf).mp (hw B F hf),
    fun he B F hf ↦ (h B F hf).mpr (he B F hf)⟩

/-- Adjust the intercept for an arbitrary chosen slope. -/
def fit (k : ℕ) (x : Sample k) (z : Batch k) : Batch k :=
  (z.1, (actual k x).2 - vecMul (binaryEmbed x.1) z.1)

theorem fit_eq (k : ℕ) (x : Sample k) (z : Batch k) :
    applyShift k (fit k x z) x.1 = actual k x := by
  simp [applyShift,fit,actual]

theorem fitted_law (k : ℕ) (Z : Sample k → ProbComp (Batch k)) :
    evalDist (simulate k (fun x ↦ fit k x <$> Z x)) = evalDist (target k) := by
  simp only [simulate,target,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind,fit_eq]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero (Z x) (by simp) _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine

import FormalProof4FHE.LWE.GSWOneCircularTangentJoint

/-! # Removing one shared scalar at a time with a single binary LWE dimension -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path
open Restriction Recycle Prediction

variable {q d h n : ℕ} [NeZero q] (e : Fin h ⊕ Fin (d-h) ≃ Fin d)
  (χ : ProbComp (ZMod q))

theorem padded (A : BatchTranscript (ZMod q) d n → ProbComp Bool) :
    LearningWithErrors.realAdvantage (binary h n χ) (Prefix.padWith e (fun _ ↦ A)) =
      LearningWithErrors.realAdvantage (binary d n χ) A := by
  have hr : evalDist (LearningWithErrors.realExperiment (binary h n χ)
      (Prefix.padWith e (fun _ ↦ A))) =
      evalDist (LearningWithErrors.realExperiment (binary d n χ) A) := by
    rw [Prefix.realWith e χ _ (fun _ _ ↦ rfl)]
    simp only [Pair.instanceDraw, LearningWithErrors.realExperiment,
      LearningWithErrors.distr, binary, embeddedBatchProblem, bind_assoc, pure_bind]
    exact (evalDist_bind_bind_swap _ _ _).symm
  have hu : evalDist (LearningWithErrors.randomExperiment (binary h n χ)
      (Prefix.padWith e (fun _ ↦ A))) =
      evalDist (LearningWithErrors.randomExperiment (binary d n χ) A) := by
    rw [Prefix.uniformWith, LearningWithErrors.randomExperiment,
      show LearningWithErrors.uniformDistr (binary d n χ) =
        ($ᵗ BatchTranscript (ZMod q) d n) from
        AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
    exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  simp only [advantage_eq_boolDistAdvantage, ProbComp.boolDistAdvantage]
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu]

def keep (j : ℕ) (w : Vec q h) : Vec q h :=
  fun i ↦ if i.val < j then 0 else w i

def vector (j : ℕ) (w : Vec q h) := pack e 0 (keep j w)

omit [NeZero q] in
theorem support (j : ℕ) (w : Vec q h) (i : Fin d) (hi : vector e j w i ≠ 0) :
    ∃ u : Fin h, j ≤ u.val ∧ i = e (.inl u) := by
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u with
  | inr v => simp [vector, pack, join] at hi
  | inl v =>
    refine ⟨v, ?_, rfl⟩
    by_contra! hv
    simp [vector, pack, join, keep, hv] at hi

variable (a : ℕ) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

omit [NeZero q] in
theorem stop (j : ℕ) (hj : h ≤ j+1) (w : Vec q h) : outer a (vector e j w) = 0 := by
  funext c
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
  by_cases hx : vector e j w x = 0
  · simp [outer, Half.pair_rank, hx]
  by_cases hy : vector e j w y = 0
  · simp [outer, Half.pair_rank, hy]
  obtain ⟨u,hu,rfl⟩ := support e j w x hx
  obtain ⟨v,hv,rfl⟩ := support e j w y hy
  have : u = v := Fin.ext (by omega)
  subst v
  exact (lt_irrefl _ hxy).elim

def stage (j : ℕ) := Triangle.source a χ d >>= fun X ↦ do
  let w ← $ᵗ Vec q h
  shift a K (vector e j w) X

theorem begin_eq : stage e χ a K 0 = Tangent.stage a e χ K 0 0 := by
  have he (w : Vec q h) : keep 0 w = w := by ext; simp [keep]
  simp [stage, Tangent.stage, vector, he]
  rfl

theorem end_eq (j : ℕ) (hj : h ≤ j+1) :
    evalDist (stage e χ a K j) = evalDist (Triangle.source a χ d >>= K) := by
  refine evalDist_bind_congr' _ fun X ↦ ?_
  simpa only [shift, stop e a j hj, add_zero] using
    SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Vec q h) (by simp) (K X)

noncomputable def gap (r : ℕ) :=
  (adjacent r (stage e χ a K) 0).boolDistAdvantage (adjacent r (stage e χ a K) 1)

theorem comparison (r : ℕ) (hr : h = r+2) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage
      (($ᵗ BatchTranscript (ZMod q) d (d.choose 2)) >>= K) -
      ((r+1 : ℕ) : ℝ) * gap e χ a K r| ≤
      LearningWithErrors.realAdvantage (binary h (d.choose 2) χ) (Tangent.test a e K 0) := by
  rw [gap, ← telescope, begin_eq, ← start]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (end_eq e χ a K _ (by omega))]
  conv_lhs => arg 1; rhs; rw [abs_sub_comm]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

omit [NeZero q] in
theorem update (u : Fin h) (w : Vec q h) (i : Fin d) :
    vector e u.val w i = vector e (u.val+1) w i +
      if i = e (.inl u) then w u else 0 := by
  obtain ⟨v,rfl⟩ := e.surjective i
  cases v with
  | inr v => simp [vector, pack, join]
  | inl v =>
    by_cases he : v = u
    · subst v; simp [vector, pack, join, keep]
    have hv : (v.val < u.val + 1) = (v.val < u.val) := by
      apply propext
      have := Fin.val_ne_of_ne he
      omega
    simp [vector, pack, join, keep, he, hv]

omit [NeZero q] in
theorem star (u : Fin h) (w : Vec q h) (x y : Fin d) (hxy : x < y) :
    let z := vector e (u.val+1) w
    let v := e (.inl u)
    outer a (vector e u.val w) (Triangle.rank x y hxy) -
      outer a z (Triangle.rank x y hxy) =
        2^a * w u * ((if x = v then z y else 0) + (if y = v then z x else 0)) := by
  dsimp only
  simp only [outer, Half.pair_rank, update e u w]
  by_cases hx : x = e (.inl u)
  · have hy : y ≠ e (.inl u) := hx ▸ hxy.ne'
    simp only [hx, hy, ite_true, ite_false]
    ring
  by_cases hy : y = e (.inl u) <;> simp [hx, hy]
  ring

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} (fit : ∀ k, r k + 2 ≤ dimension k) (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  let E := Prefix.splitAt (fit k)
  Joint.test (narrow k) (Prefix.padWith E (fun _ ↦ zeroReduction D k))
    (Tangent.test (cutoff k) E (High.observer Slot.full D k) 0)

noncomputable def cost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (r k + 2) (count k + (dimension k).choose 2) (narrow k)) (challenge fit D k)

noncomputable def residual (k : ℕ) := gap (Prefix.splitAt (fit k)) (narrow k)
  (cutoff k) (High.observer Slot.full D k) (r k)

noncomputable def endpoint (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (r k + 2) ((dimension k).choose 2) (narrow k))
  (Tangent.test (cutoff k) (Prefix.splitAt (fit k)) (High.observer Slot.full D k) 0)

theorem identity (k : ℕ) :
    4 * cost fit D k = (zeroCost D k)^2 + (endpoint fit D k)^2 := by
  unfold cost challenge
  dsimp only
  rw [Joint.exact_cost, padded]
  rfl

theorem circular_iff (hc : negligible (fun k ↦ ENNReal.ofReal (cost fit D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual fit D k)) := by
  have hh := negligible_ofReal_add hc hc
  have h4 : negligible (fun k ↦ ENNReal.ofReal (4 * cost fit D k)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hh hh)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)) := by
    apply Joint.decay
    refine negligible_of_le ?_ h4
    intro k
    rw [identity]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hb : negligible (fun k ↦ ENNReal.ofReal (endpoint fit D k)) := by
    apply Joint.decay
    refine negligible_of_le ?_ h4
    intro k
    rw [identity]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  have he (k : ℕ) : |Core.tableGap Slot.full D k -
      ((r k+1 : ℕ) : ℝ) * residual fit D k| ≤ endpoint fit D k :=
    comparison (Prefix.splitAt (fit k)) (narrow k) (cutoff k)
      (High.observer Slot.full D k) (r k) rfl
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ residual fit D k := abs_nonneg _
    refine (le_mul_of_one_le_left hp (by norm_cast; omega :
      (1 : ℝ) ≤ ((r k+1 : ℕ) : ℝ))).trans ?_
    linarith [(abs_le.mp (he k)).1]
  · intro hr
    have hm : negligible (fun k ↦ ENNReal.ofReal
        (((r k+1 : ℕ) : ℝ) * residual fit D k)) := by
      let P : Polynomial ℕ := 2 * (Polynomial.X+1)^5
      refine negligible_of_le ?_ (negligible_polynomial_mul hr P)
      intro k
      have hp : P.eval k = dimension k := by
        simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
          RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
      rw [hp, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := fit k; omega))
        (by positivity)
    refine negligible_of_le ?_ (negligible_ofReal_add hm hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (he k)).2]

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path

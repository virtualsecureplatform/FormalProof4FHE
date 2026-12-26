import FormalProof4FHE.LWE.GSWOneCircularGridUnit
import FormalProof4FHE.LWE.GSWOneCircularSketchHigh
import FormalProof4FHE.LWE.GSWOneCircularAvoidFamily

/-! # A square grid on the original stored bodies

Each selected block suppresses its internal off-diagonal bodies at every
level. All masks and same-key public rows survive every restriction.
-/
open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyGrid
open GSWSampling Restriction Extrapolate Interaction GSWStoredSecurityView GSWMixedStoredView

variable {q n d l N : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin N → Fin d ⊕ Fin l ≃ Fin n)
local notation "M" => errorCount g n p


def retain (S : Groups N) : Groups M :=
  Finset.univ.filter fun u ↦ ∀ i ∈ S, Avoid.touches (E i) g p u = false

def touched (A : Groups M) : Groups N :=
  Finset.univ.filter fun i ↦ ∃ u ∈ A, Avoid.touches (E i) g p u = true

theorem separate (A : Groups M) (S : Groups N) :
    monomialAt A (retain g p E S) = Sides.avoid (touched g p E A) S := by
  have h : A ⊆ retain g p E S ↔ touched g p E A ⊆ Sᶜ := by
    simp only [Finset.subset_iff, retain, touched, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_compl]
    constructor
    · rintro ha i ⟨u,hu,he⟩ hi
      exact Bool.false_ne_true ((ha hu i hi).symm.trans he)
    · intro ha u hu i hi
      exact Bool.eq_false_iff.mpr fun he ↦ ha ⟨u,hu,he⟩ hi
  simp only [Sides.avoid, monomialAt, h]

variable (D : Observer g n p) (baseline : Sketch.Mask q n (errorCount g n p) → Sketch.Vec q (errorCount g n p))

def part (A : Groups M) : Observer g n p := fun v ↦
  Sketch.partialTest (liftObserver g n p D) baseline A (readView g (maskingView g v))

omit [NeZero q] in
theorem lift_part (A : Groups M) :
    liftObserver g n p (part g p D baseline A) =
      Sketch.partialTest (liftObserver g n p D) baseline A := by
  funext x
  simp only [liftObserver, part, readView_storeTranscript]

theorem stable (S : Groups N) (i : Fin N) (hi : i ∈ S) :
    Avoid.stable (E i) g p (part g p D baseline (retain g p E S)) := by
  intro a X
  rw [lift_part]
  unfold Sketch.partialTest
  have he : Sketch.restrict (retain g p E S) (X.2 + internal (E i) g p a) =
      Sketch.restrict (retain g p E S) X.2 := by
    funext u
    simp [Sketch.restrict, Avoid.safe _ _ _ _ ((Finset.mem_filter.mp u.property).2 i hi) a]
  simp only [he]

def left (S : Groups N) : BatchTranscript (ZMod q) d M → ProbComp Bool :=
  if h : S.Nonempty then reduce (E (S.min' h)) g p (part g p D baseline (retain g p E S))
  else fun _ ↦ pure false

def right (S : Groups N) : BatchTranscript (ZMod q) n M → ProbComp Bool :=
  if S.Nonempty then liftObserver g n p (part g p D baseline (retain g p E S))
  else fun _ ↦ pure false

variable (χ : ProbComp (ZMod q))

noncomputable def profile :=
  Sketch.gap χ (Sketch.signal (n := n) g p) (liftObserver g n p D) baseline

noncomputable def diff {m : ℕ} (K : BatchTranscript (ZMod q) m M → ProbComp Bool) :=
  delta (LearningWithErrors.distr (binary m M χ))
    (LearningWithErrors.uniformDistr (binary m M χ)) K

theorem branch (S : Groups N) (hs : S.Nonempty) :
    diff (n := n) g p χ (left g p E D baseline S) - diff (n := n) g p χ (right g p E D baseline S) =
      profile g p D baseline χ (retain g p E S) := by
  let V := part g p D baseline (retain g p E S)
  have hz : diff (n := n) g p χ (liftObserver g n p V) =
      delta (zero g n p χ) (ideal g n p) V := by
    rw [diff, show LearningWithErrors.uniformDistr (binary n M χ) =
      ($ᵗ BatchTranscript (ZMod q) n M) from
      AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
    simp [delta, score, zero, ideal, monad_norm]
    rfl
  rw [left, dite_eq_left hs, right, ite_eq_left hs, hz, diff, Avoid.simulate _ _ _ _ _
    (stable g p E D baseline S _ (S.min'_mem hs))]
  have hr : evalDist (real g n p χ >>= V) =
      evalDist (Sketch.raw χ (Sketch.signal g p) >>= liftObserver g n p V) := by
    refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p χ) V).trans ?_
    simp only [Sketch.raw, fixedRealView, GSWBinaryRandomization.realView, bind_assoc, pure_bind]
    rw [evalDist_bind_bind_swap]
    rfl
  have hu : evalDist (zero g n p χ >>= V) =
      evalDist (Sketch.raw χ 0 >>= liftObserver g n p V) := by
    simp [zero, Sketch.raw, LearningWithErrors.distr, binary, embeddedBatchProblem,
      liftObserver, monad_norm]
  change delta _ _ V - delta _ _ V = _
  rw [delta, delta, sub_sub_sub_cancel_right, score, score,
    probOutput_congr rfl hr, probOutput_congr rfl hu]
  unfold V
  rw [lift_part]
  rfl


variable (r : ℕ)

def test {α : Type} (T : Groups N → α → ProbComp Bool) :=
  Sides.runLine r fun i ↦
    if h : node 1 r i ≤ N then uniformTest T _ h else fun _ ↦ pure false

local notation "F" => profile g p D baseline χ
local notation "L" => left g p E D baseline
local notation "R" => right g p E D baseline
local notation "δ" => diff (n := n) g p χ

noncomputable def weighted :=
  ∑ A, coeff F A * Sides.multiplier 1 r (touched g p E A)

theorem expansion :
    Sides.line r (fun i ↦ mean (fun S ↦ F (retain g p E S)) (node 1 r i)) =
      weighted g p E D baseline χ r := by
  have he (S : Groups N) : F (retain g p E S) =
      ∑ A, coeff F A * Sides.avoid (touched g p E A) S := by
    rw [Interaction.expand F (retain g p E S)]
    simp only [separate]
  simp_rw [he, Sides.mean_weighted (coeff F) (fun A ↦ Sides.avoid (touched g p E A))]
  exact Sides.line_weighted r (coeff F)
    (fun A i ↦ mean (Sides.avoid (touched g p E A)) (node 1 r i))

theorem identity (hn : r^2 ≤ N) :
    (Sides.factor r : ℝ) * (δ (test r L) - δ (test r R)) =
      weighted g p E D baseline χ r - (-1:ℝ)^r * F Finset.univ := by
  rw [mul_sub, diff, diff, test, test, Sides.line_delta, Sides.line_delta,
    ← expansion, ← Sides.center, ← Sides.line_sub, ← Sides.line_sub]
  refine Sides.line_congr r fun i hi ↦ ?_
  by_cases hc : i = r
  · subst i
    have h : node 1 r r ≤ N := by simp [node_center]
    rw [dite_eq_left h, dite_eq_left h, Sides.uniform_delta, Sides.uniform_delta]
    simp [node_center, mean, layer, left, right, delta, score, retain]
  obtain ⟨hl,hu⟩ := node_range (d := 1) hi hc
  have h : node 1 r i ≤ N := hu.trans (by simpa using hn)
  rw [dite_eq_left h, dite_eq_left h, Sides.uniform_delta, Sides.uniform_delta,
    ite_eq_right hc, sub_zero, mean, mean, mean, ← sub_div, ← Finset.sum_sub_distrib]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Finset.sum_congr rfl fun S hs ↦ ?_
  exact branch g p E D baseline χ S
    (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; exact hl))


noncomputable def tail (h : ℕ) :=
  ∑ A ∈ Finset.univ.filter (fun A : Groups M ↦ h < A.card ∧ r ≤ (touched g p E A).card),
    coeff F A * Sides.multiplier 1 r (touched g p E A)

theorem truncate (hn : r^2 ≤ N) (h : ℕ) :
    |weighted g p E D baseline χ r - tail g p E D baseline χ r h| ≤
      ∑ A ∈ Internal.Shuffle.small M h, |coeff F A| := by
  have hn' : 1*r^2 ≤ N := by simpa using hn
  have he : tail g p E D baseline χ r h =
      ∑ A ∈ Finset.univ \ Internal.Shuffle.small M h,
        coeff F A * Sides.multiplier 1 r (touched g p E A) := by
    rw [tail]
    refine Finset.sum_subset (fun A ha ↦ ?_) (fun A ha hnA ↦ ?_)
    · simp [Internal.Shuffle.small, (Finset.mem_filter.mp ha).2.1]
    · simp [Internal.Shuffle.small] at ha hnA
      rw [Sides.multiplier_zero 1 r hn' _ (hnA ha), mul_zero]
  rw [he, weighted, ← Finset.sum_sdiff (Finset.subset_univ (Internal.Shuffle.small M h)),
    add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
  rw [abs_mul, Sides.kernel_eq 1 r hn']
  exact mul_le_of_le_one_right (abs_nonneg _) (Sides.kernel_unit _ _ _ _)

theorem full :
    advantage g n p χ D = |F Finset.univ| := by
  have he : Sketch.partialTest (liftObserver g n p D) baseline Finset.univ =
      liftObserver g n p D := by
    funext X
    have hx : Sketch.fill Finset.univ (baseline X.1) (Sketch.restrict Finset.univ X.2) =
        X.2 := by ext; simp [Sketch.fill, Sketch.restrict]
    simp [Sketch.partialTest, hx]
  rw [Sketch.raw_advantage, profile, Sketch.gap, he]

theorem bound (hn : r^2 ≤ N) (h : ℕ) :
    |advantage g n p χ D - abs (tail g p E D baseline χ r h)| ≤
      (Sides.factor r : ℝ) * (LearningWithErrors.realAdvantage (binary d M χ) (test r L) +
        LearningWithErrors.realAdvantage (binary n M χ) (test r R)) +
        ∑ A ∈ Internal.Shuffle.small M h, |coeff F A| := by
  have hx : advantage g n p χ D = |(-1:ℝ)^r * F Finset.univ| := by
    rw [full g p D baseline χ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hx]
  refine (abs_abs_sub_abs_le _ _).trans ((abs_sub_le _ (weighted g p E D baseline χ r) _).trans
    (add_le_add ?_ (truncate g p E D baseline χ r hn h)))
  rw [abs_sub_comm, ← identity g p E D baseline χ r hn, abs_mul, Nat.abs_cast,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)


noncomputable def total (h j : ℕ) :=
  ∑ A ∈ Finset.univ.filter (fun A : Groups M ↦ h < A.card ∧ (touched g p E A).card = j),
    coeff F A

theorem grouped (hn : r^2 ≤ N) (h : ℕ) :
    tail g p E D baseline χ r h =
      ∑ j ∈ Finset.Icc r N, total g p E D baseline χ h j * Sides.kernel 1 r N j := by
  have he (A : Groups M) (ha : A ∈ Finset.univ.filter
      (fun A : Groups M ↦ h < A.card ∧ r ≤ (touched g p E A).card)) :
      (touched g p E A).card ∈ Finset.Icc r N :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp ha).2.2, by
      simpa using Finset.card_le_univ (touched g p E A)⟩
  rw [tail, ← Finset.sum_fiberwise_of_maps_to (g := fun A ↦ (touched g p E A).card) he]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [total, Finset.sum_mul]
  have hs : (Finset.univ.filter (fun A : Groups M ↦ h < A.card ∧ r ≤ (touched g p E A).card)).filter
      (fun A ↦ (touched g p E A).card = j) =
      Finset.univ.filter (fun A : Groups M ↦ h < A.card ∧ (touched g p E A).card = j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (Finset.mem_Icc.mp hj).1
    omega
  rw [hs]
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  rw [Sides.kernel_eq 1 r (by simpa using hn), (Finset.mem_filter.mp ha).2.2]

end FormalProof4FHE.LWE.GSWOneCircular.BodyGrid

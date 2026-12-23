import FormalProof4FHE.LWE.GSWOneCircularTangentFamily

/-! # Comparing consecutive scales of a single outer product -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent
open Recycle Restriction

variable {q d m : ℕ} [NeZero q] (a : ℕ) (e : Fin m ⊕ Fin (d-m) ≃ Fin d)
  (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
  (v : Vec q (d-m))

local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def stage (j : ℕ) := Triangle.source a χ d >>= randomized (a+2*j) e K v

omit [NeZero q] in
theorem double (z : Vec q d) : outer (a+2) z = outer a (z+z) := by
  funext i
  simp only [outer, Pi.add_apply, pow_add]
  ring

theorem finish (L : ℕ) (hz : (2:ZMod q)^(a+2*L) = 0) :
    evalDist (stage a e χ K v L) = evalDist (Triangle.source a χ d >>= K) := by
  refine evalDist_bind_congr' _ fun X ↦ ?_
  have he (z : Vec q d) : outer (a+2*L) z = 0 := by ext; simp [outer, hz]
  simpa only [randomized, shift, he, add_zero] using
    SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Vec q m) (by simp) (K X)

theorem start :
    (stage a e χ K v 0).boolDistAdvantage (($ᵗ Raw) >>= K) =
      LearningWithErrors.realAdvantage (binary m (d.choose 2) χ) (test a e K v) := by
  rw [advantage_eq_boolDistAdvantage]
  simp only [stage, mul_zero, add_zero, ProbComp.boolDistAdvantage]
  rw [probOutput_congr rfl (law a e χ K v), probOutput_congr rfl (uniform a e χ K v)]

noncomputable def step (k : ℕ) :=
  (adjacent k (stage a e χ K v) 0).boolDistAdvantage (adjacent k (stage a e χ K v) 1)

theorem comparison (k : ℕ) (hz : (2:ZMod q)^(a+2*(k+1)) = 0) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      ((k+1 : ℕ) : ℝ) * step a e χ K v k| ≤
      LearningWithErrors.realAdvantage (binary m (d.choose 2) χ) (test a e K v) := by
  rw [step, ← telescope, ← start]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (finish a e χ K v _ hz)]
  conv_lhs => arg 1; rhs; rw [abs_sub_comm]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {h : ℕ → ℕ}
  (E : ∀ k, Fin (h k) ⊕ Fin (dimension k - h k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)
  (V : ∀ k, Vec (modulus k) (dimension k - h k))

noncomputable def scaleGap (k : ℕ) :=
  step (cutoff k) (E k) (narrow k) (High.observer Slot.full D k) (V k) k

noncomputable def scaleCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (h k) ((dimension k).choose 2) (narrow k))
    (test (cutoff k) (E k) (High.observer Slot.full D k) (V k))

theorem circular_iff_scale
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (scaleCost E D V k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (scaleGap E D V k)) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  have he (k : ℕ) : |Core.tableGap Slot.full D k -
      ((k+1 : ℕ) : ℝ) * scaleGap E D V k| ≤ scaleCost E D V k :=
    comparison (cutoff k) (E k) (narrow k) (High.observer Slot.full D k)
      (V k) k (High.vanish k)
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ scaleGap E D V k := abs_nonneg _
    refine (le_mul_of_one_le_left hp (by norm_cast; omega :
      (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ))).trans ?_
    linarith [(abs_le.mp (he k)).1]
  · intro hr
    have hm : negligible (fun k ↦ ENNReal.ofReal
        (((k+1 : ℕ) : ℝ) * scaleGap E D V k)) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hr (Polynomial.X + 1))
      intro k
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp
    refine negligible_of_le ?_ (negligible_ofReal_add hm hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (he k)).2]

theorem circular_iff_full
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (scaleCost Slot.full D (fun _ ↦ 0) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (scaleGap Slot.full D (fun _ ↦ 0) k)) :=
  circular_iff_scale Slot.full D _ hz hb

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent

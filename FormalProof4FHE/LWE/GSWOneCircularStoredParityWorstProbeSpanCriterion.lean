import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanExpansion

/-! # A parity criterion at the original LWE dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

abbrev emptyForms : Forms k 0 := fun _ _ _ _ ↦ origin N

theorem absent_upper (hk : 2 ≤ k) (F : ∀ i, Guess i) :
    absent k (F k) (emptyForms k) ≤ (1/2:ℝ)^k + wins k (F k) := by
  apply le_trans _ (add_le_add (Point.sound k hk) le_rfl)
  rw [Correction.Affine.Digits.Feedback.fixed k (Point.orient k) F,absent,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    unfold Point.bad Correction.Affine.Digits.Feedback.center
    by_cases hs : Point.Sound k x
    · rw [ite_eq_left hs]
      by_cases hh : step k (Point.orient k) (F k) (save x.2) x.1 = x.1
      · rw [ite_eq_left hh]
        split <;> norm_num
      have he (j : Fin N) : expansion k (F k) (emptyForms k) (save x.2) j := by
        apply expansion_zero
        · intro a
          rw [Point.pointwise k hk _ x hx hs a,ite_eq_right (fun h ↦ hh h.2)]
          rfl
        rw [dim_eq]
        unfold scale
        positivity
      rw [ite_eq_left he,ite_eq_right hh]
      norm_num
    rw [ite_eq_right hs]
    split_ifs <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

def Expandable :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, Guess i),
    (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) →
    ∃ (T₀ Q : Polynomial ℕ) (A : ∀ i, Forms i (T₀.eval i)),
      (∀ i j l u o, Builds (StoredParity.Circuit.wires i) {fun v ↦ A i v j l u o} (Q.eval i)) ∧
      negligible (fun i ↦ ENNReal.ofReal (absent i (F i) (A i)))

theorem circular_iff_expandable (hl : Hard dimension) : Circular ↔ Expandable := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h P F hf
    let A : ∀ i, Forms i ((0 : Polynomial ℕ).eval i) := fun i _ _ _ _ ↦ origin (dimension i)
    have he (i : ℕ) : absent i (F i) (A i) = absent i (F i) (emptyForms i) := by
      exact congrArg (fun n ↦ absent i (F i) (t := n) (fun _ _ _ _ ↦ origin (dimension i)))
        (Polynomial.eval_zero (x := i))
    refine ⟨0,0,A,?_,?_⟩
    · intro i j l
      have := l.isLt
      have hz : (0 : Polynomial ℕ).eval i = 0 := Polynomial.eval_zero
      omega
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      DiscreteGaussianTail.half_pow_negligible (h P F hf))
    filter_upwards [eventually_ge_atTop 2] with i hi
    rw [he]
    exact ENNReal.ofReal_le_ofReal (absent_upper i hi F)
  intro h P F hf
  obtain ⟨T₀,Q,A,ha,hn⟩ := h P F hf
  have hr := Plain.secure hl (parityCost Q T₀) (fun i ↦ readParity i (A i))
    (fun i ↦ read_build i (A i) Q T₀ rfl (ha i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible (negligible_ofReal_add hr hn))
  filter_upwards [eventually_ge_atTop 2] with i hi
  exact ENNReal.ofReal_le_ofReal ((win_upper i F hi (readParity i (A i))).trans
    (add_le_add le_rfl (add_le_add le_rfl (error_le_absent i _ _))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan

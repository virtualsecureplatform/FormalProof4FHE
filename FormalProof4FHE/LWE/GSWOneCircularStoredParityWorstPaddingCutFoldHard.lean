import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFoldList

/-! # Binary LWE rules out recovery from star labels with arbitrary bounded hints -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



noncomputable def labelRecovery (hk : 3 ≤ k) (r : Slots k)
    (V : Secret k → (NoiseT) → Coefficients k → Edge k → Bool)
    (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e C ↦ flag (∃ a, g a (cutSystem k C s e (V s e C)) = s))

theorem label_fold_bound (hk : 3 ≤ k) (r : Slots k)
    (V : Secret k → (NoiseT) → Coefficients k → Edge k → Bool)
    (g : Fin m → System k → Secret k) :
    labelRecovery k hk r V g ≤ rowMean k hk r (fun s e C ↦
      outputValue k (foldList k g (narrowPrecision k)) (cutSystem k C s e (V s e C))) := by
  unfold labelRecovery rowMean
  apply Span.mono_E
  intro s
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Finset.expect_le_expect
    intro C _
    simp only [flag]
    split
    · rename_i h
      have ht := fold_complete k (by omega) C s (rowNoise k hk r e) (narrowPrecision k)
        (fun j ↦ (trim_norm k hk _).trans (narrow_support_bound k _
          (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (r j)))) _ g h
      simp [outputValue,ht]
    exact ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support he]

theorem narrow_fold_radius :
    ∀ᶠ i in atTop, (4*narrowPrecision i+2)*2 ≤ radixSize i := by
  filter_upwards [separated_eventually (4*(Polynomial.X+1)^4+2)] with i h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one] at h
  rw [mul_comm _ 2]
  exact h.le

theorem star_hint_hard (hl : Hard dimension) (P J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (p : Pivot i) (L : Schedule i)
        (g : Fin (M.eval i) → System i → Secret i),
        lowSchedule i L → scheduleReady i L (P.eval i) →
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        labelRecovery i hk r (fun s e C ↦ starLabels i p L C s e) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := star_secure hl P (foldListCost J M)
  refine ⟨_,negligible_ofReal_add collision_small hε,?_⟩
  filter_upwards [narrow_fold_radius] with i hb
  intro hk r p L g ho hg hf
  refine (label_fold_bound i hk r _ g).trans ?_
  have hu := (abs_le.mp (h i hk r p L _ ho hg (fold_list_gates i (by omega) J M g hf
    (narrowPrecision i)))).2
  unfold starMean at hu
  exact (sub_le_iff_le_add'.mp hu).trans (add_le_add (fold_uniform i hk g _ hb) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

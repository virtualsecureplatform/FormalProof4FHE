import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleMix

/-! # Acceptance at a hidden uniform time and one step later -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

variable (D : ViewObserver k)

/-- The positive part is taken only after averaging over the hidden prefix. -/
noncomputable def decline (t : ℕ) :=
  (𝔼 i : Fin t, afterSteps k D i.val) - (𝔼 i : Fin t, afterSteps k D (i.val+1))

theorem decline_eq (t : ℕ) :
    decline k D t = (Sketch.accept (K >>= D) - afterSteps k D t) / (t:ℝ) := by
  rw [decline,← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_eq_sum_range (fun i ↦ afterSteps k D i - afterSteps k D (i+1)),
    Fintype.card_fin,Finset.sum_range_sub',after_zero]

theorem total_decline (t : ℕ) :
    (t:ℝ) * decline k D t = Sketch.accept (K >>= D) - afterSteps k D t := by
  by_cases ht : t = 0
  · simp [ht,after_zero]
  rw [decline_eq,mul_div_cancel₀ _ (by positivity)]

theorem positive_gap (hk : 7 ≤ k) (t L : ℕ) (hl : 0 < L)
    (ht : 16 * nSq * L^2 ≤ t) {ε : ℝ}
    (h : ∀ A, (∀ a ∈ A, Admissible k a) → ∀ z, |part k D 0 A z| ≤ ε) :
    Leakage.gap k Q (readout k D) ≤ (t:ℝ) * decline k D t +
      ((nSq:ℝ) * (4 / (L:ℝ)) + ((N+1:ℕ):ℝ)*ε) := by
  rw [key_law,total_decline]
  linarith only [(abs_le.mp (mix k D hk t L hl ht h)).2]

theorem absolute_gap (hk : 7 ≤ k) (t L : ℕ) (hl : 0 < L)
    (ht : 16 * nSq * L^2 ≤ t) {ε : ℝ}
    (h : ∀ A, (∀ a ∈ A, Admissible k a) → ∀ z, |part k D 0 A z| ≤ ε) :
    |Leakage.gap k Q (readout k D)| ≤ (t:ℝ) * |decline k D t| +
      ((nSq:ℝ) * (4 / (L:ℝ)) + ((N+1:ℕ):ℝ)*ε) := by
  rw [key_law,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),← abs_mul,total_decline]
  exact (abs_sub_le _ (afterSteps k D t) _).trans (add_le_add le_rfl (mix k D hk t L hl ht h))

theorem decline_bound {ε : ℝ} (h : ∀ z, |test k D z| ≤ ε) (t : ℕ) :
    |decline k D t| ≤ ε + ε := by
  by_cases ht : t = 0
  · subst t
    rw [decline_eq]
    have hn := (abs_nonneg _).trans (h 0)
    simp [add_nonneg hn hn]
  let : NeZero t := ⟨ht⟩
  rw [decline,← sub_sub_sub_cancel_right _ _ (Sketch.accept (U >>= D))]
  have hu (f : Fin t → ℕ) :
      |(𝔼 i, afterSteps k D (f i)) - Sketch.accept (U >>= D)| ≤ ε := by
    rw [← Finset.expect_const (s := Finset.univ (α := Fin t)) Finset.univ_nonempty
      (Sketch.accept (U >>= D)),← Finset.expect_sub_distrib]
    apply (Finset.abs_expect_le _ _).trans
    refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
    rw [after_eq]
    exact heat_bound _ _ h _ _
  exact (abs_sub _ _).trans (add_le_add (hu _) (hu _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle

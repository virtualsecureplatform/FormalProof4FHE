import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutEquivalence

/-! # Eliminating input-dependent hints by checking every answer -/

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



/-- Each planted input can use a different hint, even at the same mask. -/
def hintedDecodes (g : Fin m → System k → Secret k) (b : ℕ) (A : Coefficients k) :=
  ∀ (s : Secret k) (e : NoiseT), (∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b) →
    ∃ a, g a (equations k A s e) = s

noncomputable def hintedMass (g : Fin m → System k → Secret k) (b : ℕ) :=
  𝔼 A, flag (hintedDecodes k g b A)

noncomputable def checkHints (g : Fin m → System k → Secret k) (b : ℕ) (X : System k) :=
  decide (∃ a, accepts k (g a) b X = true)

noncomputable def hintCost (J M : Polynomial ℕ) := M * (testCost J + 1)

theorem check_hints_gates (hk : 1 ≤ k) (J M : Polynomial ℕ)
    (g : Fin (M.eval k) → System k → Secret k)
    (hg : ∀ a o, Builds (systemWires k) {fun X ↦ g a X o} (J.eval k)) (b : ℕ) :
    Builds (systemWires k) {checkHints k g b} ((hintCost J M).eval k) := by
  have h (a) : Builds (systemWires k) {fun X ↦ decide (accepts k (g a) b X = true)}
      ((testCost J).eval k) := by
    simpa using accepts_gates k hk _ J (hg a) b
  have ht := table_or (fun a X ↦ accepts k (g a) b X = true) h
  rw [Fintype.card_fin] at ht
  simp only [hintCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  refine ht.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ?_))
  apply Set.mem_singleton_iff.mpr
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [checkHints,decide_eq_true_eq]

theorem check_hints_sound (g : Fin m → System k → Secret k) (b : ℕ) :
    soundTest k (checkHints k g b) b := by
  intro X h
  obtain ⟨a,ha⟩ := of_decide_eq_true h
  exact accepts_sound k (g a) b X ha

theorem check_hints_exact (g : Fin m → System k → Secret k) (b : ℕ) (A : Coefficients k)
    (hd : hintedDecodes k g b A) : exactAtMask k (checkHints k g b) b A := by
  intro X hx
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun h ↦ decide_eq_true (check_hints_sound k g b X h)
  intro h
  obtain ⟨s,hs⟩ := exhaustive_sound k b X h
  have hr : equations k A s (fun j ↦ residual k s (productBit k s j) (X j)) = X := by
    funext j
    apply Prod.ext
    · exact (hx j).symm
    simp only [equations,residual,hx,add_sub_cancel]
  obtain ⟨a,ha⟩ := hd s (fun j ↦ residual k s (productBit k s j) (X j)) hs
  rw [hr] at ha
  exact decide_eq_true ⟨a,decide_eq_true (show consistent k (g a X) X b by rw [ha]; exact hs)⟩

theorem check_hints_bound (g : Fin m → System k → Secret k) (b : ℕ) :
    hintedMass k g b ≤ 1 - maskLoss k (checkHints k g b) b := by
  unfold hintedMass maskLoss
  conv_rhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ)]
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro A _
  unfold flag
  by_cases h : hintedDecodes k g b A
  · simp [h,check_hints_exact k g b A h]
  simp only [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

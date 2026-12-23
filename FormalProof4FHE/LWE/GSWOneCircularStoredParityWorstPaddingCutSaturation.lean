import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCases

/-! # Saturation in at most one round per case -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n : ℕ} {F : System k → Bool} (C : CutCases k F n)

theorem removed_closed (d : ℕ) (X : System k)
    (hs : removedCases k C (d+1) X ⊆ removedCases k C d X)
    {i : Fin n} (h : Excluded k C X i) : i ∈ removedCases k C d X := by
  induction h with
  | seed he =>
    clear hs
    induction d with
    | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    | succ d ih => exact removed_mono k C d X ih
  | branch ht _ _ ih₁ ih₂ =>
    exact hs ((removed_step k C d X _).mpr ⟨_,_,ht,ih₁,ih₂⟩)

theorem exclusion_growth (d : ℕ) (X : System k) {i : Fin n} (h : Excluded k C X i)
    (hm : i ∉ removedCases k C d X) : d < (removedCases k C (d+1) X).card := by
  have hs : removedCases k C d X ⊂ removedCases k C (d+1) X :=
    ⟨removed_mono k C d X,fun he ↦ hm (removed_closed k C d X he h)⟩
  have hc := Finset.card_lt_card hs
  induction d with
  | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  | succ d ih =>
    have hn : i ∉ removedCases k C d X := fun he ↦ hm (removed_mono k C d X he)
    have ht : removedCases k C d X ⊂ removedCases k C (d+1) X :=
      ⟨removed_mono k C d X,fun he ↦ hn (removed_closed k C d X he h)⟩
    exact Nat.lt_of_le_of_lt (ih hn ht (Finset.card_lt_card ht)) hc

theorem saturated_cases (X : System k) (i : Fin n) :
    caseRound k C n i X = true ↔ Excluded k C X i := by
  constructor
  · suffices ∀ d, ∀ j ∈ removedCases k C d X, Excluded k C X j from
      fun h ↦ this n i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    intro d
    induction d with
    | zero => exact fun _ h ↦ .seed (Finset.mem_filter.mp h).2
    | succ d ih =>
      intro j hj
      obtain ⟨a,b,ht,ha,hb⟩ := (removed_step k C d X j).mp hj
      exact .branch ht (ih a ha) (ih b hb)
  intro h
  by_contra hn
  have hm : i ∉ removedCases k C n X := fun he ↦ hn (Finset.mem_filter.mp he).2
  have hu := (exclusion_growth k C n X h hm).trans_le (Finset.card_le_univ _)
  simp at hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

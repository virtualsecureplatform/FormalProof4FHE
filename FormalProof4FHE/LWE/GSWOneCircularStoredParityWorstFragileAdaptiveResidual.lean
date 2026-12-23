import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileAdaptiveTail

/-! # Two-sided concentration for adaptively selected hidden positions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)

local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost sum_expect)

local notation "D" => depth k
variable (E : LayoutAt depth k) (a : Secret k)



structure Probe where
  layout : LayoutAt depth k
  center : Secret k
  selector : Selection k

variable {m : ℕ} (p : Fin (m+1) → Probe k)

def detects (s : Secret k) (X : Batch k) : Prop :=
  ∃ i, atypical k (p i).layout (p i).center (p i).selector s X

theorem largest_probe : ∃ i, mass k (detects k p) ≤ ((m:ℝ)+1) *
    mass k (atypical k (p i).layout (p i).center (p i).selector) := by
  let r i := mass k (atypical k (p i).layout (p i).center (p i).selector)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨i,le_trans (b := ∑ j, r j) ?_ ?_⟩
  · unfold r
    apply union_bound
    exact fun _ _ _ h ↦ h
  refine (Finset.sum_le_sum fun j hj ↦ hi j hj).trans ?_
  simp [r]

noncomputable def adaptiveResidual :=
  mass k (fun s X ↦ f (save X) = s ∧ ¬ detects k p (f (save X)) X)

theorem adaptive_bounds :
    adaptiveResidual k f p ≤ wins k f ∧
    wins k f ≤ adaptiveResidual k f p + mass k (detects k p) := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    adaptiveResidual,mass,mass,← Finset.expect_add_distrib]
  constructor <;> apply Finset.expect_le_expect <;> intro s _ <;>
    rw [score,chance,← RandomCheck.indicator,expectation_map]
  · apply Span.mono_E
    intro X
    by_cases h : f (save X) = s <;> simp [h]
    split <;> norm_num
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases h : f (save X) = s <;> by_cases ht : detects k p s X <;> simp [h,ht]


variable (H B : Polynomial ℕ) (P : ∀ j, Fin (H.eval j + 1) → Probe j)
    (hp : ∀ j i, selectionCost j (P j i).selector (B.eval j))

include hp in
theorem detects_secure (hl : Hard depth) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (detects j (P j)))) := by
  choose i hi using fun j ↦ largest_probe j (P j)
  refine negligible_of_le ?_ (scaled (H+1) (adaptive_secure hl B
    (fun j ↦ (P j (i j)).selector) (fun j ↦ hp j (i j))
    (fun j ↦ (P j (i j)).layout) (fun j ↦ (P j (i j)).center)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one] using hi j

include hp in
theorem circular_iff_adaptive (hl : Hard depth) :
    Circular ↔ ∀ (C : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (C.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (adaptiveResidual j (F j) (P j))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw C F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (adaptive_bounds j _ (P j)).1) (hw C F hf)
  intro hh C F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (adaptive_bounds j _ (P j)).2)
    (negligible_ofReal_add (hh C F hf) (detects_secure H B P hp hl))


theorem failure_adaptive (hl : Hard depth) (hf : ¬ Circular) :
    ∃ (C : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (C.eval j)) ∧
      ∀ (L B : Polynomial ℕ) (P : ∀ j, Fin (L.eval j + 1) → Probe j),
        (∀ j i, selectionCost j (P j i).selector (B.eval j)) →
        ¬ negligible (fun j ↦ ENNReal.ofReal (adaptiveResidual j (F j) (P j))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl),
    OneWay] at hf
  push Not at hf
  obtain ⟨C,F,hc,hn⟩ := hf
  refine ⟨C,F,hc,?_⟩
  intro L B P hp hh
  exact hn (negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (adaptive_bounds j _ (P j)).2)
    (negligible_ofReal_add hh (detects_secure L B P hp hl)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile

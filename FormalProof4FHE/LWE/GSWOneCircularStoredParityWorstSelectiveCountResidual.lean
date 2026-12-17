import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileCorrelation
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRefill

/-! # Original successes fragile under independent mask replacements -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical



open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWMixedStoredView
local notation "read" => unpack (native k) (publicSamples k)



open Fragile (freshJoint)
open Correction.Affine.Rigidity.Public (swap)

abbrev Allowed (j : ℕ) := {S : Finset (Fin (dimension j)) // scale j ^ 4 + S.card ≤ dimension j}
abbrev Draw (j : ℕ) := Allowed j × Keep j × Table j

theorem allowed_nonempty : Nonempty (Draw k) := by
  have h : scale k ^ 4 + (∅ : Finset (Fin N)).card ≤ N := by
    have hh := Nat.pow_le_pow_right (show 0 < scale k by unfold scale; positivity)
      (by decide : 4 ≤ 5)
    rw [Finset.card_empty]
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    omega
  have hn : 0 < N := by
    have hh : 0 < scale k ^ 4 := by unfold scale; positivity
    omega
  exact ⟨⟨∅,h⟩,fun _ _ ↦ ⟨0,hn⟩,0⟩

noncomputable def redraw (t : Draw k) :=
  refill k (incident k t.1.val) t.2.1 t.2.2

theorem worst_draw :
    ∃ t : Draw k, ∀ u, wins k (f ∘ redraw k u) ≤ wins k (f ∘ redraw k t) := by
  let _ := allowed_nonempty k
  obtain ⟨t,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun u ↦ wins k (f ∘ redraw k u)) Finset.univ_nonempty
  exact ⟨t,fun u ↦ h u (Finset.mem_univ _)⟩

variable (μ : ProbComp (Draw k)) (m : ℕ)

noncomputable def repeats (v : View k) :=
  expectation μ fun t ↦ if f (redraw k t v) = f v then (1:ℝ) else 0

noncomputable def fragileWins :=
  expectation (freshJoint k) fun x ↦
    if f (save x.2) = x.1 ∧ (m:ℝ) * repeats k f μ (save x.2) < 1 then (1:ℝ) else 0

theorem wins_joint :
    wins k f = expectation (freshJoint k) fun x ↦ if f (save x.2) = x.1 then (1:ℝ) else 0 := by
  rw [mean_score]
  simp only [freshJoint,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [score,chance,← RandomCheck.indicator,expectation_map]

theorem fragile_bounds :
    fragileWins k f μ m ≤ wins k f ∧ wins k f ≤ fragileWins k f μ m +
      (m:ℝ) * expectation μ (fun t ↦ wins k (f ∘ redraw k t)) := by
  simp only [wins_joint,fragileWins]
  constructor
  · apply Span.mono_E
    intro x
    split_ifs <;> grind
  rw [swap μ,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  have hn : 0 ≤ (m:ℝ) * expectation μ (fun t ↦
      if f (redraw k t (save x.2)) = x.1 then (1:ℝ) else 0) :=
    mul_nonneg (by positivity) (nonneg_mean μ (fun _ ↦ by split <;> norm_num))
  by_cases h : f (save x.2) = x.1
  · simp only [Function.comp_apply,h,repeats,true_and,ite_true]
    split
    · exact le_add_of_nonneg_right hn
    next ht => rw [zero_add]; exact le_of_not_gt ht
  simpa only [Function.comp_apply,h,false_and,ite_false,zero_add] using hn

variable (P : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (ν : ∀ j, ProbComp (Draw j))

include hf in
theorem redraw_secure (hl : Hard size) :
    negligible (fun j ↦ ENNReal.ofReal (expectation (ν j) fun t ↦ wins j (F j ∘ redraw j t))) := by
  choose t ht using fun j ↦ worst_draw j (F j)
  refine negligible_of_le ?_ (refill_secure (fun j ↦ (t j).1.val) (fun j ↦ (t j).2.1)
    P F hf (Filter.Eventually.of_forall fun j ↦ (t j).1.property) hl (fun j ↦ (t j).2.2))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← expectation_const (ν j) (wins j _)]
  exact Span.mono_E _ (ht j)

theorem circular_iff_redraw (hl : Hard size) (Q : Polynomial ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, Guess j), (∀ j, Fits j (G j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (fragileWins j (G j) (ν j) (Q.eval j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h B G hg
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (fragile_bounds j _ _ _).1) (h B G hg)
  intro h B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (fragile_bounds j (G j) (ν j) (Q.eval j)).2)
    (negligible_ofReal_add (h B G hg) (scaled Q (redraw_secure B G hg ν hl)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

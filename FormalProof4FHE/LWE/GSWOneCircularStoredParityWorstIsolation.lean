import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstConcentration

/-! # Removing projections with dispersed nearby responses from genuine recovery -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Correction.Affine.Rigidity.Public.Rows (Coords)


variable {I : Type} [Fintype I] (k : ℕ)
    (D : I → Columns k → Batch k) (f : Guess k)


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def rich (q : ℕ) (C : Columns k) : Prop :=
  ∃ s, spread k D f C s ∧ 1 ≤ (q:ℝ) * s

noncomputable def richTest (q : ℕ) (C : Columns k) : ProbComp Bool :=
  pure (decide (rich k D f q C))

theorem rich_eq (q : ℕ) (P : ProbComp (Columns k)) :
    Pr[= true | P >>= richTest k D f q].toReal =
    expectation P (fun C ↦ if rich k D f q C then (1:ℝ) else 0) := by
  rw [PartialSearch.event]
  apply congrArg (expectation P)
  funext C
  by_cases h : rich k D f q C <;> simp [richTest,h]

theorem rich_witness (q : ℕ) (C : Columns k) :
    ∃ s, spread k D f C s ∧ (if rich k D f q C then (1:ℝ) else 0) ≤ (q:ℝ)*s := by
  split
  next h => exact h
  refine ⟨0,⟨le_rfl,∅,by simp,?_⟩,by simp⟩
  exact fun _ ↦ Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num

noncomputable def isolatedSuccess (q : ℕ) :=
  expectation ($ᵗ HSeed k) fun H ↦
    expectation (real (native k) (dimension k) (publicSamples k) (fresh k)) fun v ↦
      if Solves k (matrix k H v) (candidate k v (f v)) ∧ ¬ rich k D f q (matrix k H v)
      then (1:ℝ) else 0

theorem isolate (q : ℕ) :
    jointSuccess k f ≤ isolatedSuccess k D f q +
      Pr[= true | projected k >>= richTest k D f q].toReal := by
  rw [rich_eq]
  simp only [isolatedSuccess,jointSuccess,projected,Span.bind_E,expectation_pure]
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  rw [← expectation_add]
  apply Span.mono_E
  intro v
  by_cases h : rich k D f q (matrix k H v) <;> simp [h]
  split <;> norm_num

variable {J : ℕ → Type} [∀ j, Fintype (J j)] [∀ j, Nonempty (J j)]

theorem rich_negligible (hs : UniformSIS) (A B Q : Polynomial ℕ)
    (G : ∀ j, J j → Columns j → Batch j) (F : ∀ j, Guess j)
    (hd : ∀ j i, BatchSize (matrixWires j) (width j) (G j i) (A.eval j))
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      (Pr[= true | projected j >>= richTest j (G j) (F j) (Q.eval j)].toReal)) := by
  choose s hs' hb using fun j C ↦ rich_witness j (G j) (F j) (Q.eval j) C
  have hu := Correction.Affine.Rigidity.Public.Rows.Projection.uniform
    (fun j ↦ richTest j (G j) (F j) (Q.eval j))
  refine negligible_of_le ?_ (negligible_ofReal_add hu
    (scaled Q (spread_negligible hs A B G F hd hf s hs')))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold ProbComp.boolDistAdvantage
  refine (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl ?_)
  rw [rich_eq,← expectation_const_mul]
  exact Span.mono_E _ (hb j)


/-- The family of drafts may depend on the recovery circuit. -/
theorem circular_of_isolated (hl : Hard depth)
    (h : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∃ (A Q : Polynomial ℕ) (G : ∀ j, J j → Columns j → Batch j),
        (∀ j i, BatchSize (matrixWires j) (width j) (G j i) (A.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (isolatedSuccess j (G j) (F j) (Q.eval j)))) :
    Circular := by
  apply (circular_iff_joint
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)).mpr
  intro B F hf
  obtain ⟨A,Q,G,hd,hi⟩ := h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add hi
    (rich_negligible (uniformSIS_of_binary hl) A B Q G F hd hf))
  exact fun j ↦ ENNReal.ofReal_le_ofReal (isolate j _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

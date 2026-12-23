import FormalProof4FHE.LWE.GSWOneCircularMaskCellDimension
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualGates

/-! # Uniform SIS at the projected parameters from binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret Body)
open scoped Classical


open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash


open Correction.Affine.Rigidity.Public.Rows (rows index Coords witness)




theorem extendSamples {q n m l w a : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
    (h : l ≤ m) (f : BatchTranscript (ZMod q) n l → Bool)
    (hf : Builds (batch q n l w) {f} a) :
    ∃ g : BatchTranscript (ZMod q) n m → Bool, Builds (batch q n m w) {g} a ∧
      LearningWithErrors.realAdvantage (binary n l χ) (fun x ↦ pure (f x)) =
      LearningWithErrors.realAdvantage (binary n m χ) (fun x ↦ pure (g x)) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hr
  subst m
  let p := retainBatchSuffix (R := ZMod q) (n := n) (discarded := r) (retained := l)
  refine ⟨f ∘ p,?_,sampleRestriction_advantage_eq n r l ($ᵗ (Fin n → Bool))
    binaryEmbed χ (by simp) (fun x ↦ pure (f x))⟩
  have hb : Builds (batch q n (r+l) w) (pull p (batch q n l w)) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨i,j,u⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.natAdd r j,u),by cases i <;> rfl⟩
  have ht := hf.subst p
  unfold pull at ht
  rw [Set.image_singleton] at ht
  simpa only [zero_add] using hb.series ht

theorem compiled_test (k : ℕ) (B : Polynomial ℕ) (T : Columns k → Solution k)
    (ht : ∀ i, Has (matrixWires k) (width k) (fun c ↦ T c i) (B.eval k)) :
    ∃ g : Input depth k → Bool, Builds (inputs depth k) {g} ((dualPoly B).eval k) ∧
      LearningWithErrors.realAdvantage (Dual.problem k)
        (Dual.test k (fun c ↦ pure (T c))) = cost depth k g := by
  rw [dual_eq]
  exact extendSamples (narrow k) (samples_fit k) (dualBit k T)
    ((dual_gates k T ht).budget (dual_poly k B))

theorem uniformSIS_of_binary (hl : Hard depth) : UniformSIS := by
  rintro S ⟨B,T,hs,ht⟩
  choose g hg he using fun k ↦ compiled_test k B (T k) (ht k)
  apply Dual.secure
  simp_rw [hs,he]
  exact hl (dualPoly B) g hg

theorem depth_le (k : ℕ) : depth k ≤ dimension k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  rw [hn]
  exact (Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k)
    (by decide : 2 ≤ 5)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem circular_of_binary_retention (hl : Hard depth) (hr : Retention) : Circular :=
  circular_of_retention (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    depth_le hl) (uniformSIS_of_binary hl) hr

theorem repaired_negligible (hl : Hard depth) (A B : Polynomial ℕ)
    (D : ∀ j, Columns j → Batch j) (F : ∀ j, Guess j)
    (hd : ∀ j, BatchSize (matrixWires j) (width j) (D j) (A.eval j))
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      (accepted j (F j) (completeView j (deterministicDraft j (D j))))) := by
  let P := fun j ↦ deterministicDraft j (D j)
  let S := fun j ↦ solveUniform j (F j) (completeView j (P j))
  have hs : MatrixCircuit S :=
    ⟨solverPoly A B,fun j ↦ answerOn j (D j) (F j),fun j ↦ solve_eq j _ _,
      fun j ↦ answer_gates j A B _ _ (hd j) (hf j)⟩
  simp_rw [accounting]
  exact negligible_ofReal_add (uniformSIS_of_binary hl S hs) (loss_negligible F P)

/-- The additive slack permits a trivial zero draft when genuine acceptance
is already negligible. Retention itself still requires a proof. -/
theorem retention_of_circular (hl : Hard dimension) (hc : Circular) : Retention := by
  intro B F hf
  have hn := (circular_iff_joint hl).mp hc B F hf
  refine ⟨0,0,fun _ _ ↦ 0,fun j ↦ jointSuccess j (F j),?_,hn,?_⟩
  · intro j
    rw [Polynomial.eval_zero]
    constructor
    · intro i l
      exact constant 0
    intro l
    exact constant 0
  filter_upwards with j
  simp

theorem circular_iff_retention (hl : Hard depth) : Circular ↔ Retention :=
  ⟨retention_of_circular
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl),
    circular_of_binary_retention hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

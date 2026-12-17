import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness

/-! # Compiling SIS solvers with reconstructed masks and body observations -/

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


open Correction.Affine.Rigidity.Public.Rows (rows index Coords witness Mask)





variable (k : ℕ)
local notation "W" => width k
local notation "M" => count k
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)

abbrev JointSolver (j : ℕ) := Columns j × Batch j → Solution j

def jointWires : Signals (Columns k × Batch k) :=
  pull Prod.fst (matrixWires k) ∪ pull Prod.snd (batch (modulus k) N M W)

def JointFits (F : JointSolver k) (a : ℕ) : Prop :=
  ∀ i, Has (jointWires k) W (fun x ↦ F x i) a

def supply (X : Batch k) (C : Columns k) :=
  (C,Lift.rebuild k (Lift.sections k) C X)

theorem supply_gates (X : Batch k) :
    Builds (matrixWires k) (pull (supply k X) (jointWires k)) ((repairPoly 0).eval k) := by
  have hf : BatchSize (matrixWires k) W (fun _ ↦ X) ((0 : Polynomial ℕ).eval k) := by
    rw [Polynomial.eval_zero]
    exact ⟨fun _ _ ↦ constant _,fun _ ↦ constant _⟩
  have hr := (bundle (rebuild_gates k _ hf)).budget (repair_eval k 0)
  unfold jointWires pull
  rw [Set.image_union,Set.image_image,Set.image_image]
  refine (Builds.parallel (.wires ?_) hr).budget (by simp)
  rintro _ ⟨g,hg,rfl⟩
  exact hg

theorem fixed_gates (B : Polynomial ℕ) (F : JointSolver k) (X : Batch k)
    (hf : JointFits k F (B.eval k)) (i : Coords k) :
    Has (matrixWires k) W (fun C ↦ F (supply k X C) i) ((repairPoly 0+B).eval k) := by
  have ht := (hf i).subst (supply k X)
  unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at ht
  rw [← Set.range_comp] at ht
  rw [Polynomial.eval_add]
  exact (supply_gates k X).series ht

def randomSolve (F : JointSolver k) (C : Columns k) : ProbComp (Solution k) := do
  let X ← $ᵗ Batch k
  return F (supply k X C)

def fixedSolve (F : JointSolver k) (X : Batch k) (C : Columns k) : ProbComp (Solution k) :=
  pure (F (supply k X C))

theorem fix_draft (F : JointSolver k) :
    ∃ X, successOn k (randomSolve k F) ($ᵗ Columns k) ≤
      successOn k (fixedSolve k F X) ($ᵗ Columns k) := by
  let v := fun X ↦ successOn k (fixedSolve k F X) ($ᵗ Columns k)
  obtain ⟨X,_,hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨X,le_trans ?_ (b := expectation ($ᵗ Batch k) v) ?_⟩
  · unfold v successOn
    rw [PartialSearch.event]
    simp only [checkSolution,randomSolve,map_bind,fixedSolve,PartialSearch.event]
    rw [Correction.Affine.Rigidity.Public.swap]
  change expectation _ v ≤ v X
  conv_rhs => rw [← expectation_const ($ᵗ Batch k) (v X)]
  exact Span.mono_E _ (fun Y ↦ hx Y (Finset.mem_univ _))

theorem random_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, JointSolver j) (hf : ∀ j, JointFits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (successOn j (randomSolve j (F j)) ($ᵗ Columns j))) := by
  choose X hx using fun j ↦ fix_draft j (F j)
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hx j))
    (uniformSIS_of_binary hl _ ?_)
  exact ⟨repairPoly 0+B,fun j C ↦ F j (supply j (X j) C),fun _ ↦ rfl,
    fun j ↦ fixed_gates j B (F j) (X j) (hf j)⟩

abbrev Reader (j : ℕ) := Columns j → Mask j → Lift.Extra j → Solution j

def consult (P : Lift.Probe k) (A : Reader k) : JointSolver k :=
  fun x ↦ A x.1 x.2.1 (P (seedOf k x.1) x.2.2)

def asAlgorithm (A : Reader k) : Lift.Algorithm k :=
  fun C U z ↦ pure (A C U z)

theorem solve_consult (P : Lift.Probe k) (A : Reader k) :
    Lift.solve k (Lift.sections k) P (asAlgorithm k A) =
      randomSolve k (consult k P A) := rfl

theorem observed_secure (hl : Hard depth) (B : Polynomial ℕ)
    (P : ∀ j, Lift.Probe j) (A : ∀ j, Reader j)
    (ha : ∀ j, JointFits j (consult j (P j) (A j)) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (Lift.success j (P j) (asAlgorithm j (A j)))) := by
  apply Lift.concrete_transfer P (fun j ↦ asAlgorithm j (A j))
  simp_rw [solve_consult]
  exact random_secure hl B (fun j ↦ consult j (P j) (A j)) ha

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

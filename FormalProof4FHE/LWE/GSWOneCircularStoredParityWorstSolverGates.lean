import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPivot
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstRepairGates

/-! # From polynomial draft circuits to a matrix-only SIS circuit -/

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


variable (k : ℕ) (A B : Polynomial ℕ) (F : Columns k → Batch k) (f : Guess k)
local notation "W" => width k
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)

def answerOn (C : Columns k) : Solution k :=
  candidate k (finish k C (F C)) (f (finish k C (F C)))

noncomputable def solverPoly :=
  let w := (Polynomial.X+1)^2
  let a := repairPoly A
  let b := a+B
  let u := w*(4*w+2)
  let v := w*(2*u)
  w*(b+0+1) + (a + (size*(w*(b+a+1)+u)+v) + u)

set_option maxHeartbeats 1000000 in
theorem answer_gates (hf : BatchSize (matrixWires k) W F (A.eval k))
    (hg : Fits k f (B.eval k)) (i : Coords k) :
    Has (matrixWires k) W (fun C ↦ answerOn k F f C i) ((solverPoly A B).eval k) := by
  let g := fun C ↦ finish k C (F C)
  let s := fun C ↦ f (g C)
  let a := (repairPoly A).eval k
  let b := (repairPoly A+B).eval k
  have he : (solverPoly A B).eval k =
      W*(b+0+1) + (a + (N*(W*(b+a+1)+adder W)+scaleCost W) + adder W) := by
    simp only [b,solverPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,size_eq]
    rfl
  rw [he]
  have hs (j) : Builds (matrixWires k) {fun C ↦ s C j} b := recovered_gates k A B F hf f hg j
  rcases i with _|i|j
  · exact (constant (-1 : R)).budget (Nat.zero_le _)
  · change Has _ _ (fun C ↦ if s C i then (1:R) else 0) _
    exact (IntervalCover.Circuit.Gates.Validation.select (w := W) (hs i) (constant (1:R))).budget (Nat.le_add_right _ _)
  have hx : BatchSize (matrixWires k) W (fun C ↦ raw k (g C)) a := by
    have ht := (finish_gates k F hf).budget (repair_eval k A)
    unfold StoredParity.Circuit.wires stored pull at ht
    rw [Set.image_image] at ht
    constructor
    · intro l m
      refine (ht.series (Builds.wires ?_)).budget (Nat.le_refl a)
      rintro _ ⟨u,rfl⟩
      exact ⟨bit (some l,m,u),⟨(some l,m,u),rfl⟩,rfl⟩
    intro m
    refine (ht.series (Builds.wires ?_)).budget (Nat.le_refl a)
    rintro _ ⟨u,rfl⟩
    exact ⟨bit (none,m,u),⟨(none,m,u),rfl⟩,rfl⟩
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hv (l : Fin N) : Has (matrixWires k) W (fun C ↦
      binaryEmbed (s C) l * (raw k (g C)).1 l (index k j)) (W*(b+a+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    exact IntervalCover.Circuit.Gates.Validation.select (hs l) (hx.mask l _)
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  change Has _ _ (fun C ↦ (raw k (g C)).2 (index k j) -
    (binaryEmbed (s C) ᵥ* (raw k (g C)).1) (index k j)) _
  simp only [sub_eq_add_neg]
  exact (plus hq (hx.body _) (negate hq ht)).budget (Nat.le_add_left _ _)

def deterministicDraft : Draft k := fun C ↦ pure (F C)

theorem solve_eq :
    solveUniform k f (completeView k (deterministicDraft k F)) =
      fun C ↦ pure (answerOn k F f C) := by
  funext C
  simp only [solveUniform,completeView,deterministicDraft,map_pure,answerOn]

/-- Uniform independent entries, arbitrary nonzero short modular kernel output.
The polynomial bounds the circuit for each output word. -/
def MatrixCircuit (S : SolverFamily) : Prop :=
  ∃ (B : Polynomial ℕ) (T : ∀ j, Columns j → Solution j),
    (∀ j, S j = fun C ↦ pure (T j C)) ∧
    ∀ j i, Has (matrixWires j) (width j) (fun C ↦ T j C i) (B.eval j)

def UniformSIS : Prop :=
  ∀ S : SolverFamily, MatrixCircuit S →
    negligible (fun j ↦ ENNReal.ofReal (successOn j (S j) ($ᵗ Columns j)))

def Retention : Prop :=
  ∀ (B : Polynomial ℕ) (g : ∀ j, Guess j), (∀ j, Fits j (g j) (B.eval j)) →
    ∃ (A Q : Polynomial ℕ) (D : ∀ j, Columns j → Batch j) (δ : ℕ → ℝ),
      (∀ j, BatchSize (matrixWires j) (width j) (D j) (A.eval j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ᶠ j in Filter.atTop, jointSuccess j (g j) ≤ ((Q.eval j : ℕ) : ℝ) *
        accepted j (g j) (completeView j (deterministicDraft j (D j))) + δ j

theorem preserves_circuits (h : Retention) : Preserves MatrixCircuit := by
  apply preserves_of_drafts
  intro P g hg
  obtain ⟨U,Q,D,δ,hd,he,hr⟩ := h P g hg
  refine ⟨Q,fun j ↦ deterministicDraft j (D j),δ,?_,he,hr⟩
  exact ⟨solverPoly U P,fun j ↦ answerOn j (D j) (g j),fun j ↦ solve_eq j _ _,
    fun j ↦ answer_gates j U P _ _ (hd j) (hg j)⟩

theorem circular_of_retention (hl : Hard dimension) (hs : UniformSIS)
    (hr : Retention) : Circular := by
  by_contra hc
  obtain ⟨S,hS,hn⟩ := uniform_of_failure hl (preserves_circuits hr) hc
  exact hn (hs S hS)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

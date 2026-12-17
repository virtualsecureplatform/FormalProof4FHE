import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness

/-! # Cancelling common residuals in two repaired responses to one SIS matrix -/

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

variable (k : ℕ) (D E : Columns k → Batch k) (f : Guess k)

def differenceOn (C : Columns k) : Solution k :=
  answerOn k D f C - answerOn k E f C

/-- Neither individual response needs to be short. -/
def closePair (C : Columns k) : Prop :=
  answerOn k D f C ≠ answerOn k E f C ∧ Short k (differenceOn k D E f C)

theorem answer_kernel (C : Columns k) (h : ¬badSeed k C) :
    asMatrix k C *ᵥ answerOn k D f C = 0 := by
  have he := Correction.Affine.Rigidity.Public.Rows.Projection.kernel k (seedOf k C)
    (finish k C (D C)) (f (finish k C (D C)))
  rw [finish_eq k C (D C) (not_not.mp h)] at he
  exact he

theorem solves_difference (C : Columns k) (h : ¬badSeed k C) :
    Solves k C (differenceOn k D E f C) ↔ closePair k D E f C := by
  unfold Solves closePair differenceOn
  rw [Matrix.mulVec_sub,answer_kernel k D f C h,answer_kernel k E f C h,
    sub_zero,eq_self,and_true,sub_ne_zero]

noncomputable def pairRate :=
  expectation ($ᵗ Columns k) (fun C ↦ if closePair k D E f C then (1:ℝ) else 0)

theorem pair_bound (hk : 3 ≤ k) :
    pairRate k D E f ≤
      successOn k (fun C ↦ pure (differenceOn k D E f C)) ($ᵗ Columns k) + (1/2:ℝ)^k := by
  refine le_trans ?_ (add_le_add le_rfl (badSeed_small k hk))
  unfold successOn pairRate
  rw [PartialSearch.event,← expectation_add]
  apply Span.mono_E
  intro C
  simp only [checkSolution,map_pure,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq]
  by_cases h : badSeed k C
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  rw [ite_eq_right h,solves_difference k D E f C h,add_zero]

noncomputable def differencePoly (A B : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let p := solverPoly A B
  p + (p + w*(2*u)) + u

theorem difference_gates (A B : Polynomial ℕ)
    (hd : BatchSize (matrixWires k) (width k) D (A.eval k))
    (he : BatchSize (matrixWires k) (width k) E (A.eval k))
    (hf : Fits k f (B.eval k)) (i : Coords k) :
    Has (matrixWires k) (width k) (fun C ↦ differenceOn k D E f C i)
      ((differencePoly A B).eval k) := by
  have hq : modulus k = 2^(width k) := by unfold modulus; rfl
  let p := (solverPoly A B).eval k
  have hp : (differencePoly A B).eval k = p + (p + scaleCost (width k)) + adder (width k) := by
    simp only [p,differencePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
    rfl
  rw [hp]
  simp only [differenceOn,Pi.sub_apply,sub_eq_add_neg]
  exact plus hq (answer_gates k A B D f hd hf i)
    (negate hq (answer_gates k A B E f he hf i))


theorem pair_negligible (hs : UniformSIS) (A B : Polynomial ℕ)
    (D E : ∀ j, Columns j → Batch j) (F : ∀ j, Guess j)
    (hd : ∀ j, BatchSize (matrixWires j) (width j) (D j) (A.eval j))
    (he : ∀ j, BatchSize (matrixWires j) (width j) (E j) (A.eval j))
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (pairRate j (D j) (E j) (F j))) := by
  let T := fun j ↦ differenceOn j (D j) (E j) (F j)
  have hh : MatrixCircuit (fun j C ↦ pure (T j C)) :=
    ⟨differencePoly A B,T,fun _ ↦ rfl,fun j ↦ difference_gates j _ _ _ A B (hd j) (he j) (hf j)⟩
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (hs _ hh) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (pair_bound j _ _ _ hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeDual

/-! # Native SIS hardness from the original binary LWE assumption -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation (interval every)
open IntervalCover.Circuit.Gates.Correction (multiply)
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ) (T : Solver k)
local notation "W" => width k
local notation "D" => dimension k
local notation "M" => countCols k
local notation "In" => (MatrixIn k × Row k)
local notation "S" => batch (modulus k) D M W
local notation "C" => fun x : In ↦ reorder k (Prod.fst x)
local notation "U" => fun x : In ↦ T (reorder k (Prod.fst x))

theorem reorder_bits : Builds S (pull (C) (inputBits k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨⟨i,j⟩,l⟩,rfl⟩,rfl⟩
  exact ⟨(some j,(order k).symm i,l),rfl⟩

variable {a : ℕ}
theorem output_bits (h : ∀ i, Has (inputBits k) W (fun c ↦ T c i) a) (i : System.Coord k) :
    Has S W (fun x ↦ (U) x i) a := by
  have ht := (h i).subst (C)
  unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at ht
  rw [← Set.range_comp] at ht
  simpa only [zero_add] using! (reorder_bits k).series ht

theorem product_bits (h : ∀ i, Has (inputBits k) W (fun c ↦ T c i) a) (j : Fin D) :
    Has S W (fun x ↦ ((Matrix.of ((C) x))ᵀ *ᵥ (U) x) j) (dotCost M W 0 a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hm (i : System.Coord k) : Has S W (fun x ↦ (Matrix.of ((C) x))ᵀ j i) 0 :=
    input.mask j ((order k).symm i)
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ multiply hq (hm i) (output_bits k T h i)) Finset.univ
  rw [Finset.card_univ] at ht
  exact ht

set_option maxHeartbeats 900000 in
theorem dual_gates (h : ∀ i, Has (inputBits k) W (fun c ↦ T c i) a) :
    Builds S {test k T} (dualCost M D W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hz := allZero hq (U) (output_bits k T h)
  have hs := every (fun i x ↦ (centeredRepr ((U) x i)).natAbs ≤ wideRadius k)
    (fun i ↦ interval hq (output_bits k T h i) (wideRadius k))
  have hk := allZero hq (fun x ↦ (Matrix.of ((C) x))ᵀ *ᵥ (U) x) (product_bits k T h)
  rw [Fintype.card_fin] at hk
  have hb (i : Fin M) : Has S W (fun x ↦ x.2 i) 0 := input.body i
  have hn := interval hq (dot hq hb (fun i ↦ output_bits k T h (order k i))) (limit k)
  have ht := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
    (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hz
      (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hs hk (· && ·))
      (fun z r ↦ !z && r)) hn (· && ·)
  convert ht using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [test,solves,Dual.mag,dotProduct]
  intros
  exact (iff_of_eq decide_eq_true_eq).symm
  rfl

theorem native_samples : M ≤ count k + count k := by
  have hr : publicSamples k ≤ count k := by simpa using Fintype.card_le_of_embedding (allRows k)
  have hn : dimension k + 1 ≤ count k := by
    have hp : dimension k + 1 ≤ GSWQuadraticPreimageParameters.growth k :=
      Nat.le_mul_of_pos_right _ (by unfold scale; positivity)
    unfold count errorCount publicSamples
    omega
  simp only [countCols,System.Coord,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  omega

noncomputable def nativePoly (B : Polynomial ℕ) :=
  let m := rowPolynomial + rowPolynomial
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let mul := w*(w*(0+(B+v)+1)+u)
  let t := m*(mul+u)
  let l := m*((B+w+(B+w)+1)+1)
  let e := t+w+(t+w)+1
  (l+(l+(2*(Polynomial.X+1)^5)*(e+1)+1)+1)+e+1

set_option maxHeartbeats 700000 in
theorem native_poly (B : Polynomial ℕ) :
    dualCost M D W (B.eval k) ≤ (nativePoly B).eval k := by
  have he : (nativePoly B).eval k =
      dualCost (count k + count k) D W (B.eval k) := by
    have hd : dimension k = 2 * (k+1)^5 := by
      simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
    rw [hd]
    simp only [nativePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      rowPolynomial_eval]
    rfl
  rw [he]
  have hm := native_samples k
  unfold dualCost window dotCost
  dsimp only
  gcongr


theorem compile (B : Polynomial ℕ) (ht : fits k T (B.eval k)) :
    ∃ g : Input dimension k → Bool, Builds (inputs dimension k) {g} ((nativePoly B).eval k) ∧
      LearningWithErrors.realAdvantage (problem k) (fun x ↦ pure (test k T x)) =
        cost dimension k g := by
  exact extendSamples (narrow k) (native_samples k) (test k T)
    ((dual_gates k T ht).budget (native_poly k B))

theorem sis_of_binary (hl : Hard dimension) : HardSIS := by
  intro B G hg
  choose g hb he using fun n ↦ compile n (G n) B (hg n)
  have hn := hl (nativePoly B) g hb
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [room] with n h
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul,← he]
  exact finite_bound n _ h

theorem circular_of_binary_transfer (hl : Hard dimension) (ht : Transfer) : Circular :=
  circular_of_transfer hl (sis_of_binary hl) ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS

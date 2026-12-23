import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPivot
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSolverGates

/-! # A Boolean circuit for the binary LWE test of a uniform SIS solver -/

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



open IntervalCover.Circuit.Gates.Validation (interval every)
open IntervalCover.Circuit.Gates.Correction (mulCost multiply)
open LatticeCrypto

def window (w a : ℕ) := a+w+(a+w)+1

theorem allZero {X I : Type} [Fintype I] {S : Signals X} {q w a : ℕ} [NeZero q]
    (hq : q = 2^w) (u : X → I → ZMod q)
    (hu : ∀ i, Has S w (fun x ↦ u x i) a) :
    Builds S {fun x ↦ decide (u x = 0)} (Fintype.card I * (window w a + 1)) := by
  have he (x : X) : u x = 0 ↔ ∀ i, (centeredRepr (u x i)).natAbs ≤ 0 := by
    constructor
    · intro h i
      rw [h,Pi.zero_apply]
      simpa using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) 0
    intro h
    funext i
    have hz := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (h i))
    rw [centeredRepr_intCast (u x i),hz,Int.cast_zero,Pi.zero_apply]
  simp_rw [he]
  exact every _ (fun i ↦ interval hq (hu i) 0)

variable (k : ℕ) (T : Columns k → Solution k)
local notation "W" => width k
local notation "D" => depth k
local notation "M" => Dual.countCols k
local notation "In" => (Dual.MatrixIn k × Dual.Row k)
local notation "S" => batch (modulus k) D M W
local notation "C" => fun x : In ↦ Dual.reorder k (Prod.fst x)
local notation "U" => fun x : In ↦ T (Dual.reorder k (Prod.fst x))

noncomputable def dualBit (x : In) :=
  let u := T (Dual.reorder k x.1)
  decide (Solves k (Dual.reorder k x.1) u ∧
    Dual.mag (x.2 ⬝ᵥ (u ∘ Dual.order k)) ≤ Dual.limit k)

theorem dual_eq :
    Dual.test k (fun c ↦ pure (T c)) = fun x ↦ pure (dualBit k T x) := by
  funext x
  simp only [Dual.test,pure_bind,dualBit]

theorem reorder_bits : Builds S (pull (C) (matrixWires k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨⟨i,j⟩,l⟩,rfl⟩,rfl⟩
  exact ⟨(some j,(Dual.order k).symm i,l),rfl⟩

variable {a : ℕ}
theorem output_bits (h : ∀ i, Has (matrixWires k) W (fun c ↦ T c i) a) (i : Coords k) :
    Has S W (fun x ↦ (U) x i) a := by
  have ht := (h i).subst (C)
  unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at ht
  rw [← Set.range_comp] at ht
  simpa only [zero_add] using! (reorder_bits k).series ht

theorem product_bits (h : ∀ i, Has (matrixWires k) W (fun c ↦ T c i) a) (j : Fin D) :
    Has S W (fun x ↦ (asMatrix k ((C) x) *ᵥ (U) x) j) (dotCost M W 0 a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hm (i : Coords k) : Has S W (fun x ↦ asMatrix k ((C) x) j i) 0 :=
    input.mask j ((Dual.order k).symm i)
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ multiply hq (hm i) (output_bits k T h i)) Finset.univ
  rw [Finset.card_univ] at ht
  exact ht

def dualCost (m d w b : ℕ) :=
  let nonzero := m*(window w b + 1)
  let small := m*(window w b + 1)
  let kernel := d*(window w (dotCost m w 0 b) + 1)
  let noise := window w (dotCost m w 0 b)
  (nonzero + (small + kernel + 1) + 1) + noise + 1

set_option maxHeartbeats 900000 in
theorem dual_gates (h : ∀ i, Has (matrixWires k) W (fun c ↦ T c i) a) :
    Builds S {dualBit k T} (dualCost M D W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hz := allZero hq (U) (output_bits k T h)
  have hs := every (fun i x ↦ (centeredRepr ((U) x i)).natAbs ≤ wideRadius k)
    (fun i ↦ interval hq (output_bits k T h i) (wideRadius k))
  have hk := allZero hq (fun x ↦ asMatrix k ((C) x) *ᵥ (U) x) (product_bits k T h)
  rw [Fintype.card_fin] at hk
  have hb (i : Fin M) : Has S W (fun x ↦ x.2 i) 0 := input.body i
  have hn := interval hq (dot hq hb (fun i ↦ output_bits k T h (Dual.order k i))) (Dual.limit k)
  have ht := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
    (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hz
      (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hs hk (· && ·))
      (fun z r ↦ !z && r)) hn (· && ·)
  convert ht using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [dualBit,Solves,Short,Dual.mag,dotProduct]
  rfl

theorem samples_fit : M ≤ count k + count k := by
  have hr : rows k ≤ count k := by simpa using Fintype.card_le_of_embedding (index k)
  have hn : dimension k + 1 ≤ count k := by
    have hp : dimension k + 1 ≤ growth k :=
      Nat.le_mul_of_pos_right _ (by unfold scale; positivity)
    unfold count errorCount publicSamples
    omega
  simp only [Dual.countCols,Coords,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  omega

noncomputable def dualPoly (B : Polynomial ℕ) :=
  let m := rowPolynomial + rowPolynomial
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let mul := w*(w*(0+(B+v)+1)+u)
  let t := m*(mul+u)
  let l := m*((B+w+(B+w)+1)+1)
  let e := t+w+(t+w)+1
  (l+(l+w*(e+1)+1)+1)+e+1

theorem dual_poly (B : Polynomial ℕ) :
    dualCost M D W (B.eval k) ≤ (dualPoly B).eval k := by
  have he : (dualPoly B).eval k =
      dualCost (count k + count k) D W (B.eval k) := by
    simp only [dualPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      rowPolynomial_eval]
    rfl
  rw [he]
  have hm := samples_fit k
  unfold dualCost window dotCost
  dsimp only
  gcongr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

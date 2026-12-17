import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixNearTest

/-! # Polynomial circuits for the approximate syndrome test -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords rows index)
open TFHE.NoiseBounds LatticeCrypto
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

namespace Approx
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag countCols order reorder MatrixIn Row problem close half)

variable (k : ℕ) (T : Columns k → Solution k)

local notation "W" => width k
local notation "D" => depth k
local notation "M" => Dual.countCols k
local notation "In" => (Dual.MatrixIn k × Dual.Row k)
local notation "S" => batch (modulus k) D M W
local notation "C" => fun x : In ↦ Dual.reorder k (Prod.fst x)
local notation "U" => fun x : In ↦ T (Dual.reorder k (Prod.fst x))

open IntervalCover.Circuit.Gates.Validation (interval every)
variable {a : ℕ}
set_option maxHeartbeats 900000 in
theorem gates (h : ∀ i, Has (matrixWires k) W (fun c ↦ T c i) a) :
    Builds S {bit k T} (dualCost M D W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hz := allZero hq (U) (output_bits k T h)
  have hs := every (fun i x ↦ (centeredRepr ((U) x i)).natAbs ≤ wideRadius k)
    (fun i ↦ interval hq (output_bits k T h i) (wideRadius k))
  have hk := every (fun i x ↦ mag ((asMatrix k ((C) x) *ᵥ (U) x) i) ≤ tolerance k)
    (fun i ↦ interval hq (product_bits k T h i) (tolerance k))
  rw [Fintype.card_fin] at hk
  have hb (i : Fin M) : Has S W (fun x ↦ x.2 i) 0 := input.body i
  have hn := interval hq (dot hq hb (fun i ↦ output_bits k T h (Dual.order k i))) (threshold k)
  have ht := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
    (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hz
      (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine hs hk (· && ·))
      (fun z r ↦ !z && r)) hn (· && ·)
  convert ht using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [bit,near,Short,Dual.mag,dotProduct]
  intros
  have hh (p : Prop) (d : Decidable p) : p ↔ @decide p d = true :=
    (@decide_eq_true_iff p d).symm
  exact hh _ _
  rfl

theorem compiled_test (k : ℕ) (B : Polynomial ℕ) (T : Columns k → Solution k)
    (ht : ∀ i, Has (matrixWires k) (width k) (fun c ↦ T c i) (B.eval k)) :
    ∃ g : Input depth k → Bool, Builds (inputs depth k) {g} ((dualPoly B).eval k) ∧
      LearningWithErrors.realAdvantage (Dual.problem k)
        (test k T) = Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost depth k g := by
  exact extendSamples (RecursiveQuadraticParameters.narrow k) (samples_fit k) (bit k T)
    ((gates k T ht).budget (dual_poly k B))

theorem secure (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Columns j → Solution j)
    (hf : ∀ j i, Has (matrixWires j) (width j) (fun c ↦ F j c i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (rate j (F j))) := by
  choose g hg he using fun j ↦ compiled_test j B (F j) (hf j)
  have ht := hl (dualPoly B) g hg
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht ht)
  filter_upwards [room] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul,← he]
  exact finite j _ hj

end Approx

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

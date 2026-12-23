import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveRelations
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness

/-! # Embedding the projected SIS challenge in the selective code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R


theorem depth_size : depth k ≤ D :=
  Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k) (by decide : 2 ≤ 3)

def insertBlock (X : CType) (B : Columns k) : CType :=
  Matrix.of fun i j ↦ if h : j.val < depth k then B (.inr (.inl i)) ⟨j.val,h⟩ else X i j

def rotateBlock (X : CType) (B : Columns k) : Columns k :=
  Sum.elim (fun i ↦ B (.inl i)) (Sum.elim
    (fun i j ↦ X i (j.castLE (depth_size k))) (fun i ↦ B (.inr (.inr i))))

def blockSwap : Equiv.Perm (CType × Columns k) :=
  let g := fun p : CType × Columns k ↦ (insertBlock k p.1 p.2,rotateBlock k p.1 p.2)
  have hi : Function.Involutive g := by
    rintro ⟨X,B⟩
    apply Prod.ext
    · ext i j
      by_cases h : j.val < depth k <;> simp [g,insertBlock,rotateBlock,h]
    funext i j
    rcases i with _|a|c <;> simp [g,insertBlock,rotateBlock]
  ⟨g,g,hi,hi⟩

theorem block_mean (f : CType → ℝ) :
    (𝔼 X, f X) = 𝔼 X, 𝔼 B, f (insertBlock k X B) := by
  have h := Fintype.expect_equiv (blockSwap k) (fun p ↦ f (insertBlock k p.1 p.2))
    (fun p ↦ f p.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa using h.symm

def pad (z : VecN) : Solution k := Sum.elim (fun _ ↦ 0) (Sum.elim z (fun _ ↦ 0))

theorem pad_solves (X : CType) (B : Columns k) (z : VecN) (hn : z ≠ 0)
    (he : z ᵥ* insertBlock k X B = 0)
    (hb : ∀ i, (LatticeCrypto.centeredRepr (z i)).natAbs ≤ wideRadius k) :
    Solves k B (pad k z) := by
  refine ⟨fun h ↦ hn (funext fun i ↦ congrFun h (.inr (.inl i))),?_,?_⟩
  · intro i
    have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ wideRadius k := by
      simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
        (Nat.zero_le (wideRadius k))
    rcases i with _|a|c
    · exact hz
    · exact hb a
    exact hz
  funext j
  have hj := congrFun he (j.castLE (depth_size k))
  simpa [mulVec,vecMul,dotProduct,asMatrix,pad,Fintype.sum_sum_type,insertBlock,
    j.isLt,mul_comm] using hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothHardness

/-! # Decomposing the exact planted matrix by a partition of its rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

open Correction.Affine (Secret)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "J" => Fin (size k)
local notation "CType" => Matrix (Fin N) J R
local notation "Z" => BatchTranscript R (D) (n+2)
local notation "wires" => batch (modulus k) (D) (n+2) W
variable {m : ℕ}
local notation "Ext" => Matrix (Fin m) J R
variable (π : Fin (dimension k) ≃ Fin (n+1) ⊕ Fin m)

noncomputable def unpack (v : Out) (l : J) :=
  Option.elim ((columnOrder k).symm l) v.2 v.1

noncomputable def combineRows (B₀ : Ext) (x : X) : CType :=
  Matrix.of fun i ↦ Sum.elim
    (fun h ↦ unpack k (fun a ↦ x.1 a h,x.2 h)) (fun a ↦ B₀ a) (π i)

def secretRows (u : Fin m → Bool) (b : Bool) (s : S) : Secret k :=
  fun i ↦ Sum.elim (Fin.cons b s) u (π i)

theorem split_image (B₀ : Ext) (x : X) (u : Fin m → Bool) (b : Bool) (s : S) (l : J) :
    imageOf k (combineRows k n π B₀ x) (secretRows k n π u b s) l =
      unpack k (syndrome k n x b s) l + (binaryEmbed u ᵥ* B₀) l := by
  unfold imageOf
  rw [vecMul,dotProduct,← Equiv.sum_comp π.symm,Fintype.sum_sum_type]
  obtain ⟨a,rfl⟩ := (columnOrder k).surjective l
  cases a <;> simp only [combineRows,of_apply,secretRows,π.apply_symm_apply,Sum.elim_inl,
    Sum.elim_inr,unpack,Equiv.symm_apply_apply,Option.elim,syndrome,mulVec,vecMul,dotProduct,
    coeff,binaryEmbed,mul_comm]

noncomputable def readRow (z : Z) (h : Fin (n+2)) : J → R :=
  unpack k (fun a ↦ z.1 a h,z.2 h)

noncomputable def reconstruct (j : Fin N) (B₀ : Ext) (v : J → R) (z : Z) : CType :=
  Matrix.of fun i l ↦ if i = j then v l - readRow k n z 0 l else
    Sum.elim (fun h : Fin (n+1) ↦ readRow k n z h.succ l) (fun a ↦ B₀ a l) (π i)

theorem reconstruct_eq (a : Fin m) (B₀ : Ext) (x : X) (u : Fin m → Bool) (b : Bool) (s : S) :
    reconstruct k n π (π.symm (.inr a)) B₀ (B₀ a - binaryEmbed u ᵥ* B₀)
        (packInput k n x (syndrome k n x b s)) =
      plantRow k (π.symm (.inr a)) (secretRows k n π u b s) (combineRows k n π B₀ x) := by
  ext i l
  by_cases hi : i = π.symm (.inr a)
  · subst i
    simp only [plantRow,restoreRow,Matrix.sub_apply,adjust,of_apply,ite_true,blank,
      Bool.false_eq_true,ite_false,Pi.neg_apply,neg_neg,split_image,reconstruct,readRow,
      packInput,Fin.cons_zero,Pi.sub_apply]
    simp only [combineRows,of_apply,π.apply_symm_apply,Sum.elim_inr]
    rw [add_comm (unpack _ _ _),sub_add_eq_sub_sub]
  simp only [plantRow,restoreRow,Matrix.sub_apply,adjust,of_apply,hi,ite_false,sub_zero,
    reconstruct,combineRows]
  cases π i <;> simp [readRow,packInput]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth

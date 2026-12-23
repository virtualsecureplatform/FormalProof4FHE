import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothUniform

/-! # Circuit cost of the planted row reconstruction -/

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

open Disclosure.Selective (codeWires)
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

theorem row_wire (h : Fin (n+2)) (l : J) :
    Has wires W (fun z ↦ readRow k n z h l) 0 := by
  obtain ⟨a,rfl⟩ := (columnOrder k).surjective l
  cases a with
  | none =>
    simp only [readRow,unpack,Equiv.symm_apply_apply,Option.elim]
    exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.body h
  | some i =>
    simp only [readRow,unpack,Equiv.symm_apply_apply,Option.elim]
    exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.mask i h

noncomputable def rowBudget : Polynomial ℕ :=
  let d := (Polynomial.X+1)^3
  let w := (Polynomial.X+1)^2
  let a := w*(4*w+2)
  Tangent.Clique.Direct.Flip.Original.size*d*w*(w*(2*a)+a)

theorem read_matrix (j : Fin N) (B₀ : Ext) (v : J → R) :
    Builds wires (pull (reconstruct k n π j B₀ v) (codeWires k)) (rowBudget.eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have h (t : Fin N × J) :
      Has wires W (fun z ↦ reconstruct k n π j B₀ v z t.1 t.2) (scaleCost W + adder W) := by
    obtain ⟨i,l⟩ := t
    by_cases hi : i = j
    · simp only [reconstruct,of_apply,hi,ite_true,sub_eq_add_neg]
      simpa only [zero_add] using plus hq (constant (v l)) (negate hq (row_wire k n 0 l))
    simp only [reconstruct,of_apply,hi,ite_false]
    cases π i with
    | inl a => exact (row_wire k n a.succ l).budget (Nat.zero_le _)
    | inr a => exact (constant (B₀ a l)).budget (Nat.zero_le _)
  have hc := collect h
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  refine (hc.series (Builds.wires ?_)).budget ?_
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact Or.inr ⟨z,rfl⟩
  simp only [rowBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq,add_zero]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth

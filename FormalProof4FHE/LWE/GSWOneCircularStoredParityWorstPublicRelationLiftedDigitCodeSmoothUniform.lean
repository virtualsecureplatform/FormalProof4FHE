import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothRows

/-! # Uniform independent rows before planting -/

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

noncomputable def rowEquiv : ((Ext) × (X)) ≃ (CType) where
  toFun r := combineRows k n π r.1 r.2
  invFun C := (Matrix.of fun a ↦ C (π.symm (.inr a)),
    Matrix.of fun i h ↦ C (π.symm (.inl h)) (columnOrder k (some i)),
    fun h ↦ C (π.symm (.inl h)) (columnOrder k none))
  left_inv := by
    rintro ⟨B₀,A,c⟩
    ext <;> simp [combineRows,unpack]
  right_inv := by
    intro C
    ext i l
    obtain ⟨a,rfl⟩ := (columnOrder k).surjective l
    obtain ⟨r,rfl⟩ := π.symm.surjective i
    cases a <;> cases r <;> simp [combineRows,unpack]

theorem uniform_rows (F : CType → ℝ) :
    expectation ($ᵗ CType) F = expectation ($ᵗ Ext) fun B₀ ↦ expectation randX fun x ↦
      F (combineRows k n π B₀ x) := by
  have h : expectation ($ᵗ ((Ext) × (X))) (fun r ↦ F (combineRows k n π r.1 r.2)) =
      expectation ($ᵗ CType) F := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
      Fintype.card_congr (rowEquiv k n π)]
    exact congrArg (· / _) (Equiv.sum_comp (rowEquiv k n π) F)
  rw [← h,mean_product]
  simp only [mean_product,LearningWithErrors.uniformDistr,binary,embeddedBatchProblem,
    Span.bind_E,expectation_pure]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth

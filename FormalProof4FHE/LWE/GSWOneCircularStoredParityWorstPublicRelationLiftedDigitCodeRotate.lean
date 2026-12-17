import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeTarget

/-! # Changing basis while holding the decoder and its full signal fixed -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

theorem mean_perm {X : Type} [Fintype X] [Nonempty X] [SampleableType X]
    (σ : Equiv.Perm X) (F G : X → ℝ) (h : ∀ x, F x = G (σ x)) :
    expectation ($ᵗ X) F = expectation ($ᵗ X) G := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    Fintype.sum_equiv σ F G h]

theorem rotate_response (f : Guess k) (i : Fin D) (v : Y) (hv : IsUnit (v i))
    (C : CType) (t : Secret k) :
    responseAt k f (pivot i) C t = responseAt k f v (C * change i v) t := by
  let P := change i v
  let U := undo i v
  have hu : P * U = 1 := inverse i v hv
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let g : Equiv.Perm HType := {
    toFun := fun H ↦ U * H
    invFun := fun H ↦ P * H
    left_inv := fun H ↦ by simp [← Matrix.mul_assoc,hu]
    right_inv := fun H ↦ by simp [← Matrix.mul_assoc,hr] }
  have ha : v ᵥ* U = pivot i := by
    have h : pivot i ᵥ* P = v := act i v
    rw [← h,vecMul_vecMul,hu,vecMul_one]
  unfold responseAt
  apply mean_perm g
  intro H
  have he : C * change i v * g H = C * H := by
    change C * P * (U * H) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P,hu,Matrix.one_mul]
  rw [he,show v ᵥ* g H = pivot i ᵥ* H by rw [← ha,vecMul_vecMul]; rfl]

theorem rotate_rates (f : Guess k) (i : Fin D) (v : Y) (hv : IsUnit (v i)) :
    naturalRate k f (pivot i) = naturalRate k f v ∧ freeRate k f (pivot i) = freeRate k f v := by
  let P := change i v
  let U := undo i v
  have hu : P * U = 1 := inverse i v hv
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm CType := {
    toFun := fun C ↦ C * P
    invFun := fun C ↦ C * U
    left_inv := fun C ↦ by simp [Matrix.mul_assoc,hu]
    right_inv := fun C ↦ by simp [Matrix.mul_assoc,hr] }
  constructor
  · unfold naturalRate
    apply congrArg (fun x : ℝ ↦ Q * x)
    apply mean_perm e
    intro C
    apply congrArg (expectation _)
    funext t
    have he : imageOf k (e C) t = v ↔ imageOf k C t = pivot i := by
      change binaryEmbed t ᵥ* (C * P) = v ↔ _
      rw [← vecMul_vecMul]
      constructor
      · intro h
        have hh := congrArg (fun z ↦ z ᵥ* U) (h.trans (act i v).symm)
        simp only [vecMul_vecMul,Matrix.mul_assoc,Matrix.mul_one,show change i v = P from rfl,hu,vecMul_one] at hh
        exact hh
      intro h
      change binaryEmbed t ᵥ* C = pivot i at h
      rw [h]
      exact act i v
    exact if_congr he.symm (rotate_response k f i v hv C t) rfl
  unfold freeRate singleMean
  apply mean_perm e
  intro C
  apply congrArg (expectation _)
  funext t
  exact rotate_response k f i v hv C t

theorem same_rates (f : Guess k) (i j : Fin D) (v : Y) (hv : IsUnit (v j)) :
    naturalRate k f (pivot i) = naturalRate k f v ∧ freeRate k f (pivot i) = freeRate k f v := by
  have h (l : Fin D) := rotate_rates k f l (fun _ ↦ 1) isUnit_one
  obtain ⟨ha,hb⟩ := rotate_rates k f j v hv
  exact ⟨(h i).1.trans ((h j).1.symm.trans ha),(h i).2.trans ((h j).2.symm.trans hb)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode

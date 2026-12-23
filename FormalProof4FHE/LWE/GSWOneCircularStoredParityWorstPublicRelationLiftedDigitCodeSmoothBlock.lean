import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothJoint

/-! # Guessing a whole block after fixing a replacement shift -/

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

open Disclosure.Selective
open Correction.Affine (Body)
open Correction.Affine.Digits.Feedback (Plan)
local notation "L" => Prediction.Bits k
local notation "HType" => Matrix J (Fin (count k)) R
local notation "A0" => Matrix (Fin N) (Fin (count k)) R

variable (a : Fin m) (u : Prediction.Bits k → Fin m → Bool) (b : Prediction.Bits k → Bool)
variable (r : Fin k → Fin (dimension k)) (f : Finder k)

noncomputable def matchesBlock (x : L) (C : CType) :=
  decide (∀ i, f C (r i) = x i)

theorem block_build (x : L) (P : Polynomial ℕ) (hf : SmallFinder k f (P.eval k)) :
    Builds (codeWires k) {matchesBlock k r f x} ((Polynomial.X*(P+1+1)).eval k) := by
  have he := IntervalCover.Circuit.Gates.Validation.every
    (fun i C ↦ f C (r i) = x i)
    (fun i ↦ combine (hf (r i)) (.constant _ (x i)) (fun v w ↦ decide (v = w)))
  rw [Fintype.card_fin,add_zero] at he
  simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one]
  convert he using 2
  funext C
  apply Bool.eq_iff_iff.mpr
  simp [matchesBlock]

theorem blind_block (C : CType) :
    (expectation ($ᵗ L) fun x ↦ if matchesBlock k r f x C then (1:ℝ) else 0) = (1/2:ℝ)^k := by
  have h (x : L) : matchesBlock k r f x C = true ↔ (fun i ↦ f C (r i)) = x := by
    simp [matchesBlock,funext_iff]
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [Prediction.Bits]

theorem independent_block (v : Fin m → Bool) (c : Bool) :
    (expectation ($ᵗ L) fun x ↦ plantedValue k n π a v (matchesBlock k r f x) c) =
      (1/2:ℝ)^k := by
  unfold plantedValue
  rw [swap]
  simp_rw [swap ($ᵗ L) ($ᵗ S),blind_block,expectation_const]

noncomputable def blockRate :=
  expectation ($ᵗ L) fun x ↦ plantedValue k n π a (u x) (matchesBlock k r f x) (b x)

theorem block_secure (hl : Hard shorter) (t : ℕ → ℕ) (hn : ∀ i, reserve i ≤ t i)
    (hu : ∀ i, t i + 1 ≤ dimension i) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (k m : ℕ) (π : Fin (dimension k) ≃ Fin (t k+1) ⊕ Fin m) (a : Fin m)
        (u : Prediction.Bits k → Fin m → Bool) (b : Prediction.Bits k → Bool)
        (r : Fin k → Fin (dimension k)) (f : Finder k),
        (∀ x, u x a = true) → SmallFinder k f (P.eval k) →
        blockRate k (t k) π a u b r f ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := joint_secure hl t hn hu (Polynomial.X*(P+1+1))
  refine ⟨_,negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible,?_⟩
  intro i m ρ a u b r f ha hf
  have e := avg_close ($ᵗ Prediction.Bits i) (fun x ↦
    h i m ρ a (u x) (fun _ ↦ true) (b x) false _ (ha x) (block_build i r f x P hf))
  rw [independent_block] at e
  exact sub_le_iff_le_add.mp (abs_le.mp e).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth

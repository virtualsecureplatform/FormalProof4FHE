import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothReal

/-! # Real and uniform branches of the designated bit reduction -/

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

theorem real_mean (F : (X) → ℝ) :
    expectation realX F =
      expectation ($ᵗ (Fin (D) → Bool)) fun s ↦ expectation err fun e ↦
        expectation ($ᵗ (AType)) fun A ↦ F (A,binaryEmbed s ᵥ* A + e) := by
  simp only [LearningWithErrors.distr,binary,embeddedBatchProblem,Span.bind_E,expectation_pure]
  rw [swap ($ᵗ (AType))]
  apply congrArg (expectation _)
  funext s
  exact swap _ _ _

theorem real_close (hn : reserve k ≤ n) (hu : n ≤ N) (f : Observer k n) :
    |expectation realX (pay k n f false) - expectation realX (pay k n f true)| ≤
      slack k := by
  rw [real_mean,real_mean]
  apply avg_close
  intro s
  rw [← SquaredBias.expectation_sub]
  refine le_trans ?_ (expectation_const err (slack k)).le
  apply abs_le.mpr
  constructor
  · rw [expectation_const,← expectation_const err (-slack k)]
    apply support_mono
    intro e he
    rw [mask_mean,mask_mean,← expectation_const ($ᵗ (Y)) (-slack k),
      ← SquaredBias.expectation_sub]
    apply Span.mono_E
    intro y
    exact (abs_le.mp (fixed_real k n hn hu f y (binaryEmbed s) e fun i ↦
      narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i))).1
  apply support_mono
  intro e he
  rw [mask_mean,mask_mean,← expectation_const ($ᵗ (Y)) (slack k),
    ← SquaredBias.expectation_sub]
  apply Span.mono_E
  intro y
  exact (abs_le.mp (fixed_real k n hn hu f y (binaryEmbed s) e fun i ↦
    narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i))).2

noncomputable def value (f : Observer k n) (b : Bool) :=
  expectation randX fun x ↦ expectation ($ᵗ S) fun s ↦
    if f x (syndrome k n x b s) then (1:ℝ) else 0

theorem blind_mean (a : Coins) (F : (X) → ℝ) :
    (expectation randX fun x ↦ F (padded k n a x)) = expectation randX F := by
  simp only [LearningWithErrors.uniformDistr,binary,embeddedBatchProblem,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext A
  exact uniform_add _ (fun v ↦ F (A,v))

theorem blind_value (f : Observer k n) (b : Bool) :
    expectation randX (pay k n f b) = value k n f b := by
  let F := fun x : X ↦ expectation ($ᵗ S) fun s ↦
    if f x (syndrome k n x b s) then (1:ℝ) else 0
  change (expectation randX fun x ↦ expectation ($ᵗ (Coins)) fun a ↦ F (padded k n a x)) =
    expectation randX F
  rw [swap]
  simp only [blind_mean,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth

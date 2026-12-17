import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitUniform

/-! # A dual LWE test for ternary SIS on the packed matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W

def ternary (A : Mat) (v : Vec) :=
  v ≠ 0 ∧ (∀ i, mag (v i) ≤ 1) ∧ A *ᵥ v = 0

theorem packed_witness (C : Seed k) (s t : Secret k) (hne : s ≠ t)
    (he : counts k C s = counts k C t) :
    ternary k (pack k C) (binaryEmbed s - binaryEmbed t) := by
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply hne
    apply Disclosure.Selective.delta_injective k t
    unfold Disclosure.Selective.delta
    rw [hz,sub_self]
  · intro i
    have h := centeredRepr_natCast_natAbs_le (q := modulus k) 1
    rw [Nat.cast_one] at h
    have h0 : (centeredRepr (0:R)).natAbs ≤ 1 := by
      simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (by decide : 0 ≤ 1)
    cases hs : s i <;> cases ht : t i <;>
      simp [mag,binaryEmbed,hs,ht,h,h0,centeredRepr_natAbs_neg]
  rw [Matrix.mulVec_sub,sub_eq_zero]
  funext a
  rw [pack_mul,pack_mul,he]

theorem noise_test (A : Mat) (v : Vec) (hv : ternary k A v) (s : Fin D → R)
    (e : Vec) (he : ∀ i, mag (e i) ≤ narrowPrecision k) :
    mag ((s ᵥ* A + e) ⬝ᵥ v) ≤ boundN := by
  rw [add_dotProduct,← dotProduct_mulVec,hv.2.2,dotProduct_zero,zero_add]
  unfold mag dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ (centeredRepr_mul_natAbs_le _ _).trans
    (Nat.mul_le_mul (he i) (hv.2.1 i)))).trans ?_
  simp


noncomputable def kernelRate (T : Mat → Vec) :=
  expectation ($ᵗ Mat) fun A ↦ if ternary k A (T A) then (1:ℝ) else 0

noncomputable def dualCheck (T : Mat → Vec) (x : In) :=
  decide (ternary k x.1 (T x.1) ∧ mag (x.2 ⬝ᵥ T x.1) ≤ boundN)

noncomputable def trial (T : Mat → Vec) (x : In) : ProbComp Bool := pure (dualCheck k T x)

theorem real_test (T : Mat → Vec) :
    Pr[= true | LearningWithErrors.realExperiment challenge (trial k T)].toReal =
      kernelRate k T := by
  simp only [LearningWithErrors.realExperiment,LearningWithErrors.distr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind,kernelRate]
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext A
  let p := if ternary k A (T A) then (1:ℝ) else 0
  change _ = p
  rw [PartialSearch.event,← expectation_const ($ᵗ (Fin D → Bool)) p]
  apply congrArg (expectation _)
  funext s
  rw [PartialSearch.event,← expectation_const (ProbComp.sampleIID N χ) p]
  apply expectation_congr_on_support
  intro e he
  by_cases hv : ternary k A (T A)
  · have hb := noise_test k A _ hv (binaryEmbed s) e (fun j ↦ narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j))
    simp only [trial,dualCheck,p,hv,hb,and_self,decide_true,probOutput_pure,ite_true,ENNReal.toReal_one]
  simp [trial,dualCheck,p,hv]

theorem blind_test (T : Mat → Vec) (hk : 8 * (boundN) < modulus k) :
    Pr[= true | LearningWithErrors.randomExperiment challenge (trial k T)].toReal ≤
      (1/2:ℝ) * kernelRate k T := by
  rw [kernelRate,← expectation_const_mul]
  simp only [LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  by_cases hv : ternary k A (T A)
  · rw [ite_eq_left hv,mul_one]
    refine le_trans ?_ (half _ hv.1 _ hk)
    apply Span.mono_E
    intro b
    simp only [trial,dualCheck,close,hv,true_and,probOutput_pure,true_eq_decide_iff,
      apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,le_refl]
  simp [trial,dualCheck,hv,expectation_const]

theorem test_bound (T : Mat → Vec) (hk : 8 * (boundN) < modulus k) :
    kernelRate k T ≤ 2 * LearningWithErrors.realAdvantage challenge (trial k T) := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,real_test]
  have hb := blind_test k T hk
  linarith [le_abs_self (kernelRate k T -
    Pr[= true | LearningWithErrors.randomExperiment challenge (trial k T)].toReal)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupFamily
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupProbability
open ClassicalGoldRoleBundle (Bundle roleIndex)
open ConstructedGoldNativeLookupAllocation (helperRole)
open ConstructedGoldPbsBlindLookupFamily (Failure helperAnchor)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open NativeRootMessage (Digest)
open MeasureTheory
noncomputable section

theorem lifetime_bound (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code pub priv
    (coins.prod law) {e | Failure M bundle code pub priv dummy e} ≤
      W * (PrivateCoinSharedHash.rate + 1/(2 : ENNReal)^159 + 1/2^159 +
        PrivateCoinAllLookupChallengeProbability.rate + OriginalHelperJointProbability.rate) +
      (coins.prod law) {e | PrivateCoinByteAnyProfile.Failure M code pub priv dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .coefficients)) e} := by
  let root : Set (Tape × World) := {e | ∃ fuel, PrivateCoinSharedHash.Root code pub priv dummy fuel e}
  let other : Set (Tape × World) := {e | PrivateCoinSharedHash.Other code pub priv e}
  let seed : Set (Tape × World) := {e | ∃ fuel, PrivateCoinSeedOrderProbability.Bad code pub priv fuel e}
  let challenge : Set (Tape × World) := {e | ConstructedGoldPbsLookupWork.ChallengeCase code pub priv dummy e}
  let helper : Set (Tape × World) := {e | OriginalHelperAnyProfile.Failure M code pub priv dummy
      (helperAnchor bundle) (NativeBrakedownCalibration.radius .goldilocks (helperRole .coefficients)) e ∧ e ∉ root}
  let batch : Set (Tape × World) := {e | PrivateCoinByteAnyProfile.Failure M code pub priv dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .coefficients)) e}
  have cover : {e | Failure M bundle code pub priv dummy e} ⊆
      root ∪ (other ∪ (seed ∪ (challenge ∪ (helper ∪ batch)))) := by
    intro e failed
    by_cases hr : e ∈ root
    · exact Or.inl hr
    by_cases ho : e ∈ other
    · exact Or.inr (Or.inl ho)
    rcases ConstructedGoldPbsBlindLookupFamily.covered M bundle code pub priv dummy e failed with
      h | h | h | h | h | h
    · exact (hr h).elim
    · exact (ho h).elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,fun ⟨f,bad⟩ =>
        bad.elim (fun r => hr ⟨f,r⟩) (fun o => ho ⟨f,o⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hr⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  apply (measure_mono cover).trans
  apply ((measure_union_le _ _).trans (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code pub priv dummy)
    ((measure_union_le _ _).trans (add_le_add (PrivateCoinReferenceProbability.lifetime_le_159 coins code pub priv)
    ((measure_union_le _ _).trans (add_le_add (PrivateCoinSeedOrderProbability.lifetime_le_159 coins code pub priv)
    ((measure_union_le _ _).trans (add_le_add (PrivateCoinAllLookupChallengeProbability.safe_bound coins code pub priv dummy)
    ((measure_union_le _ _).trans (add_le_add (ConstructedGoldPbsBlindLookupFamily.helper_bound M bundle code pub priv dummy coins)
    le_rfl)))))))))).trans
  exact le_of_eq (by ring)

theorem scaled_bound (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {e | Failure M bundle code pub priv dummy e} ≤
      (300/1024 : ENNReal) * PrivateCoinByteWork.expectedWork coins code pub priv := by
  let W := PrivateCoinByteWork.expectedWork coins code pub priv
  have rates := add_le_add (add_le_add (le_refl (PrivateCoinSharedHash.rate + 1/(2 : ENNReal)^159 + 1/2^159))
    PrivateCoinAllLookupChallengeProbability.rate_le_130) ConstructedGoldPbsLookupWork.helper_rate_le
  apply (mul_le_mul_of_nonneg_left (lifetime_bound coins M bundle code pub priv dummy) (by positivity)).trans
  rw [mul_add]
  apply (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (le_refl W) rates))
    (PrivateCoinByteAnyProfile.scaled_lifetime_bound coins M code pub priv dummy _)).trans
  rw [mul_comm W _,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold PrivateCoinSharedHash.rate
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupProbability

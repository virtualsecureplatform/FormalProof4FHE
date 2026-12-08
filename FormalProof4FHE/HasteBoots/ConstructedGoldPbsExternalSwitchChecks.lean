module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRelationRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsProductCandidates (candidates candidates_size)
open ConstructedGoldPbsNttSplit (read)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program bind run)
open MeasureTheory
noncomputable section

/-- Product equality, hiding and tail checks, followed by the NTT row and
compression checks for the switching factors. -/
def switchChecks {A : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) (w : World) : Prop :=
  FirstReadMissKernel.Event (NativeGoldRelationCandidates.family (candidates bundle dummy) 4 8) p w ∨
    (∃ pos, NativeGoldRelationHidingKernel.Hazard p (candidates bundle dummy) ConstructedGoldPbsHidingKernel.rate pos w) ∨
    (∃ pos, NativeGoldRelationTailKernel.Hazard p (candidates bundle dummy) 8 ConstructedGoldPbsTailKernel.roundRate pos w) ∨
    FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read bundle dummy) 10 1 4) p w ∨
    ∃ pos, NativeGoldNttCompressionKernel.Hazard p (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos w

private theorem switch_continued {A B : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) (k : A → Program B) (w : World)
    (clean : ¬GlobalReferenceBad.OtherBad (bind p k) w)
    (h : switchChecks bundle dummy p w) : switchChecks bundle dummy (bind p k) w := by
  have safe : ¬ProgramReceiptCoverage.Bad (bind p k) w := fun h => clean (Or.inr (Or.inr (Or.inl h)))
  have noCollision : ¬ProgramReceiptCollision.Bad (bind p k) w := fun h => clean (Or.inr (Or.inr (Or.inr h)))
  rcases h with eqn | ⟨pos,member,⟨v⟩⟩ | ⟨pos,member,round,⟨v⟩⟩ | row | ⟨pos,compressed⟩
  · exact Or.inl (FirstReadMissKernel.continued _ p k w eqn)
  · exact Or.inr (Or.inl ⟨pos,member,NativeGoldRelationHidingKernel.continued v k safe noCollision⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pos,member,round,NativeGoldRelationTailKernel.continued v k safe noCollision⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (FirstReadVectorKernel.continued _ p k w row))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pos,NativeGoldNttCompressionKernel.hazard_continued k compressed safe noCollision⟩)))

theorem program_switch_risk {A : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) :
    law {w | switchChecks bundle dummy p w} ≤
      (1/(2 : ENNReal)^234) * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  let V := ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law
  let c := candidates bundle dummy
  let r := read bundle dummy
  have eqRate : FirstReadMissKernel.rate 4 8 ≤ 1/(2 : ENNReal)^240 := by
    unfold FirstReadMissKernel.rate
    rw [Nat.cast_ofNat]
    exact NativeGoldEqualityVectorLaw.production_rate
  have eqn : law {w | FirstReadMissKernel.Event (NativeGoldRelationCandidates.family c 4 8) p w} ≤ (1/(2 : ENNReal)^240)*V :=
    (program_equality_risk p dummy _ (NativeGoldRelationCandidates.family_size c (candidates_size bundle dummy) 4 8)).trans
      (mul_le_mul' eqRate le_rfl)
  have hidden : law {w | ∃ pos, NativeGoldRelationHidingKernel.Hazard p c ConstructedGoldPbsHidingKernel.rate pos w} ≤ (1/(2 : ENNReal)^240)*V :=
    ((CompletedFirstReadKernel.bound p _ _ (NativeGoldRelationHidingKernel.conditional p c (candidates_size bundle dummy) _)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' ConstructedGoldPbsHidingKernel.rate_le le_rfl)
  have tail : law {w | ∃ pos, NativeGoldRelationTailKernel.Hazard p c 8 ConstructedGoldPbsTailKernel.roundRate pos w} ≤ (1/(2 : ENNReal)^235)*V :=
    ((CompletedFirstReadKernel.bound p _ _ (NativeGoldRelationTailKernel.conditional p c (candidates_size bundle dummy) 8 _)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' ConstructedGoldPbsTailKernel.rate_le le_rfl)
  have row : law {w | FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family r 10 1 4) p w} ≤ (1/(2 : ENNReal)^255)*V :=
    ((FirstReadVectorKernel.bound _ _ (NativeGoldNttRowKernel.uniform r 10 1 4)
      (NativeGoldNttRowKernel.size r 10 1 4) p dummy).trans (selected_bytes_bound p _)).trans
      (mul_le_mul' NativeGoldNttRowKernel.production_rate le_rfl)
  have comp : law {w | ∃ pos, NativeGoldNttCompressionKernel.Hazard p r 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos w} ≤
      (1/(2 : ENNReal)^238)*V :=
    ((CompletedFirstReadKernel.bound p _ _ (NativeGoldNttCompressionKernel.conditional p r 8 4 _)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' NativeGoldNttCompressionKernel.production_rate le_rfl)
  have ntt := (measure_union_le _ _).trans (add_le_add row comp)
  have last := (measure_union_le _ _).trans (add_le_add tail ntt)
  have middle := (measure_union_le _ _).trans (add_le_add hidden last)
  apply ((measure_union_le _ _).trans (add_le_add eqn middle)).trans
  change 1/2^240*V + (1/2^240*V + (1/2^235*V + (1/2^255*V + 1/2^238*V))) ≤ (1/(2 : ENNReal)^234)*V
  rw [←add_mul,←add_mul,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def switchFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧
    ∃ n, switchChecks ctx.bundle dummy (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2

theorem external_switch_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | switchFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^234) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  apply lifetime_program_risk_on ctx key decode a coins _ (switchChecks ctx.bundle dummy) _ _
    (program_switch_risk ctx.bundle dummy)
  intro e n clean h
  apply switch_continued _ _ _ _ _ _ h
  exact fun other => clean ⟨n+1,Or.inr (Or.inr (Or.inr other))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier

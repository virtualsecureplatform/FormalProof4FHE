module
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundleExists
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMachineHistory
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsCalibratedSoundness
@[expose] public section
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMachineHistory
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldPbsExperiment (Reference)
open SecurityExperiment (History)
open MeasureTheory
noncomputable section
local instance : MeasurableSpace Outcome := ⊤

/-- The work recorded in the submission history is exactly the work charged
by the private-coin byte machine, including nonterminating executions. -/
theorem totalSteps_eq {M : Type} (bundle : Bundle) (a : Adversary M) (e : PrivateCoinReplay.Tape × InputIndexedOracle.World) :
    SecurityExperiment.totalSteps .attacker (history bundle a e) =
      PrivateCoinByteWork.lifetimeWork a.code a.publicData a.privateData e := by
  apply le_antisymm
  · apply iSup_le
    intro depth
    apply le_trans _ (le_iSup (fun f => PrivateCoinByteWork.prefixWork a.code a.publicData a.privateData f e) depth)
    have h := UnboundedHistorySecurity.prefixSteps_mono .attacker (history bundle a e)
      (show depth ≤ 2*depth+1 by omega)
    rw [prefix_steps] at h
    change (_ : ENNReal) ≤ ((result a depth e).1.work : ENNReal)
    exact_mod_cast h
  · apply iSup_le
    intro fuel
    apply le_trans _ (le_iSup (fun d => (SecurityExperiment.prefixSteps .attacker (history bundle a e) d : ENNReal)) (2*fuel+1))
    exact le_of_eq (by rw [prefix_steps]; rfl)

theorem expectedWorkSecurity_128 (M : Type) (bundle : Bundle) :
    SecurityExperiment.ExpectedWorkSecurity (Adversary M) (experiment bundle) Correct 128 := by
  intro a
  have meas := history_measurable bundle a
  unfold SecurityExperiment.falseAcceptance SecurityExperiment.expectedAttackerWork experiment
  rw [Measure.map_apply meas (UnboundedHistorySecurity.historyBad_measurable Correct),
    lintegral_map (by
      change Measurable (fun h : History Reference Output => ⨆ depth, (SecurityExperiment.prefixSteps .attacker h depth : ENNReal))
      exact Measurable.iSup (UnboundedHistorySecurity.prefixWork_measurable .attacker)) meas]
  apply le_trans (mul_le_mul_of_nonneg_left (measure_mono
    (t := {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle a.code a.publicData a.privateData e})
    (fun e bad => bad_covered bundle a e bad)) (by positivity))
  simp_rw [totalSteps_eq]
  exact ConstructedGoldPbsCalibratedSoundness.forged_work_128 a.coins M bundle a.code a.publicData a.privateData

/-- A valid application witness is the trace returned by the public PBS extractor. -/
def Extracts (ref : Reference) (output : Output) : Prop :=
  ∃ trace, CanonicalPBS.extract 8 5 ref.stride (by decide) ref.key ref.input output = some trace ∧
    CanonicalPBS.Relation 8 5 ref.stride (by decide) ref.key ref.input output trace

theorem expectedWorkSecurity_knowledge_128 (M : Type) (bundle : Bundle) :
    SecurityExperiment.ExpectedWorkSecurity (Adversary M) (experiment bundle) Extracts 128 := by
  have same : Extracts = Correct := by
    funext ref output
    exact propext ((CanonicalPBS.extraction_succeeds_iff 8 5 ref.stride (by decide) ref.key ref.input output).trans eq_comm)
  rw [same]
  exact expectedWorkSecurity_128 M bundle

/-- A concrete admitted four-role bundle has exactly 544 queries in each role. -/
theorem calibrated_544_work_128 (M : Type) :
    ∃ bundle : Bundle, (∀ i, (bundle.specification.roles i).queries.val = 544) ∧
      SecurityExperiment.ExpectedWorkSecurity (Adversary M) (experiment bundle) Correct 128 ∧
      SecurityExperiment.ExpectedWorkSecurity (Adversary M) (experiment bundle) Extracts 128 :=
  ⟨ClassicalGoldRoleBundleExists.witness,ClassicalGoldRoleBundleExists.witness_queries,
    expectedWorkSecurity_128 _ _,expectedWorkSecurity_knowledge_128 _ _⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMachineHistory

module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan
public import FormalProof4FHE.HasteBoots.WhirAcceptTransfer
public import FormalProof4FHE.HasteBoots.WhirSelectionBias

@[expose] public section
/-! Verify a transcript-selected assignment. Both phases read one world.
The exact probability charges only accepting logs with incorrect outputs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedVerifier
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirPbsAssignment (request)
open WhirLookupRegistration (monitor monitored)
open WhirAcceptTransfer (event flagged accepted)
open WhirLogSelection (Case failure)
noncomputable section

variable (pick : Program Fixed) (w : World)

def incorrect (f : Fixed) := f.claim.output ≠ WhirPbsRelation.result f.claim

def check (f : Fixed) : Program (Option Fixed) :=
  monitor (WhirStatement.verifier (compiled f)) fun _ o => o.map fun _ => f

def audit := OracleProgram.bind pick check

def wrong : Set World := {v | v ∈ WhirPbsCase.wrong (request (assignment (value pick v)))}

theorem calls :
    cost (audit pick) w ≤ cost pick w + 2 * (value pick w).base.budget := by
  unfold audit
  rw [charge]
  apply Nat.add_le_add_left
  unfold check cost
  rw [monitored]
  exact WhirStatement.calls (compiled (value pick w)) w

private theorem check_iff (f : Fixed) :
    (∃ a, value (check f) w = some a ∧ incorrect a) ↔
      w ∈ WhirPbsCase.wrong (request (assignment f)) := by
  change _ ↔ incorrect f ∧ (run (WhirStatement.verifier (compiled f)) (shared w)).run.1 ≠ none
  unfold value check
  rw [monitored]
  dsimp only
  cases (run (WhirStatement.verifier (compiled f)) (shared w)).run.1 <;> simp

theorem wrong_eq : wrong pick = event (audit pick) incorrect := by
  ext v
  change _ ↔ ∃ a, value (audit pick) v = some a ∧ incorrect a
  rw [audit,result,check_iff]
  rfl

theorem exact_risk :
    law (wrong pick) = ∑ t ∈ flagged (audit pick) incorrect, WhirPacketMass.weight t := by
  rw [wrong_eq,WhirAcceptTransfer.mass]
  exact Finset.sum_congr rfl fun _ _ => assignment_mass _ _

def joint : Program Case :=
  OracleProgram.bind pick fun f => .pure ((compiled f).withMode true)

theorem subset : wrong pick ⊆ failure (joint pick) := by
  intro v bad
  change v ∈ (value (joint pick) v).missed
  rw [joint,result]
  exact WhirStatement.subset _ (WhirPbsCase.subset (request (assignment (value pick v))) bad)

theorem transfer (μ : Measure World) (ρ : ENNReal) :
    μ (wrong pick) ≤ μ Set.univ * ρ * (1 / 2^80) + WhirSelectionBias.excess (joint pick) μ ρ :=
  (measure_mono (subset pick)).trans (WhirSelectionBias.transfer _ μ ρ)

theorem bytes (μ : Measure World) [IsProbabilityMeasure μ] :
    let cap := ∑ t ∈ flagged (audit pick) incorrect, WhirPacketMass.weight t
    μ (wrong pick) ≤ cap + WhirByteTransfer.loss μ (accepted (audit pick)) cap := by
  rw [← exact_risk,wrong_eq]
  exact WhirAcceptTransfer.bytes _ _ μ _ le_rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestSelectedVerifier

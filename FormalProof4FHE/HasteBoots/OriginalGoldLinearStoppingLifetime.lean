module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent
public import FormalProof4FHE.HasteBoots.OracleHistoryOuterBound
@[expose] public section

/-! One lifetime ledger for all original stopping witnesses at actual first
reads. Analysis completion adds no charge. The rate is paid only at eligible
original program positions; this observation ledger is not attacker work. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime
open ClassicalGoldRoleBundle (Bundle Stage)
open OriginalGoldLinearStoppingEvent (completedPrefix Hazard)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World law)
open OracleProgram (Program runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

def risk {A : Type} (bundle : Bundle) (stage : Stage) (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  if (CausalStreamExposure.firstRead OracleProgramMachine.step packet).isSome then OriginalGoldLinearStoppingLaw.rate bundle stage else 0

def totalCharge {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (world : World) : ENNReal :=
  ∑' position : ℕ, risk bundle stage (runPrefix position program world).run

theorem conditional {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest) (position : ℕ) (world : World) :
    (law[|{other | (completedPrefix program position other).run = (completedPrefix program position world).run}])
      {other | Hazard program bundle stage bits single dummy position other} ≤ risk bundle stage (runPrefix position program world).run := by
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | some input =>
    simpa only [risk,selected,Option.isSome_some,Bool.true_eq,ite_true] using
      OriginalGoldLinearStoppingEvent.conditional program bundle stage bits single dummy position world
  | none =>
    simp only [risk,selected,Option.isSome_none,Bool.false_eq_true,ite_false]
    have empty := NativeShakeProjection.conditional_event_congr
      (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)) world
      (Hazard program bundle stage bits single dummy position) (fun _ => False) (by
        intro other packet
        constructor
        · rintro ⟨⟨witness⟩,_,_⟩
          have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other packet
          have first := witness.first.selected
          rw [witness.atPosition,old,selected] at first
          contradiction
        · exact False.elim)
    rw [empty]
    simp only [Set.ofPred_false,measure_empty,le_refl]

theorem averaged {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest) (position : ℕ) :
    law {world | Hazard program bundle stage bits single dummy position world} ≤
      ∫⁻ world, risk bundle stage (runPrefix position program world).run ∂law :=
  OracleHistoryOuterBound.average (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program))
    _ (fun packet => risk bundle stage packet.1.1) (conditional program bundle stage bits single dummy position)

theorem lifetime {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest) :
    law {world | ∃ position, Hazard program bundle stage bits single dummy position world} ≤
      ∫⁻ world, totalCharge program bundle stage world ∂law := by
  have union : {world | ∃ position, Hazard program bundle stage bits single dummy position world} =
      ⋃ position : ℕ, {world | Hazard program bundle stage bits single dummy position world} := by
    ext world
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
  rw [union]
  calc
    _ ≤ ∑' position : ℕ, law {world | Hazard program bundle stage bits single dummy position world} := measure_iUnion_le _
    _ ≤ ∑' position : ℕ, ∫⁻ world, risk bundle stage (runPrefix position program world).run ∂law :=
      ENNReal.tsum_le_tsum (fun position => averaged program bundle stage bits single dummy position)
    _ = _ := (lintegral_tsum (fun position =>
      (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) (risk bundle stage)).aemeasurable)).symm

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime

module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkNative
public import FormalProof4FHE.HasteBoots.NativeProgramPrefix

@[expose] public section
/-! Public verification with exactly the original timeout, including rejection. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiFeedback
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirHonestParentChecked (verify accepted)
open WhirHonestWorkVerifier (log)
open WhirSharedMachine (shared)
open WhirHonestQueryRank (inputs)
open WhirHonestWorkFocus (relevant)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (a : Request) (w : World)

def check : Program Bool :=
  OracleProgram.bind (NativeProgramPrefix.take cap (verify r parse 9 a)) fun x =>
    .pure (decide (∃ z, x = .inr (some z)))

theorem response : value (check r parse a) w = true ↔ accepted r parse 9 a w := by
  unfold check
  rw [result]
  change decide (∃ z, value (NativeProgramPrefix.take cap (verify r parse 9 a)) w = .inr (some z)) = true ↔ _
  rw [decide_eq_true_eq]
  unfold value accepted WhirSharedMachine.history WhirRepresentative.step
  rw [NativeProgramPrefix.take_run,OracleProgramMachine.take_run]

theorem transcript :
    log (check r parse a) w = (log (verify r parse 9 a) w).take cap := by
  unfold check
  rw [WhirHonestWorkVerifier.append]
  change log _ w ++ [] = _
  rw [List.append_nil]
  unfold log
  rw [NativeProgramPrefix.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]

theorem limit : cost (check r parse a) w ≤ cap := by
  change (log _ w).length ≤ cap
  rw [transcript,List.length_take]
  exact min_le_left _ _

theorem trials (t : ℕ) :
    (inputs (relevant t) (log (check r parse a) w)).card ≤ 71 := by
  rw [transcript]
  exact (Finset.card_le_card (WhirHonestWorkEarly.subset _ _ _)).trans
    (WhirHonestWorkLimit.full w t r parse 9 a)

end
end FormalProof4FHE.HasteBoots.WhirMultiFeedback

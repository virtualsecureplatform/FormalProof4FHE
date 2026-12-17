module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMined

@[expose] public section
/-! Bound the two scalar failure events after adaptive selection on the shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestDrawSelector (Task)
open WhirHonestAdaptivePlan (value cost charge result)
open WhirHonestDrawRisk (good limit)
open WhirHonestCovered (Enough)
open WhirHonestChain (Nonces)
open WhirForkExecution (Check)
open WhirSharedMachine (shared history)
open WhirPreludeTrace (events)
open OracleProgram (Program)
noncomputable section

variable {X : Type} {n m k : ℕ} [NeZero k] (pr : Digest) (fuel cap : ℕ)
    (pick : Program X) (draw : X → Program (Task n m k)) (post : X → Check Nonces)

def risk (fuel cap k : ℕ) :=
  WhirHonestDrawSearch.risk fuel (limit fuel cap k) +
    (cap : ENNReal) * WhirHonestScalarLoss.loss fuel

def Covered (w : World) :=
  let x := value pick w
  good pr fuel w (value (draw x) w) ∧
    ∃ log, (events w (post x)).Sublist log ∧ Enough w log pr fuel

def Within (w : World) :=
  let x := value pick w
  cost pick w + cost (draw x) w ≤ cap ∧ cost pick w + cost (post x) w ≤ cap

private theorem includes (w : World) (size : cost (OracleProgram.bind pick post) w ≤ cap) :
    (events w (post (value pick w))).Sublist
      (history OracleProgramMachine.step cap (OracleProgram.bind pick post) w).2 := by
  unfold history events value
  rw [OracleProgramMachine.take_run,
    (WhirPrefixCongruence.prefix_data (OracleProgram.bind pick post) (shared w) _).1,
    List.take_of_length_le size,OracleProgram.run_bind,ObservationReplay.run_bind]
  exact List.sublist_append_right _ _

theorem bound (pos : 0 < fuel) :
    law {w | Within cap pick draw post w ∧ ¬ Covered pr fuel pick draw post w} ≤ risk fuel cap k := by
  have left := WhirHonestDrawRisk.bound pr fuel (OracleProgram.bind pick draw) cap pos
  have right := WhirHonestStageHistory.bound OracleProgramMachine.step
    (OracleProgram.bind pick post) pr fuel cap
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add left right))
  rintro w ⟨⟨first,last⟩,bad⟩
  by_cases ok : good pr fuel w (value (draw (value pick w)) w)
  · right
    by_contra outside
    have size : cost (OracleProgram.bind pick post) w ≤ cap := by rw [charge]; exact last
    exact bad ⟨ok,_,includes cap pick post w size,fun tag pre h ex => outside ⟨tag,pre,h,ex⟩⟩
  · left
    change cost (OracleProgram.bind pick draw) w ≤ cap ∧
      ¬ good pr fuel w (value (OracleProgram.bind pick draw) w)
    rw [charge,result]
    exact ⟨first,ok⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRisk

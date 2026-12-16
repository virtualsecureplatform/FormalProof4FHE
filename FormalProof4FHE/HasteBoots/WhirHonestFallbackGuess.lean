module
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackKeys
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
import all Init.Data.String.Defs

@[expose] public section
/-! Charge a single predicted scalar per fresh query across all jobs and prefixes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFallbackGuess
open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine
open WhirGoldFour WhirGamma WhirRowSearch
open NativeRootMessage (Digest)
open ObservationReplay MeasureTheory Finset
open WhirPriorScalars (rate)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open OracleProgram (Program)
open WhirHonestAdaptiveScalar (probe replayable result)
open WhirHonestFallbackKeys (Short fresh)
open WhirStageReader (Spec Message)
open scoped Classical
noncomputable section

variable {X S R : Type} (p : Program X) (q : ℕ) (step : S → Command S R) (start : S)
    (pr : Digest) (guess : X → K)

private theorem long (pre post : Input) (x : K) (w : World) (obs : List Observation)
    (done : completed pr firstTag pre post x (shared w) obs) :
    220 < (streamKey pr secondTag post).length := by
  rw [WhirRowReplay.key_length,(WhirGateLoop.receipt done).1]
  have h : 220 < WhirRowReplay.stride pr firstTag + (streamKey pr secondTag []).length := by
    change 220 < WhirRowReplay.stride 0 firstTag + (streamKey 0 secondTag []).length
    decide +kernel
  omega

private theorem singleton {A : Type} [Fintype A] (y : A)
    [DecidablePred (fun z => z = y)] : (univ.filter (fun z => z = y)).card ≤ 1 :=
  card_le_one.mpr fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

theorem charge (short : Short p) :
    ∃ e : Set World, law e ≤ rate q 1 ∧
      ∀ w ∉ e, (path p w).length ≤ q → ∀ (fuel m r : ℕ) (spec : Spec m r) (msg : Message spec),
        WhirStageAudit.Draws pr fuel spec msg w (history step q start w).2 →
        msg.out.second.2 ≠ guess (answer p w) := by
  obtain ⟨e,b,h⟩ := trials step start pr q secondTag
    (fun _ pre => probe p q (streamKey pr secondTag pre))
    (fun _ pre => replayable p q _)
    (fun _ pre w => WhirStoppedCache.safe OracleProgramMachine.step p q _ w)
    (fun _ t z => z = guess t) 1 (fun _ t => singleton (guess t))
  refine ⟨e,b,?_⟩
  intro w out le fuel m r spec msg draw
  obtain ⟨_,_,_,a,d⟩ := WhirStageExecution.receipts pr fuel _ _ _ _ _ draw.1
  have free := fresh p short w _ (long pr _ _ _ w _ a)
  exact h w out _ _ (completed_observed step start pr q d) _
    ⟨0,fun _ _ => result p q _ w le free⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFallbackGuess

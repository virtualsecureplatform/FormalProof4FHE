module
public import FormalProof4FHE.HasteBoots.WhirHonestStageHistory
public import FormalProof4FHE.HasteBoots.WhirHonestDraws

@[expose] public section
/-! A common exceptional set for exhausted scalar requests and a
zero gate multiplier, including streams exposed earlier in the log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawSearch
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared exposed)
open WhirGateReplay (rhoTag)
open WhirGamma (completed completed_observed trials)
open WhirParameters (goldExt4Size)
open WhirHonestScalarLoss (loss)
open WhirRowSearch (streamKey)
open scoped Classical
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World) (log : List Observation)

structure Safe : Prop where
  enough : ∀ tag pre, log.any (exposed (streamKey pr tag pre)) = true →
    ¬ WhirGateFailure.Exhausted pr fuel w tag pre
  nonzero : ∀ pre post, ¬ completed pr rhoTag pre post 0 (shared w) log

theorem restrict {small : List Observation} (ok : Safe pr fuel w log)
    (sub : small.Sublist log) : Safe pr fuel w small := by
  constructor
  · intro tag pre hit
    obtain ⟨o,mem,h⟩ := List.any_eq_true.mp hit
    exact ok.enough tag pre (List.any_eq_true.mpr ⟨o,sub.subset mem,h⟩)
  · rintro pre post ⟨f,st,eq,z,obs⟩
    exact ok.nonzero pre post ⟨f,st,eq,z,fun o h => sub.subset (obs o h)⟩

def risk (limit : ℕ) :=
  (limit : ENNReal) * loss fuel + (limit : ENNReal) * (1 / goldExt4Size)

private theorem singleton {F : Type} [Fintype F] [Zero F] [DecidablePred (fun z : F => z = 0)] :
    (Finset.univ.filter (fun z : F => z = 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have ex : x = 0 := (Finset.mem_filter.mp hx).2
  have ey : y = 0 := (Finset.mem_filter.mp hy).2
  exact ex.trans ey.symm

theorem bound {M A : Type} (step : M → OracleMachine.Command M A) (start : M) (limit : ℕ) :
    law {u | ¬ Safe pr fuel u (history step limit start u).2} ≤ risk fuel limit := by
  obtain ⟨exc,cost,good⟩ := trials step start pr limit rhoTag
    (fun _ _ _ => pure ()) (fun _ _ => ObservationReplay.pure_replay _)
    (fun _ _ _ => rfl) (fun _ _ z => z = 0) 1 (fun _ _ => singleton)
  refine (measure_mono ?_).trans ((measure_union_le
    (WhirHonestStageHistory.bad step start pr fuel limit) exc).trans
    (add_le_add (WhirHonestStageHistory.bound step start pr fuel limit) ?_))
  · intro u bad
    by_contra h
    apply bad
    constructor
    · exact fun tag pre hit out => h (.inl ⟨tag,pre,hit,out⟩)
    · intro pre post done
      exact good u (fun hx => h (.inr hx)) pre 0
        (completed_observed step start pr limit done) () ⟨0,fun _ _ => rfl⟩ rfl
  · simpa using cost

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawSearch

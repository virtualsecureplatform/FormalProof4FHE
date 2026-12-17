module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteVeil

@[expose] public section
/-! Avoid all main evaluation points for every exposed VEIL scalar, including reused requests. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteClear
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared)
open WhirGamma (completed completed_observed trials)
open WhirParameters (goldExt4Size)
open WhirHonestScalarLoss (loss)
open WhirGoldFour (K)
open WhirJointBatch (main)
open WhirHonestCovered (Returns Enough draw)
open WhirGroundQueries (answer)
open WhirVeilBatch (tag)
open WhirVeilWire (points)
open WhirForkExecution (scalar sampled)
open scoped Classical
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World) (log : List Observation)

structure Safe : Prop where
  enough : Enough w log pr fuel
  avoids : ∀ pre post z, completed pr tag pre post z (shared w) log → z ∉ Set.range main.xs

def risk (limit : ℕ) :=
  (limit : ENNReal) * loss fuel + (limit : ENNReal) * ((2^20 : ℕ) / (goldExt4Size : ENNReal))

private theorem size {F : Type} [Fintype F] {n : ℕ} (f : Fin n → F)
    [DecidablePred (fun z => z ∈ Set.range f)] :
    (Finset.univ.filter (fun z => z ∈ Set.range f)).card ≤ n := by
  have sub : (Finset.univ.filter (fun z => z ∈ Set.range f)) ⊆ Finset.univ.image f := by
    intro z hz
    obtain ⟨i,eq⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans
    (by rw [Finset.card_univ,Fintype.card_fin])

theorem bound {M A : Type} (step : M → OracleMachine.Command M A) (start : M) (limit : ℕ) :
    law {u | ¬ Safe pr fuel u (history step limit start u).2} ≤ risk fuel limit := by
  obtain ⟨exc,cost,good⟩ := trials step start pr limit tag
    (fun _ _ _ => pure ()) (fun _ _ => ObservationReplay.pure_replay _)
    (fun _ _ _ => rfl) (fun _ _ z => z ∈ Set.range main.xs) (2^20) (fun _ _ => @size K _ (2^20) main.xs (fun _ => Classical.propDecidable _))
  refine (measure_mono ?_).trans ((measure_union_le
    (WhirHonestStageHistory.bad step start pr fuel limit) exc).trans
    (add_le_add (WhirHonestStageHistory.bound step start pr fuel limit) cost))
  intro u bad
  by_contra h
  apply bad
  constructor
  · exact fun label pre hit out => h (.inl ⟨label,pre,hit,out⟩)
  · intro pre post z done
    exact good u (fun hx => h (.inr hx)) pre z
      (completed_observed step start pr limit done) () ⟨0,fun _ _ => rfl⟩

theorem clear (pos : 0 < fuel) (ok : Safe pr fuel w log) (pre key : Input) :
    Returns w log (scalar pr fuel tag pre) (fun x =>
      answer (scalar pr fuel tag pre) w = some x ∧ ∀ i, x.2 - points key i ≠ 0) := by
  intro sub
  obtain ⟨x,hit,_⟩ := draw w log pr fuel pos ok.enough tag pre sub
  refine ⟨x,hit,hit,?_⟩
  intro i zero
  exact ok.avoids pre x.1 x.2 (sampled pr fuel ⟨hit,sub⟩)
    ⟨WhirVeilWire.cell key i,(sub_eq_zero.mp zero).symm⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteClear

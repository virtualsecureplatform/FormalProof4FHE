module
public import FormalProof4FHE.HasteBoots.WhirStoppedCache
import all FormalProof4FHE.HasteBoots.WhirStoppedCache
public import FormalProof4FHE.HasteBoots.WhirPooledVolume
public import FormalProof4FHE.HasteBoots.WhirKeyCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledScalar
open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine WhirMultiProof
open WhirMerkleCache WhirGoldFour WhirGamma WhirRowSearch
open NativeRootMessage (Digest)
open ObservationReplay MeasureTheory Finset
open scoped Classical
open WhirStoppedCache
open WhirPooledVolume (volume)
noncomputable section

variable {S R : Type} (step : S → Command S R) (start : S) (q : ℕ)

open WhirPriorScalars (Request View Ready scan scan_replay scan_safe rate)
variable {r : ℕ} (profile : Digest) (tag : Input) (plan : Fin r → Request)

theorem charge (bad : Input → Cache → View r → K → Prop)
    (E : ℕ) (small : ∀ pre c v, (univ.filter (bad pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ volume step start q * ((E : ENNReal) / WhirParameters.goldExt4Size) ∧
      ∀ u ∉ exc, ∀ pre post z, completed profile tag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v →
          ¬ bad pre (frozenCache step start q (streamKey profile tag pre) u) v z := by
  have rp (f pre) : Replayable (readPast step start q profile tag plan f pre) := by
    apply bind_replay (inspect_replay step start q _)
    intro c
    exact bind_replay (scan_replay profile f pre plan) (fun _ => pure_replay _)
  have free (f pre u) : CausalStreamExposure.seen
      (readPast step start q profile tag plan f pre u).run.2 (streamKey profile tag pre) = false := by
    simp only [readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],safe,scan_safe,Bool.false_or]
  obtain ⟨e,b,h⟩ := WhirPooledVolume.trials step start profile q tag _ rp free (fun pre v => bad pre v.1 v.2)
    E (fun pre v => small pre v.1 v.2)
  refine ⟨e,b,?_⟩
  intro u out pre post z done v ready
  apply h u out pre z (completed_observed step start profile q done)
    (frozenCache step start q (streamKey profile tag pre) u,v)
  obtain ⟨N,hN⟩ := WhirPriorScalars.stable profile pre plan u v ready
  refine ⟨N,fun f hf => ?_⟩
  simp only [readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,hN f hf]
  rfl

open WhirKeyCache
variable (pr ctx : Digest) (d : Selectors)

theorem decoded {r : ℕ} (tag : Input) (plan : Fin r → Request)
    (bad : Input → Decoded → View r → K → Prop)
    (E : ℕ) (small : ∀ pre c v, (univ.filter (bad pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ volume step start q * ((E : ENNReal) / WhirParameters.goldExt4Size) ∧
      ∀ u ∉ exc, Stable step start q pr ctx d u → ∀ pre post z,
        WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready pr pre plan u v →
          ¬ bad pre (decode pr ctx d (streamKey pr tag pre) (cache step start q u)) v z := by
  obtain ⟨exc,sz,ok⟩ := charge step start q pr tag plan
    (fun pre c => bad pre (decode pr ctx d (streamKey pr tag pre) c)) E
    (fun pre _ v => small pre _ v)
  refine ⟨exc,sz,?_⟩
  intro u out stable pre post z done v ready
  rw [← stable _ (WhirGamma.completed_observed step start pr q done).1]
  exact ok u out pre post z done v ready

end
end FormalProof4FHE.HasteBoots.WhirPooledScalar

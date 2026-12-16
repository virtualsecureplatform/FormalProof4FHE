module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowTrials
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar

@[expose] public section
/-! Replay side information on the full history while bounding fresh scalar
opportunities by the cost of the suffix. The full-history case is retained. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowScalar
open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine WhirMultiProof
open WhirMerkleCache WhirGoldFour WhirGamma WhirRowSearch
open NativeRootMessage (Digest)
open ObservationReplay MeasureTheory Finset
open WhirPriorScalars (Request View Ready rate)
open WhirStoppedCache (before frozenCache readPast)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open OracleProgram (Program)
open scoped Classical
noncomputable section

open WhirHonestAdaptiveScalar (probe replayable result observe)
open WhirHonestWindowTrials (Window)
open WhirParameters (goldExt4Size)
variable {X : Type} (p : Program X) (q b : ℕ) {S R V : Type}
    (step : S → Command S R) (start : S) (pr : Digest)

def Fits (u : World) := b = q ∨ Window p q b step start u

private theorem after (tag : Input) (inspect : ℕ → Input → World → Execution V)
    (certified : ∀ f pre, Replayable (inspect f pre))
    (safe : ∀ f pre u, CausalStreamExposure.seen (inspect f pre u).run.2 (streamKey pr tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ (b : ENNReal) * ((E : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, Fits p q b step start u → (path p u).length ≤ q →
        ∀ pre z, streamKey pr tag pre ∉ keys (path p u) →
        observed step start pr q tag pre u z →
        ∀ v, (∃ n, ∀ f ≥ n, (inspect f pre u).run.1 = v) → ¬ test pre v z := by
  by_cases eq : b = q
  · subst b
    obtain ⟨e,cost,ok⟩ := trials step start pr q tag inspect certified safe test E small
    exact ⟨e,cost,fun u out _ _ pre z _ seen => ok u out pre z seen⟩
  obtain ⟨e,cost,ok⟩ := WhirHonestWindowTrials.trials p q b step start pr tag inspect certified safe test E small
  exact ⟨e,cost,fun u out fit le => ok u out le (fit.resolve_left eq)⟩

variable (tag : Input) (r : X → ℕ) (plan : ∀ x, Fin (r x) → Request)

theorem charge (bad : ∀ x, Input → Cache → View (r x) → K → Prop)
    (E : ℕ) (small : ∀ x pre c v, (univ.filter (bad x pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ rate b E ∧
      ∀ u ∉ exc, Fits p q b step start u → (path p u).length ≤ q → ∀ pre post z,
        streamKey pr tag pre ∉ keys (path p u) →
        completed pr tag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready pr pre (plan (answer p u)) u v →
          ¬ bad (answer p u) pre (frozenCache step start q (streamKey pr tag pre) u) v z := by
  have rp (f pre) : Replayable (observe p q step start pr tag r plan f pre) := by
    apply bind_replay (replayable p q _)
    intro x
    refine bind_replay ?_ (fun _ => pure_replay _)
    apply bind_replay (WhirStoppedCache.inspect_replay step start q _)
    intro c
    exact bind_replay (WhirPriorScalars.scan_replay pr f pre (plan x)) (fun _ => pure_replay _)
  have free (f pre u) : CausalStreamExposure.seen
      (observe p q step start pr tag r plan f pre u).run.2 (streamKey pr tag pre) = false := by
    have safe (key) : CausalStreamExposure.seen (probe p q key u).run.2 key = false :=
      WhirStoppedCache.safe OracleProgramMachine.step p q key u
    have append (l t x) : CausalStreamExposure.seen (l ++ t) x =
        (CausalStreamExposure.seen l x || CausalStreamExposure.seen t x) := by
      simp [CausalStreamExposure.seen]
    simp only [observe,readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,
      List.append_nil,append,safe,WhirStoppedCache.safe,WhirPriorScalars.scan_safe,Bool.false_or]
  obtain ⟨e,b,h⟩ := after p q b step start pr tag _ rp free (fun pre v => bad v.1 pre v.2.1 v.2.2)
    E (fun pre v => small v.1 pre v.2.1 v.2.2)
  refine ⟨e,b,?_⟩
  intro u out fit le pre post z fresh done v ready
  apply h u out fit le pre z fresh (completed_observed step start pr q done)
    ⟨answer p u,frozenCache step start q (streamKey pr tag pre) u,v⟩
  obtain ⟨N,hN⟩ := WhirPriorScalars.stable pr pre _ u v ready
  refine ⟨N,fun f hf => ?_⟩
  simp only [observe,readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
  rw [result p q _ u le fresh,hN f hf]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowScalar

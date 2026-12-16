module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarFreeze
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar

@[expose] public section
/-! Charge a scalar read with both the job and the cache chosen during one run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarReader
open OracleProgram (Program)
open OracleProgramMachine (step)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirPreludeCases (tape)
open WhirRowSearch (streamKey)
open WhirSharedMachine (seen first first_observation)
open WhirMerkleCache (keys cut)
open WhirScalarRoots (Reads price)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Safe targets extWord)
open WhirMerkleCache (cache)
open WhirProbeCache (Matches)
open WhirSharedMachine (history shared)
open WhirCacheAgreement (oldAt risk)
open WhirGamma (completed)
open scoped Classical
open WhirHonestAdaptiveScalar (probe replayable result)
open WhirPriorScalars (Request View Ready rate scan scan_replay scan_safe)
open WhirGoldFour (K)
open WhirScalarRoots (value inspect)
open ObservationReplay
noncomputable section


variable {X Y A : Type} (p : Program X) (f : X → Program Y)

variable (q : ℕ) (pr : Digest) (tag : Input) {n : ℕ}

variable (r : X → Cache → ℕ) (plan : ∀ x c, Fin (r x c) → Request)
    (read : ∀ x c, Input → View (r x c) → A)

def observe (fuel : ℕ) (pre : Input) (u : World) : Execution A := do
  let x ← probe p q (streamKey pr tag pre) u
  inspect step (OracleProgram.bind p f) q pr tag (r x) (plan x) (read x) fuel pre u

theorem charge (limited : ∀ x pre, Reads n (fun c => value pr (r x) (plan x) (read x) c pre))
    (test : Input → A → K → Prop) (E : ℕ)
    (small : ∀ pre a, (univ.filter (test pre a)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ price q n + rate q E ∧
      ∀ u ∉ exc, (path p u).length ≤ q → ∀ pre post z, streamKey pr tag pre ∉ keys (path p u) →
        completed pr tag pre post z (shared u) (history step q (OracleProgram.bind p f) u).2 →
        let c := cache step (OracleProgram.bind p f) q u
        let x := answer p u
        ∀ v, Ready pr pre (plan x c) u v → ¬ test pre (read x c pre v) z := by
  let joint := OracleProgram.bind p f
  have rp (a pre) : Replayable (observe p f q pr tag r plan read a pre) := by
    apply bind_replay (replayable p q _)
    intro x
    apply bind_replay (WhirStoppedCache.inspect_replay step joint q _)
    intro c
    exact bind_replay (scan_replay pr a pre _) (fun _ => pure_replay _)
  have free (a pre u) : CausalStreamExposure.seen
      (observe p f q pr tag r plan read a pre u).run.2 (streamKey pr tag pre) = false := by
    have safe (key) : CausalStreamExposure.seen (probe p q key u).run.2 key = false :=
      WhirStoppedCache.safe step p q key u
    have append (l t x) : CausalStreamExposure.seen (l ++ t) x =
        (CausalStreamExposure.seen l x || CausalStreamExposure.seen t x) := by
      simp [CausalStreamExposure.seen]
    simp only [observe,inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,
      List.append_nil,append,safe,WhirStoppedCache.safe,scan_safe,Bool.false_or]
  obtain ⟨e,se,he⟩ := WhirHonestScalarFreeze.fixed p f q pr tag
    (fun x => value pr (r x) (plan x) (read x)) limited
  obtain ⟨g,sg,hg⟩ := WhirGamma.trials step joint pr q tag _ rp free test E small
  refine ⟨WhirTotalView.bad ∪ (e ∪ g),(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans (add_le_add se sg)
  intro u out le pre post z fresh done c x v ready
  let old := oldAt step joint q pr tag pre u
  have eq := congrFun (he u (fun h => out (.inr (.inl h))) pre post z fresh done) u
  change value pr (r x) (plan x) (read x) old pre u = read x c pre (WhirTotalView.view pr pre (plan x c) u) at eq
  rw [WhirMainInitial.recovered pr ready] at eq
  rw [← eq]
  apply hg u (fun h => out (.inr (.inr h))) pre z (WhirGamma.completed_observed step joint pr q done)
  obtain ⟨N,hN⟩ := WhirPriorScalars.stable pr pre (plan x old) u _
    (WhirTotalView.ready pr pre (plan x old) u (fun h => out (.inl h)))
  refine ⟨N,fun a ha => ?_⟩
  simp only [observe,inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
  rw [result p q _ u le fresh]
  change read x old pre (scan pr a pre (plan x old) u).run.1 = _
  rw [hN a ha]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarReader

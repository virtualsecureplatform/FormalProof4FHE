module
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackGuess
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
public import FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion
import all Init.Data.String.Defs

@[expose] public section
/-! Use only the reciprocal candidates selected by the commitment queries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedPool
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRetry (label)
open WhirRowSearch (streamKey)
open WhirSharedMachine (history shared)
open WhirGamma (trials completed_observed)
open WhirHonestRetryInspect (inspect certified safe recovered)
open WhirHonestAdaptiveScalar (probe replayable result)
open WhirHonestFallbackKeys (Short fresh)
open WhirHonestPaddingCandidates (Pool test small)
open WhirHonestRetryRisk (risk)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open ObservationReplay
open OracleProgram (Program)
open scoped Classical
noncomputable section

variable {X S A : Type} (p : Program X) (q : ℕ)
    (step : S → OracleMachine.Command S A) (start : S) (pr : Digest) (pool : X → Pool)

private def read (f : ℕ) (xs : Input) (w : World) : Execution (X × K) := do
  let x ← probe p q (streamKey pr (label false) xs) w
  let y ← inspect pr 0 f xs w
  return (x,y)

private theorem certifiedRead (f : ℕ) (xs : Input) : Replayable (read p q pr f xs) :=
  bind_replay (replayable p q _) (fun _ =>
    bind_replay (certified pr 0 f xs) (fun _ => pure_replay _))

private theorem safeRead (f : ℕ) (xs : Input) (w : World) :
    CausalStreamExposure.seen (read p q pr f xs w).run.2 (streamKey pr (label false) xs) = false := by
  have h (key) : CausalStreamExposure.seen (probe p q key w).run.2 key = false :=
    WhirStoppedCache.safe OracleProgramMachine.step p q key w
  have append (l t x) : CausalStreamExposure.seen (l ++ t) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen t x) := by
    simp [CausalStreamExposure.seen]
  simp only [read,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,
    List.append_nil,append,h,safe,Bool.false_or]

private theorem long (a xs : Input)
    (sz : xs.length = a.length + WhirHonestRetryPosition.distance pr 0) :
    220 < (streamKey pr (label false) xs).length := by
  rw [WhirRowReplay.key_length,sz]
  have h : 220 < WhirHonestRetryPosition.distance pr 0 + (streamKey pr (label false) []).length := by
    change 220 < WhirHonestRetryPosition.distance 0 0 + (streamKey 0 (label false) []).length
    decide +kernel
  omega

theorem reciprocal (short : Short p) (len : ∀ w, (path p w).length ≤ q)
    (E : ℕ) (bound : ∀ x, (pool x).card ≤ E) :
    law {w | w ∈ WhirHonestPaddingRisk.bad step start pr q 1 (pool (answer p w))} ≤
      risk q 1 E := by
  obtain ⟨e,se,he⟩ := trials step start pr q (label false) (read p q pr)
    (certifiedRead p q pr) (safeRead p q pr)
    (fun _ t => test (pool t.1) t.2) E (fun _ t => (small _ _).trans (bound t.1))
  unfold risk
  rw [Nat.cast_one,one_mul]
  refine (measure_mono ?_).trans se
  rintro w ⟨y,z,⟨i,a,b,xs,post,first,sub,sz,last⟩,bad⟩
  have zero : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  rw [zero] at sz
  have free := fresh p short w _ (long pr a xs sz)
  obtain ⟨n,earlier⟩ := recovered pr 0 first sub sz
  by_contra out
  refine he w out xs z (completed_observed step start pr q last) (answer p w,y) ⟨n,?_⟩ bad
  intro f hf
  simp only [read,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,
    result p q _ w (len w) free,earlier f hf]

theorem charge (short : Short p) (len : ∀ w, (path p w).length ≤ q)
    (E : ℕ) (bound : ∀ x, (pool x).card ≤ E) (fuel : ℕ) :
    law {w | w ∈ WhirHonestSampleCompletion.exceptionSet step start q
      (pool (answer p w)) pr 1 fuel} ≤ risk q 1 E + (q : ENNReal) * WhirHonestScalarLoss.loss fuel :=
  (measure_union_le _ _).trans (add_le_add (reciprocal p q step start pr pool short len E bound)
    (WhirHonestStageHistory.bound step start pr fuel q))

end
end FormalProof4FHE.HasteBoots.WhirHonestSelectedPool

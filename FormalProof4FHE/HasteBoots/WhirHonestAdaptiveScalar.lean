module
public import FormalProof4FHE.HasteBoots.WhirHonestJointPlan
public import FormalProof4FHE.HasteBoots.WhirLiftFreeze

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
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

variable {X : Type} (p : Program X) (q : ℕ)

section
open OracleProgramMachine (step)

/-- Stop before the target key even on branches that would inspect it.
The fallback is fixed independently of the sampled world. -/
def probe (key : Input) (u : World) : Execution X :=
  let h := (past step p (before step p q key u) u).run
  WriterT.mk (h.1.elim (fun _ => answer p (fun _ => 0)) id,h.2)

private theorem replayable (key : Input) : Replayable (probe p q key) := by
  constructor
  · intro u
    exact (replay step p _).truthful u
  intro u v h
  let i := before step p q key u
  have eq := (replay step p i).replay u v h
  have he : before step p q key v = i := cut_stable step p _ q i u v eq le_rfl
  simp only [probe,WriterT.run_mk,he]
  rw [eq]

private theorem result (key : Input) (u : World) (le : (path p u).length ≤ q)
    (fresh : key ∉ keys (path p u)) : (probe p q key u).run.1 = answer p u := by
  have eq : before step p q key u = q := by
    refine (cut_le step p _ q u).eq_or_lt.resolve_right fun lt => ?_
    have atCut (stop : ℕ → ((Program X ⊕ X) × List Observation) → Prop)
        (h : cut step p stop q u < q) :
        stop (cut step p stop q u) (history step (cut step p stop q u) p u) :=
      (Nat.find_spec (exists_cut step p stop q u)).resolve_left h.ne
    have hit := atCut (fun _ h => first step h = some key) lt
    have seenKey := WhirLiftFreeze.observed step p q u ⟨_,lt⟩ key hit
    apply fresh
    have log : (history step q p u).2 = path p u := by
      rw [history,OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
      exact List.take_of_length_le le
    rw [← log]
    exact (mem_keys _ _).mpr seenKey
  have done : (history step q p u).1 = .inr (answer p u) :=
    (WhirPrefixCongruence.done q _).mpr ⟨le,rfl⟩
  simp only [probe,WriterT.run_mk,past,eq,done,Sum.elim_inr,id_eq]
end

variable {S R : Type} (step : S → Command S R) (start : S) (pr : Digest) (tag : Input)
    (r : X → ℕ) (plan : ∀ x, Fin (r x) → Request)

def observe (f : ℕ) (pre : Input) (u : World) : Execution (Σ x, Cache × View (r x)) := do
  let x ← probe p q (streamKey pr tag pre) u
  let b ← readPast step start q pr tag (plan x) f pre u
  return ⟨x,b⟩

/-- The selector, prior scalar requests and bad set can all depend on preparation.
Only freshness of the particular completed key on this execution is required. -/
theorem charge (bad : ∀ x, Input → Cache → View (r x) → K → Prop)
    (E : ℕ) (small : ∀ x pre c v, (univ.filter (bad x pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
      ∀ u ∉ exc, (path p u).length ≤ q → ∀ pre post z,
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
  obtain ⟨e,b,h⟩ := trials step start pr q tag _ rp free (fun pre v => bad v.1 pre v.2.1 v.2.2)
    E (fun pre v => small v.1 pre v.2.1 v.2.2)
  refine ⟨e,b,?_⟩
  intro u out le pre post z fresh done v ready
  apply h u out pre z (completed_observed step start pr q done)
    ⟨answer p u,frozenCache step start q (streamKey pr tag pre) u,v⟩
  obtain ⟨N,hN⟩ := WhirPriorScalars.stable pr pre _ u v ready
  refine ⟨N,fun f hf => ?_⟩
  simp only [observe,readPast,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
  rw [result p q _ u le fresh,hN f hf]
  rfl

open WhirKeyCache (Selectors Stable Decoded decode)
open OracleProgramMachine (step)

/-- Transfer the one joint query budget to a branch with the same realized log. -/
theorem decoded {A : Type} (joint : Program A) (branch : X → Program A)
    (ctx : Digest) (sel : X → Selectors)
    (bad : ∀ x, Input → Decoded → View (r x) → K → Prop)
    (E : ℕ) (small : ∀ x pre c v, (univ.filter (bad x pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
      ∀ u ∉ exc, (path p u).length ≤ q →
        let x := answer p u
        path (branch x) u = path joint u →
        Stable OracleProgramMachine.step (branch x) q pr ctx (sel x) u →
        ∀ pre post z, streamKey pr tag pre ∉ keys (path p u) →
        completed pr tag pre post z (shared u) (history OracleProgramMachine.step q (branch x) u).2 →
        ∀ v, Ready pr pre (plan x) u v →
          ¬ bad x pre (decode pr ctx (sel x) (streamKey pr tag pre)
            (cache OracleProgramMachine.step (branch x) q u)) v z := by
  obtain ⟨e,b,h⟩ := charge p q OracleProgramMachine.step joint pr tag r plan
    (fun x pre c => bad x pre (decode pr ctx (sel x) (streamKey pr tag pre) c))
    E (fun x pre _ v => small x pre _ v)
  refine ⟨e,b,?_⟩
  intro u out le x eq stable pre post z fresh done v ready
  rw [← stable _ (completed_observed OracleProgramMachine.step (branch x) pr q done).1,
    WhirPrefixCongruence.frozen q eq]
  rw [WhirPrefixCongruence.logs q eq] at done
  exact h u out le pre post z fresh done v ready


open WhirGkrTrials (Reader Covers)

/-- Choose a reader by running the selector only until its first request
for the protected key. The stopped selector and reader are both replayable. -/
private def chooseReader {b d : ℕ} (pick : X → Reader pr tag b d) : Reader pr tag b d where
  read f pre u := do
    let x ← probe p q (streamKey pr tag pre) u
    (pick x).read f pre u
  replay f pre := bind_replay (replayable p q _) (fun x => (pick x).replay f pre)
  safe := by
    intro f pre u
    have safe (key) : CausalStreamExposure.seen (probe p q key u).run.2 key = false :=
      WhirStoppedCache.safe OracleProgramMachine.step p q key u
    have append (l t x) : CausalStreamExposure.seen (l ++ t) x =
        (CausalStreamExposure.seen l x || CausalStreamExposure.seen t x) := by
      simp [CausalStreamExposure.seen]
    simp only [ObservationReplay.run_bind,append,safe,WhirGkrTrials.Reader.safe,Bool.false_or]

theorem readerTrials {b d : ℕ} (pick : X → Reader pr tag b d) :
    ∃ exc : Set World, law exc ≤ WhirGkrTrials.cost q b d ∧
      ∀ u ∉ exc, (path p u).length ≤ q → ∀ pre post z,
        streamKey pr tag pre ∉ keys (path p u) →
        completed pr tag pre post z (shared u) (history step q start u).2 →
        ∀ bad, Covers pr (pick (answer p u)) u pre bad → ¬ bad z := by
  obtain ⟨e,se,he⟩ := WhirGkrTrials.trials step start pr q (chooseReader p q pr tag pick)
  refine ⟨e,se,?_⟩
  rintro u out le pre post z fresh done bad ⟨xs,⟨n,stable⟩,i,hi⟩
  apply he u out pre post z done bad
  refine ⟨xs,⟨n,?_⟩,i,hi⟩
  intro f hf
  simp only [chooseReader,ObservationReplay.run_bind,result p q _ u le fresh]
  exact stable f hf

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar

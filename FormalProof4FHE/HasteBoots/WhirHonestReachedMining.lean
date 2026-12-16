module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedSeed
public import FormalProof4FHE.HasteBoots.WhirHonestMining

@[expose] public section
/-! A logged first trial suffices to apply the reached-seed guarantee. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedMining
open WhirHonestMining (win winner cap program)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys keyOf)
open InputIndexedOracle NativeTranscript
open WhirGroundQueries (answer mine find)
open WhirJointQueries (Seed Nonce seedPhase afterNonce)
open WhirHonestDraw (Valid queries accepted)
open WhirProofRounds (Queries request draw)
open WhirForkExecution (next Check)
open WhirHonestCovered (Returns done read requestCost)
open WhirHonestStageRisk (seqCost)
open NativeBabyBearLookupLogBudget (Entries)
open WhirSharedMachine (shared)
open OracleProgram (run)
noncomputable section

variable (g batches : ℕ) (tr : Transcript) (w : World)

variable (log : List Observation)

def Ready := 0 < batches ∧ WhirHonestReachedSeed.Good g (cap g batches) w log

private theorem firstTrial (pos : 0 < batches)
    (sub : (run (request (win g batches tr)) (shared w)).run.2.Sublist log) :
    WhirPowRetries.cycle (seedPhase tr w).run.1 0 ∈ keys log := by
  have h : (path (win g batches tr) w).Sublist log := by
    simpa only [request,OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,
      CanonicalTranscriptSampler.run_pure,List.append_nil,path] using sub
  rw [win,WhirGroundQueries.trace_eq] at h
  apply (h.filterMap keyOf).subset
  rw [List.filterMap_append,List.mem_append]
  right
  have nz : 0 < cap g batches := by unfold cap; positivity
  cases e : cap g batches with
  | zero => omega
  | succ n =>
    rw [find]
    unfold path
    rw [OracleProgram.run,ObservationReplay.run_bind]
    simp only [ObservationReplay.hash,WriterT.run_mk,List.singleton_append,
      List.filterMap_cons,keyOf,List.length_ofFn]
    exact List.mem_cons_self

theorem valid (ok : Ready g batches w log)
    (sub : (run (request (win g batches tr)) (shared w)).run.2.Sublist log) :
    let n := winner (answer (win g batches tr) w)
    n.val < cap g batches ∧ Valid w tr n g := by
  have hit : (answer (win g batches tr) w).2 ≠ none := by
    intro h
    exact ok.2 (seedPhase tr w).run.1 (challenge_length _ _ _ _) (WhirGroundQueries.nonce 0)
      (firstTrial g batches tr w log ok.1 sub)
      ((WhirGroundQueries.failed g tr _ w).mp h)
  obtain ⟨n,h⟩ := Option.ne_none_iff_exists'.mp hit
  dsimp only [winner]
  rw [h]
  exact WhirGroundQueries.valid g tr _ w n h

variable (bits num : ℕ)

theorem generated (log : List Observation) (ok : Ready g batches w log) :
    Returns w log (program g batches tr bits num) (fun r =>
      r.1.val < cap g batches ∧ answer (draw tr r.1 g bits num) w = some r.2) := by
  have checked : Returns w log (request (win g batches tr)) (fun s =>
      answer (win g batches tr) w = s ∧ (winner s).val < cap g batches ∧
        Valid w tr (winner s) g) :=
    fun sub => ⟨_,WhirHonestDraw.read w _,rfl,valid g batches tr w log ok sub⟩
  unfold program
  apply WhirHonestCovered.seq w log checked
  rintro s ⟨rfl,h⟩
  apply WhirHonestCovered.seq w log (read _ _ _)
  rintro x rfl
  apply done
  refine ⟨h.1,?_⟩
  rw [accepted w _ _ _ _ _ h.2]
  have seed : (answer (win g batches tr) w).1 = (seedPhase tr w).run.1 := by
    rw [win,WhirGroundQueries.answer_eq]
  rw [seed]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedMining

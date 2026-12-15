module
public import FormalProof4FHE.HasteBoots.WhirHonestCovered

@[expose] public section
/-! A bounded first-winning nonce and the subsequent query list.
The same exceptional set covers every adaptively supplied transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMining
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

def cap := 2^g * batches

def win := mine g tr (cap g batches)

def winner (s : Seed × Option Nonce) := s.2.getD 0

def Good := w ∉ WhirPowRetries.any_seed g (cap g batches)

theorem valid (ok : Good g batches w) :
    let n := winner (answer (win g batches tr) w)
    n.val < cap g batches ∧ Valid w tr n g := by
  have hit : (answer (win g batches tr) w).2 ≠ none := by
    intro h
    exact ok ⟨(seedPhase tr w).run.1,challenge_length _ _ _ _,
      (WhirGroundQueries.failed g tr _ w).mp h⟩
  obtain ⟨n,h⟩ := Option.ne_none_iff_exists'.mp hit
  dsimp only [winner]
  rw [h]
  exact WhirGroundQueries.valid g tr _ w n h

private theorem hashCost {A : Type} (x : Input) (next : NativeRootMessage.Digest → OracleProgram.Program A)
    (n : ℕ) (h : Entries (next (sha512 w x)) w n) : Entries (.hash x next) w (n+1) := by
  unfold Entries at *
  simp only [OracleProgram.run,ObservationReplay.hash,ObservationReplay.run_bind,
    WriterT.run_mk,List.singleton_append,List.length_cons]
  omega

private theorem costFind (s : Seed) (q i : ℕ) : Entries (find g s q i) w q := by
  induction q generalizing i with
  | zero => exact Entries.pure _ _ _
  | succ q ih =>
    rw [find]
    apply hashCost
    split
    · exact Entries.pure _ _ _
    · exact ih _

theorem cost : Entries (win g batches tr) w (2 + cap g batches) := by
  unfold win mine
  apply Entries.bind
  · exact le_rfl
  · apply Entries.bind _ _ _ (cap g batches) 0
    · exact costFind _ _ _ _ _
    · exact Entries.pure _ _ _

variable (bits num : ℕ)

def program : Check (Nonce × Queries) :=
  next (request (win g batches tr)) fun s =>
  let n := winner s
  next (request (NativeTranscriptProgram.challengeBytes (afterNonce s.1 n)
    (utf8 "WHIR coset queries v1") (num*8))) fun x =>
    .pure (some (n,⟨s.1,NativeIndexRequest.ordered (2^bits) num x.1,x.2⟩))

theorem generated (log : List Observation) (ok : Good g batches w) :
    Returns w log (program g batches tr bits num) (fun r =>
      r.1.val < cap g batches ∧ answer (draw tr r.1 g bits num) w = some r.2) := by
  unfold program
  apply WhirHonestCovered.seq w log (read _ _ _)
  rintro s rfl
  apply WhirHonestCovered.seq w log (read _ _ _)
  rintro x rfl
  apply done
  have h := valid g batches tr w ok
  refine ⟨h.1,?_⟩
  rw [accepted w _ _ _ _ _ h.2]
  have seed : (answer (win g batches tr) w).1 = (seedPhase tr w).run.1 := by
    rw [win,WhirGroundQueries.answer_eq]
  rw [seed]
  rfl

theorem budget : Entries (program g batches tr bits num) w ((2 + cap g batches) + (2 + 0)) := by
  unfold program
  apply seqCost w (requestCost w (cost g batches tr w))
  intro s
  apply seqCost w
  · apply requestCost
    exact le_rfl
  · exact fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestMining

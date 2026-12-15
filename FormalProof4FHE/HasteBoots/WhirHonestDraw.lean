module
public import FormalProof4FHE.HasteBoots.WhirHonestRound

@[expose] public section
/-! Compute the query list directly from the world. The only rejection
inside draw is the nonce check on the seed derived from this transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDraw
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirGroundQueries (answer)
open WhirForkExecution (Check next scalar)
open WhirProofRounds (request Queries draw exchange Message Reply key afterPoint)
open WhirJointQueries (Nonce afterNonce powInput seedPhase positions)
open WhirMachinePrefixes (powPass)
open WhirOodBinding (pointTag)
open WhirSharedSumcheck (gammaTag)
open WhirGateFailure (Exhausted exhausted failed_next)
open scoped Classical
noncomputable section

variable {A B : Type} (w : World)

theorem bind (p : Check A) (f : A → Check B) :
    answer (next p f) w = (answer p w).bind (fun x => answer (f x) w) := by
  unfold next answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases (OracleProgram.run p (shared w)).run.1 <;> rfl

theorem read (p : OracleProgram.Program A) :
    answer (request p) w = some (OracleProgram.run p (shared w)).run.1 := by
  unfold answer request
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  rfl

variable (tr : Transcript) (nonce : Nonce) (g bits num : ℕ)

def Valid := powPass (2^(24-g)) (block w (powInput (seedPhase tr w).run.1 nonce) 0 64)

def queries : Queries :=
  let s := (seedPhase tr w).run.1
  ⟨s,positions s nonce bits num w,
    (challengeBytes w (afterNonce s nonce) (utf8 "WHIR coset queries v1") (num*8)).run.1.2⟩

theorem evaluate :
    answer (draw tr nonce g bits num) w =
      if Valid w tr nonce g then some (queries w tr nonce bits num) else none := by
  have hash (x : Input) : answer (WhirProofProgram.hash x) w = some (block w x 0 64) := rfl
  rw [draw,bind,read,Option.bind_some,bind,hash,Option.bind_some]
  unfold WhirProofProgram.ensure
  split
  next ok =>
    rw [ite_eq_left (show Valid w tr nonce g from ok),bind,read,Option.bind_some]
    rfl
  next bad =>
    rw [ite_eq_right (show ¬ Valid w tr nonce g from bad)]
    rfl

theorem accepted (ok : Valid w tr nonce g) :
    answer (draw tr nonce g bits num) w = some (queries w tr nonce bits num) := by
  rw [evaluate,ite_eq_left ok]

variable (pr : Digest) (round fuel : ℕ) (msg : Message) (pre : Input)

def Failure :=
  Exhausted pr fuel w pointTag (key round msg pre) ∨
  ∃ z, answer (scalar pr fuel pointTag (key round msg pre)) w = some z ∧
    let start := afterPoint pr round msg z.1
    (¬ Valid w start msg.nonce g ∨
      Exhausted pr fuel w gammaTag (queries w start msg.nonce bits num).post.input)

theorem failed :
    answer (exchange pr round fuel bits num g msg pre) w = none ↔
      Failure w g bits num pr round fuel msg pre := by
  rw [exchange,failed_next,exhausted,Failure]
  apply or_congr Iff.rfl
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  dsimp only
  rw [bind,evaluate]
  split
  next valid =>
    rw [Option.bind_some,failed_next,exhausted]
    simp [valid,answer,OracleProgram.run]
  next bad => simp [bad]

end
end FormalProof4FHE.HasteBoots.WhirHonestDraw

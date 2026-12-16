module
public import FormalProof4FHE.HasteBoots.WhirHonestCosetSearch
public import FormalProof4FHE.HasteBoots.WhirSequentialQueries

@[expose] public section
/-! Between state collection and mining the verifier can run a branching
sequence of framed appends, challenge draws and checkpoints. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCosetSteps
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNonceScope (Separated coset)
open WhirHonestPhaseReplay (collect)
open WhirHonestCosetSearch (search selected result history)
open WhirGroundQueries (answer unused answer_eq)
open WhirJointQueries (Seed Nonce queryInput)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
open WhirSequentialQueries (Steps program start safe later)
open OracleProgram (Program)
open WhirSharedMachine (shared)
noncomputable section

private theorem front (x y : Input) (h : x.head? = some 0) :
    (x ++ y).head? = some 0 := by
  cases x with
  | nil => cases h
  | cons => exact h

private theorem preserves (steps : Steps) (tr : Transcript) (w : World)
    (h : tr.input.head? = some 0) :
    (answer (program steps tr) w).input.head? = some 0 := by
  induction steps generalizing tr with
  | finish => exact h
  | append label msg tail ih => exact ih _ (front _ _ h)
  | draw label n next ih =>
    unfold answer
    rw [program,OracleProgram.run_bind,ObservationReplay.run_bind,
      NativeTranscriptProgram.run_challengeBytes]
    exact ih _ _ (front _ _ (front _ _ h))
  | checkpoint next ih =>
    unfold answer
    rw [program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact ih _ _ h

variable {A : Type} (p : Program A) (steps : A → Steps)
    (protocol : A → Input) (profile : A → Digest)

def prepare := collect p fun a => start (steps a) (protocol a) (profile a)

private theorem before (ok : Separated p) (w : World) (n : Nonce) (t : ℕ) :
    let r := prepare p steps protocol profile
    queryInput (WhirJointQueries.seedPhase (answer r w).2 w).run.1 n t ∉ keys (path r w) := by
  let a := answer p w
  let b := start (steps a) (protocol a) (profile a)
  have eq : (answer (prepare p steps protocol profile) w).2 = answer b w := by
    unfold prepare collect answer
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
      ObservationReplay.run_bind]
    rfl
  have log : path (prepare p steps protocol profile) w = path p w ++ path b w := by
    simp only [prepare,collect,b,a,path,answer,OracleProgram.run_bind,ObservationReplay.run_bind,
      OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  dsimp only
  rw [eq,log,keys,List.filterMap_append,List.mem_append]
  rintro (old | new)
  · have first : (answer b w).input.head? = some 0 :=
      preserves (steps a) (NativeTranscript.new (protocol a) (profile a)) w rfl
    exact coset ok w (answer b w) first n t old
  · exact (not_lt_of_ge (later (answer b w) w n t))
      ((safe (steps a) (protocol a) (profile a) w).2 _ new).2

variable (difficulty fuel : A × Transcript → Seed → ℕ)

def run := search (prepare p steps protocol profile) Prod.snd difficulty fuel

theorem fresh (ok : Separated p) (w : World) (n : Nonce) (t : ℕ) :
    let r := run p steps protocol profile difficulty fuel
    queryInput (answer r w).2.1 n t ∉ keys (path r w) := by
  dsimp only [run]
  rw [result,history,keys,List.filterMap_append,List.mem_append]
  unfold selected
  dsimp only
  rintro (old | new)
  · rw [answer_eq] at old
    exact before p steps protocol profile ok w n t old
  · exact unused _ _ _ t w n new

end
end FormalProof4FHE.HasteBoots.WhirHonestCosetSteps

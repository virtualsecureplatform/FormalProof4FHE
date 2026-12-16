module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceState
public import FormalProof4FHE.HasteBoots.WhirGroundLaw

@[expose] public section
/-! After a recorded prefix the actual seed may determine both difficulty
and fuel. The returned nonce is the first winner, including all earlier misses. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCosetSearch
open InputIndexedOracle NativeTranscript
open WhirHonestNonceScope (Separated coset)
open WhirHonestPhaseReplay (collect)
open WhirGroundQueries (answer mine seedProgram seeded unused answer_eq trace_eq)
open WhirJointQueries (Seed seedPhase Nonce queryInput)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
open OracleProgram (Program)
noncomputable section

private theorem splitResult {A B : Type} (p : Program A) (f : A → Program B) (w : World) :
    answer (collect p f) w = (answer p w,answer (f (answer p w)) w) := by
  unfold collect answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  rfl

private theorem splitPath {A B : Type} (p : Program A) (f : A → Program B) (w : World) :
    path (collect p f) w = path p w ++ path (f (answer p w)) w := by
  simp only [collect,path,answer,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]

variable {A : Type} (p : Program A) (tr : A → Transcript)
    (difficulty fuel : A → Seed → ℕ)

def search := collect p fun a => collect (seedProgram (tr a)) fun s =>
  WhirGroundQueries.find (difficulty a s) s (fuel a s) 0

def selected (w : World) :=
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  mine (difficulty a s) (tr a) (fuel a s)

theorem result (w : World) :
    answer (search p tr difficulty fuel) w =
      (answer p w,answer (selected p tr difficulty fuel w) w) := by
  simp only [search,splitResult,seeded,selected,answer_eq]

theorem history (w : World) :
    path (search p tr difficulty fuel) w =
      path p w ++ path (selected p tr difficulty fuel w) w := by
  simp only [search,splitPath,seeded,selected,trace_eq]

theorem fresh (ok : Separated p) (start : ∀ a, (tr a).input.head? = some 0)
    (w : World) (n : Nonce) (t : ℕ) :
    queryInput (answer (search p tr difficulty fuel) w).2.1 n t ∉
      keys (path (search p tr difficulty fuel) w) := by
  rw [result,history,keys,List.filterMap_append,List.mem_append]
  unfold selected
  dsimp only
  rintro (old | new)
  · rw [answer_eq] at old
    exact coset ok w (tr (answer p w)) (start _) n t old
  · exact unused _ _ _ t w n new

end
end FormalProof4FHE.HasteBoots.WhirHonestCosetSearch

module
public import FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair

@[expose] public section
/-! Postprocess the two lookup results without changing the oracle
commands or retry policy. Failed and successful histories are preserved. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup monitor monitored)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestProducerPair (generate output)
open WhirHonestDenominatorPair (Pair GoodPair Safe exact_pair)
open WhirHonestRetries (ValidPadding)
open WhirHonestLoop (Run)
open WhirForkExecution (Check)
open WhirGkrLayout (Chain)
open WhirDeltaExecution (Built)
open WhirOtp (Memory)
open WhirStageReader (Spec)
open WhirPreludeTrace (events)
open WhirGroundQueries (answer)
open scoped Classical
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (a : Memory) (u : Recipe l z s t n m k)
    (h : Fields i k) (v : Fin 4 → Digest) (b : Chain s n m) (d : Chain t n m)

def keep (out : Pair s t n m) := if GoodPair a u out then some out else none

def checked : Check (Pair s t n m) :=
  monitor (generate pr fuel attempts a u h v b d) fun _ out => out.bind (keep a u)

variable {w : World} {obs : List Observation} {lx ly : Built}

theorem history (world : World) :
    events world (checked pr fuel attempts a u h v b d) =
      events world (generate pr fuel attempts a u h v b d) := by
  rw [events,checked,monitored]
  rfl

theorem exact_run (out : Pair s t n m) :
    Run w (checked pr fuel attempts a u h v b d) out obs ↔
      Run w (generate pr fuel attempts a u h v b d) out obs ∧ GoodPair a u out := by
  unfold Run checked
  rw [monitored]
  generalize (OracleProgram.run (generate pr fuel attempts a u h v b d)
    (WhirSharedMachine.shared w)).run = result
  rcases result with ⟨_|y,log⟩
  · simp
    intro e
    cases e
  · by_cases ok : GoodPair a u y
    · simp [keep,ok]
      intro eq
      cases eq
      exact ok
    · simp [keep,ok]
      constructor
      · intro eq
        cases eq
      · rintro ⟨eq,hg⟩
        cases eq
        exact (ok hg).elim

theorem recipe_run :
    Run w (checked pr fuel attempts a u h v b d) (output u lx ly) obs ↔
      Run w (generate pr fuel attempts a u h v b d) (output u lx ly) obs ∧ Safe u := by
  rw [exact_run]
  exact and_congr_right fun run => exact_pair pr fuel attempts a u h v b d run

theorem unchanged (bl : ValidPadding (left u)) (dr : ValidPadding (right u)) :
    Run w (checked pr fuel attempts a u h v b d) (output u lx ly) obs ↔
      Run w (generate pr fuel attempts a u h v b d) (output u lx ly) obs :=
  recipe_run _ _ _ _ _ _ _ _ _ |>.trans
    (and_iff_left (WhirHonestDenominatorPair.automatic u bl dr))

end
end FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer

module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSelect

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionStageView

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirStageExecution (Trace coefficients)
open WhirStageReader (Spec Message)
open WhirStageWire (rowFrame crossFrame)
open WhirHonestPayload (Source values cross)
open WhirHonestStageSampler (Plan generate rhs)
open WhirHonestLoop (Run)
open WhirOtp (Memory)
open WhirGamma (firstTag secondTag)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
open WhirHonestPhaseReplay (exec Log)
open WhirForkExecution (Check scalar next)
open WhirGoldFour (K)
noncomputable section
variable {r : ℕ} (pr : Digest) (a : Memory)

/-- Only the row data, challenge trace and resulting frames participate
in sampling. The reader's later use of the batch does not affect them. -/
def program {cfg : Spec 0 r} (s : Plan cfg) : Check (Trace r) :=
  next (scalar pr 9 tag (s.head ++ rowFrame cfg.shape (values cfg.book s.src a))) fun x =>
  next (scalar pr 9 betaTag (x.1 ++ crossFrame cfg.shape (cross cfg.book s.src a x.2))) fun y =>
  next (coefficients pr 9 r (y.1 ++ s.middle x.2 y.2)) fun t =>
  let z := rhs cfg a s x.2 y.2 t
  next (scalar pr 9 firstTag (t.post ++ s.suffix x.2 y.2 t z)) fun first =>
  next (scalar pr 9 secondTag first.1) fun second =>
  .pure (some ⟨x,y,t,first,second⟩)

theorem step {A B C : Type} (p : Check A) (f : A → Check B) (g : A → Check C)
    (w : World) (h : ∀ a, (exec (f a) w).2 = (exec (g a) w).2) :
    (exec (next p f) w).2 = (exec (next p g) w).2 := by
  unfold exec next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind]
  dsimp only
  split
  · exact congrArg (_ ++ ·) (h _)
  · rfl

def props {A B : Type} (w : World) (p : Check A) (q : Check B) (f : A → B) :=
  (exec q w).1 = (exec p w).1.map f ∧ (exec p w).2 = (exec q w).2

theorem bind {A B C : Type} {w : World} (p : Check A) (f : A → Check B) (g : A → Check C)
    {h : B → C} (same : ∀ a, props w (f a) (g a) h) : props w (next p f) (next p g) h := by
  refine ⟨?_,step p f g w (fun a => (same a).2)⟩
  unfold exec next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind]
  dsimp only
  split
  · exact (same _).1
  · rfl

theorem projected {cfg : Spec 0 r} (s : Plan cfg) (w : World) :
    props w (generate cfg pr 9 a s) (program pr a s) Message.out := by
  unfold generate program
  apply bind
  intro x
  apply bind
  intro y
  apply bind
  intro t
  apply bind
  intro first
  apply bind
  intro second
  exact ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionStageView

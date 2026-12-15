module
public import FormalProof4FHE.HasteBoots.WhirHonestStageSampler

@[expose] public section
/-! Failure of the stage sampler is exactly exhaustion on a scalar
request reached by the actual earlier draws. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageFailure
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirStageReader (Spec)
open WhirStageWire (rowFrame crossFrame)
open WhirHonestStageSampler (Plan rhs generate)
open WhirHonestPayload (values cross)
open WhirStageExecution (coefficients)
open WhirForkExecution (scalar)
open WhirHonestLoop (Run)
open WhirGroundQueries (answer)
open WhirGateFailure (Exhausted exhausted failed_next)
open WhirGamma (firstTag secondTag)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
open WhirRowSearch (multiLabel)
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World)

def Stalled : ℕ → Input → Prop
  | 0, _ => False
  | n+1, pre => Exhausted pr fuel w multiLabel pre ∨
    ∃ x, answer (scalar pr fuel multiLabel pre) w = some x ∧ Stalled n x.1

theorem stalled (n : ℕ) (pre : Input) :
    answer (coefficients pr fuel n pre) w = none ↔ Stalled pr fuel w n pre := by
  induction n generalizing pre with
  | zero => simp [coefficients,Stalled,answer,OracleProgram.run]
  | succ n ih =>
    rw [coefficients,Stalled,failed_next]
    simp only [failed_next,exhausted,ih]
    simp [answer,OracleProgram.run]

variable {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : Plan cfg)

def Failure :=
  let first := s.head ++ rowFrame cfg.shape (values cfg.book s.src a)
  Exhausted pr fuel w tag first ∨
  ∃ x, answer (scalar pr fuel tag first) w = some x ∧
    let second := x.1 ++ crossFrame cfg.shape (cross cfg.book s.src a x.2)
    (Exhausted pr fuel w betaTag second ∨
    ∃ y, answer (scalar pr fuel betaTag second) w = some y ∧
      let pre := y.1 ++ s.middle x.2 y.2
      (Stalled pr fuel w r pre ∨
      ∃ t, answer (coefficients pr fuel r pre) w = some t ∧
        let post := t.post ++ s.suffix x.2 y.2 t (rhs cfg a s x.2 y.2 t)
        (Exhausted pr fuel w firstTag post ∨
        ∃ z, answer (scalar pr fuel firstTag post) w = some z ∧
          Exhausted pr fuel w secondTag z.1)))

theorem failed : answer (generate cfg pr fuel a s) w = none ↔ Failure pr fuel w cfg a s := by
  simp only [generate,failed_next,exhausted,stalled,Failure]
  simp [answer,OracleProgram.run]

theorem success :
    (∃ msg log, Run w (generate cfg pr fuel a s) msg log) ↔ ¬ Failure pr fuel w cfg a s := by
  rw [← failed]
  unfold Run answer
  generalize (OracleProgram.run (generate cfg pr fuel a s) (WhirSharedMachine.shared w)).run = res
  rcases res with ⟨_|x,log⟩ <;> simp
  · intro _ _ he
    cases he
  · exact ⟨x,log,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageFailure

module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionStageView

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionStageViewPair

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

open WhirNativeFractionStageView (props program projected)
open WhirHonestStagePair (both)
variable {r' : ℕ}

theorem pair {A B C D : Type} {w : World} {p : Check A} {q : Check B}
    {p' : Check C} {q' : Check D} {f : A → C} {g : B → D}
    (one : props w p p' f) (two : props w q q' g) :
    props w
      (next p fun a => next q fun b => .pure (some (a,b)))
      (next p' fun c => next q' fun d => .pure (some (c,d))) (Prod.map f g) := by
  obtain ⟨l,r⟩ := one
  obtain ⟨s,t⟩ := two
  unfold props
  unfold exec next at *
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,l,r]
  cases (OracleProgram.run p (WhirSharedMachine.shared w)).run.1
  · exact ⟨rfl,rfl⟩
  simp only [Option.map_some,OracleProgram.run_bind,ObservationReplay.run_bind,s,t]
  cases (OracleProgram.run q (WhirSharedMachine.shared w)).run.1 <;> exact ⟨rfl,rfl⟩

def sample {l : Spec 0 r} {h : Spec 0 r'} (x : Plan l) (y : Plan h) :=
  next (program pr a x) fun u => next (program pr a y) fun v => .pure (some (u,v))

theorem viewed {l : Spec 0 r} {h : Spec 0 r'} (x : Plan l) (y : Plan h) (w : World) :
    props w (both pr 9 a x y) (sample pr a x y) (Prod.map Message.out Message.out) :=
  pair (projected pr a x w) (projected pr a y w)

theorem recover {A B : Type} {w : World} {p : Check A} {q : Check B} {f : A → B}
    (same : props w p q f) {l : Log} {out : B} (h : Run w q out l) :
    ∃ x, Run w p x l ∧ f x = out := by
  have a := same.1
  have b := same.2
  change exec q w = (some out,l) at h
  rw [h] at a b
  cases eq : (exec p w).1 with
  | none => rw [eq] at a; cases a
  | some x =>
    rw [eq] at a
    exact ⟨x,Prod.ext eq b,(Option.some.inj a).symm⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionStageViewPair

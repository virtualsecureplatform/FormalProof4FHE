module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionQuadTraffic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionQuadReplay
open WhirSharedSumcheck (State honest endpoints boolean alphaTag horner fold folds)
open WhirGoldFour (K)
open InputIndexedOracle (World Input)
open WhirNativeFractionMeter (Traffic blocks Log)
open WhirConcreteV13Profile (profile)
open WhirHonestLoop (Run join pure_run)
open WhirHonestExecute (input poly generate)
open WhirHonestQuadratic (program)
open WhirProofLoop (execute advance Record post challenges)
open WhirPublicRounds (values)
open WhirForkExecution (scalar)
noncomputable section

variable (w : World) (r : ℕ) {s : State K} {j : ℕ} {a : Input} {log : Log}

open WhirNativeFractionQuadTraffic (fixed)
open WhirProofProgram (ensure)
open WhirGroundQueries (answer)
variable {h : ℕ} {pre : Input}

structure Replay (s : State K) (j : ℕ) (a : Input) (out : WhirHonestExecute.Result h) (ls : Log) : Prop where
  generated : Run w (program profile r 9 h s j a) out ls
  accepted : Run w (execute profile r 9 h out.1 j a s.sigma) out.2 ls
  writer : generate w profile r 9 h s j a = some out

def empty : WhirHonestExecute.Result 0 := (Fin.elim0,Fin.elim0)

theorem start : Replay w r s j a empty [] := ⟨rfl,rfl,rfl⟩

def cons (s : State K) (p : Input × K) (u : WhirHonestExecute.Result h) : WhirHonestExecute.Result (h+1) :=
  (Fin.cons (poly s) u.1,Fin.cons p u.2)

theorem step {p : Input × K} {out : WhirHonestExecute.Result h} {ls : Log}
    (even : 2*(s.size/2) = s.size) (ok : s.Correct)
    (read : Run w (scalar profile 9 alphaTag (input r s j a)) p log)
    (tail : Replay w r (s.next (values (poly s)) p.2) (j+1) p.1 out ls) :
    Replay w r s j a (cons s p out) (log ++ ls) := by
  have check : boolean (values (poly s)) = s.sigma := by
    rw [WhirHonestExecute.decoded,endpoints,even]
    exact ok
  have hit : answer (scalar profile 9 alphaTag (input r s j a)) w = some p :=
    congrArg Prod.fst read
  refine ⟨?_,?_,?_⟩
  · rw [program]
    have pair := tail.generated
    rw [← List.append_nil ls]
    exact join read (join pair (pure_run _ _))
  · simp only [cons,execute,Fin.cons_zero,Fin.tail_cons,ensure,check,ite_true]
    rw [← List.append_nil ls]
    exact join read (join tail.accepted (pure_run _ _))
  · rw [generate,hit,Option.bind_some,tail.writer]
    rfl

theorem resultingRow (s : State K) (out : WhirHonestExecute.Result h) :
    (advance h out.1 out.2 s).row = folds (List.ofFn (challenges out.2)) s.row := by
  induction h generalizing s with
  | zero => simp [advance,folds]
  | succ h ih =>
    rw [advance,List.ofFn_succ,folds]
    exact ih _ (Fin.tail out.1,Fin.tail out.2)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionQuadReplay

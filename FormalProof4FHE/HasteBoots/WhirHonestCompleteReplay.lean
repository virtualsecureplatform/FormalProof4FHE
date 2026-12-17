module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderSound

@[expose] public section
/-! Replay through eta and all WHIR rounds in the final parent verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteReplay
open InputIndexedOracle NativeTranscript
open WhirHonestAdaptivePlan (cost value charge result)
open WhirHonestParentReplay (respond agrees)
open WhirHonestParentPrice (bound)
open WhirRepresentative (step empty setup)
open WhirConcreteDomain (geometry)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirForkPath (Public)
open WhirHonestInstall (Accepted)
open WhirHonestLoop (Run)
open WhirSharedMachine (shared)
open NativeRootMessage (Digest)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pow18 : Bool) (pr : Digest) (pub : Public n m k)
  (fuel : ℕ) (a : Parent) (p : Wire k) (o : Output k) (w : World)

abbrev aux := setup pr pub bound (empty (geometry pow18))

def tail := WhirRepresentative.run pr pub bound fuel (empty (geometry pow18)) a p o

theorem replay (ref : Public n m k) (log : List Observation) (tr : WhirContinuation.Trace)
    (ok : Accepted pr pub a p o fuel w log (aux pow18 pr ref) p.proof tr) :
    value (respond pow18 pr pub bound fuel a p) w = some (a,p,o) ∧
    cost (respond pow18 pr pub bound fuel a p) w =
      log.length + cost (tail pow18 pr pub fuel a p o) w := by
  have h : Run w (WhirForkVerifier.verify pr pub a p fuel) o log := ok.1
  have t : value (tail pow18 pr pub fuel a p o) w = some tr := by
    unfold tail
    rw [WhirHonestJointOod.same_run pr bound (geometry pow18) pub ref]
    exact ok.2.1
  have x : value (WhirForkVerifier.verify pr pub a p fuel) w = some o := congrArg Prod.fst h
  have y : cost (WhirForkVerifier.verify pr pub a p fuel) w = log.length :=
    congrArg (fun z => z.2.length) h
  unfold respond WhirForkExecution.next
  unfold tail at t ⊢
  simp only [charge,result,x,y,t]
  constructor <;> rfl

theorem complete (ref : Public n m k) (log : List Observation) (tr : WhirContinuation.Trace)
    (ok : Accepted pr pub a p o fuel w log (aux pow18 pr ref) p.proof tr)
    (other : Public n m k) (eq : agrees other pub a) :
    value (respond pow18 pr other bound fuel a p) w = some (a,p,o) ∧
    cost (respond pow18 pr other bound fuel a p) w =
      log.length + cost (tail pow18 pr pub fuel a p o) w := by
  rw [WhirHonestParentReplay.same _ _ _ _ _ _ _ _ eq]
  exact replay _ _ _ _ _ _ _ _ ref _ _ ok

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteReplay

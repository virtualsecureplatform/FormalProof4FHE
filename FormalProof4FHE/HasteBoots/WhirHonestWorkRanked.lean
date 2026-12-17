module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkKernel
public import FormalProof4FHE.HasteBoots.WhirHonestWorkChain

@[expose] public section
/-! A separate trial allowance for the joint parent proof. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkRanked
open WhirHonestWorkTrials (Within)
open WhirHonestWorkKernel (gates)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkExecution (Check)
open WhirRepresentative (step empty)
open WhirSharedMachine (history)
open WhirConcreteDomain (geometry)
open WhirHonestParentKernel (run valid)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (initialState suffix)
open WhirAuxMask (readRoot readClaim read_root read_claim)
noncomputable section

def risk (pow18 : Bool) (q n t : ℕ) :=
  WhirHonestWindowBridge.directBudget q q n +
    (WhirHonestWorkRecovery.overhead q + WhirHonestAdaptiveRounds.price t (if pow18 then 18 else 17))

variable {n m k : ℕ} [NeZero k] (pow18 : Bool) (pr : Digest) (pub : Public n m k)
  (q fuel : ℕ) (produce : Check (Parent × Wire k))

set_option maxHeartbeats 1800000 in
theorem machine (t : ℕ) (hq : q ≤ 2^128 + 2^48) :
    ∃ e : Set World, law e ≤ risk pow18 q n t ∧ ∀ w ∉ e,
      Within q (run pow18 pr pub q fuel produce) t w →
      ∀ a p o, (history (step k) q (run pow18 pr pub q fuel produce) w).1 =
        .inr (some (a,p,o)) → valid pub a := by
  let z := geometry pow18
  let prep : OracleProgram.Program Unit := .pure ()
  let plan : Unit → WhirHonestJointPlan.Setup n m k (if pow18 then 18 else 17) :=
    fun _ => ⟨pub,z,fuel,produce⟩
  have fresh : WhirHonestScalarScope.Fresh prep pr := by
    intro w x h
    cases h
  obtain ⟨f,sf,hf⟩ := WhirHonestWorkChain.direct prep plan pr pub.ctx q z t fresh hq
  obtain ⟨e,se,he⟩ := gates pow18 pr pub q fuel produce
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w out lim a p o done
  exact he w (fun h => out (.inl h)) a p o done (hf w (fun h => out (.inr h)) lim a p o done).1

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkRanked

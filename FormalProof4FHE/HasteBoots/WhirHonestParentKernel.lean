module
public import FormalProof4FHE.HasteBoots.WhirHonestJointSelection

@[expose] public section
/-! One public circuit rule per parent. The entire wire producer may query the shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentKernel
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirForkExecution (Check)
open WhirRepresentative (step empty)
open WhirSharedMachine (history)
open WhirConcreteDomain (geometry)
open WhirPbsRelation (Claim Registered result)
open WhirHonestWideChain (price)
noncomputable section

def risk (pow18 : Bool) (q n : ℕ) :=
  WhirGateTransfer.budget q n + WhirCacheAgreement.risk q + price q (if pow18 then 18 else 17)

variable {n m k : ℕ} [NeZero k] (pow18 : Bool) (pr : Digest) (pub : Public n m k)
  (q fuel : ℕ) (produce : Check (Parent × Wire k))

abbrev run := WhirRepresentative.program pr pub q fuel produce (empty (geometry pow18))

def valid (a : Parent) := ∀ x : Claim, Registered (pub.circuit a) x → x.output = result x

set_option maxHeartbeats 1800000 in
theorem machine (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ risk pow18 q n ∧ ∀ w ∉ e,
      ∀ a p o, (history (step k) q (run pow18 pr pub q fuel produce) w).1 =
        .inr (some (a,p,o)) → valid pub a := by
  let z := geometry pow18
  let prep : OracleProgram.Program Unit := .pure ()
  let plan : Unit → WhirHonestJointPlan.Setup n m k (if pow18 then 18 else 17) :=
    fun _ => ⟨pub,z,fuel,produce⟩
  have fresh : WhirHonestScalarScope.Fresh prep pr := by
    intro w x h
    cases h
  obtain ⟨f,sf,hf⟩ := WhirHonestWideChain.direct prep plan pr pub.ctx q z fresh
  let l := WhirNonceOffsets.initial pr pub
  let cfg := WhirDynamicSchedule.build pr l
    (WhirHistorySchedule.schedule (WhirActiveSchedule.readers k (empty z)) pr pub l (step k) q)
  let tail := fun a p o => WhirForkExecution.next
    (WhirRepresentative.run pr pub q fuel (empty z) a p o) fun _ => .pure (some ())
  obtain ⟨e,se,he⟩ := WhirForkVerifier.machine pr pub q produce fuel tail
    (WhirContinuation.markers pub.ctx) cfg hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w out a p o hit x reg
  have opening := (hf w (fun h => out (.inr h)) a p o hit).1
  obtain ⟨_,ext,_,_,zero,gates⟩ := he w (fun h => out (.inl h)) a p o hit (.inr opening)
  exact WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩ reg

end
end FormalProof4FHE.HasteBoots.WhirHonestParentKernel

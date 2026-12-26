module
import all FormalProof4FHE.HasteBoots.WhirDynamicLifetime

namespace FormalProof4FHE.HasteBoots.DynamicAudit
open InputIndexedOracle MeasureTheory
open WhirDynamicScript
open WhirDynamicGame
open WhirDynamicSecurity (experiment realize)
open WhirDynamicLifetime (protectedRun)
open WhirMultiComplete (Job)
open WhirHonestStreamDesign (Request)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicJoint (reserve)
open scoped Classical
noncomputable section

variable (t : Trusted) (c : Context)
    (slot : Fin 2 ↪ (Fin 1 → Byte)) (salt : Salt ↪ (Fin 32 → Byte))

example : Nonempty (Salt ↪ (Fin 32 → Byte)) := by
  refine ⟨(Fintype.equivOfCardEq ?_).toEmbedding⟩
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rfl

example (j : Job) (s : Salt) (p : WhirMultiRegistration.Public) (a : Request)
    (wrong : ¬ WhirDynamicBinding.matchesPair t j a) (u : Slot) :
    decideReply t c u (some (j,s,p)) (.submit a) = bit false := by
  rw [decideReply,ite_eq_right wrong]

/-- Probe a future slot, choose a second job from the first verdict,
switch to that decoder, then use its verdict back at the first one. -/
def switchBack (p : OracleProgram.Program Input) (first : Job)
    (second : Reply → Reply → Job) (plan : Plan) (make : Reply → Reply → Request) : Game 2 :=
  .step 1 (.query 0 true p) fun probe =>
  .step 0 (.register first plan) fun a =>
  .step 0 (.submit (make probe a)) fun b =>
  .step 1 (.register (second probe b) plan) fun d =>
  .step 1 (.submit (make b d)) fun e =>
  .step 0 (.submit (make a e)) fun _ => .stop

example (g : Game 2) (limit : Fin 2 → ℕ) (budget : reserve limit ≤ 2^50) :
    experiment 2 {x | ¬ protectedRun t c (realize slot salt x) g (fun _ => none) limit} ≤
      ((2^50 : ℕ) : ENNReal) / 2^128 :=
  WhirDynamicLifetime.security t c slot salt g limit _ budget

example (p : OracleProgram.Program Input) (first : Job) (second : Reply → Reply → Job)
    (plan : Plan) (make : Reply → Reply → Request) :
    experiment 2 (realize slot salt ⁻¹' WhirDynamicTrace.bad t c
      (switchBack p first second plan make) (fun _ => 2^47-3)) ≤ 1 / 2^80 :=
  WhirDynamicSecurity.lifetime slot salt t c _ _ (by simp [reserve])

example {n : ℕ} (i : Fin n) (w : ℕ) (bill : Fin n → ℕ) :
    ∑ l, WhirDynamicTrace.debit i w bill l = w + ∑ l, bill l :=
  WhirDynamicTrace.total i w bill

example (j : Job) (w : World) :
    WhirMultiRegistration.install t (WhirDynamicLocal.publish t c j w) = t :=
  WhirDynamicLocal.reuse t c j w

end
end FormalProof4FHE.HasteBoots.DynamicAudit

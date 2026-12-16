module
public import FormalProof4FHE.HasteBoots.WhirHonestJointPlan

@[expose] public section
/-! One total command budget, with no bound on the number of selected setups. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointSamples
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Separated)
open WhirHonestAdaptiveRounds (Plan sound samples reached capped price residual)
open WhirHonestJointPlan (Setup program joined)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirForkExecution (split)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ)

private theorem total (r : Plan n m k g) (u : World) : capped r r.q u :=
  WhirCausalQueries.within_all r.pr r.pub r.z r.q r.fuel r.init u

theorem estimate (sep : Separated pre) (hq : q ≤ 2^46) :
    law {u | ¬ sound (joined pre choose pr ctx q (answer pre u)) u} ≤
      WhirCausalQueries.cost q g := by
  let pick := joined pre choose pr ctx q
  have h := WhirHonestAdaptiveRounds.risk pre pick sep q
  refine (measure_mono ?_).trans (h.trans ((add_le_add le_rfl
    (WhirHonestJointPlan.reconstruction pre choose pr ctx q hq)).trans ?_))
  · exact fun u bad => ⟨total (pick (answer pre u)) u,bad⟩
  · rw [add_comm]
    have overhead := WhirCausalQueries.overhead
    rw [zero_add] at overhead
    exact add_le_add (le_trans le_add_self overhead) le_rfl

private theorem trace (r : Plan n m k g) (u : World) (a : Parent) (p : Wire k) (o : Output k)
    (ok : WhirRepresentative.Accepted r.z r.pr r.pub r.q r.fuel r.init u a p o) :
    ∃ tr, reached r u a p o tr := by
  let after := fun a p o => WhirForkExecution.next
    (WhirRepresentative.run r.pr r.pub r.q r.fuel (WhirRepresentative.empty r.z) a p o)
    fun _ => .pure (some ())
  obtain ⟨_,_,tail⟩ := WhirForkVerifier.segment r.pr r.pub r.q r.init r.fuel after u a p o ok
  obtain ⟨tr,run,_⟩ := split tail
  exact ⟨tr,ok,run.1⟩

def verified (u : World) :=
  let r := joined pre choose pr ctx q (answer pre u)
  ∀ a p o, (history (step k) q (program pre choose pr ctx q) u).1 = .inr (some (a,p,o)) →
    ∃ tr, reached r u a p o tr ∧ samples r u a p o tr

theorem machine (sep : Separated pre) (hq : q ≤ 2^46) :
    law {u | ¬ verified pre choose pr ctx q u} ≤ 1 / 2^(67+g) := by
  let grind := (choose (answer pre (fun _ => 0))).z.grind
  refine (measure_mono ?_).trans ((estimate pre choose pr ctx q sep hq).trans
    (WhirCausalQueries.numeric q grind hq))
  intro u no ok
  apply no
  intro a p o accepted
  let r := joined pre choose pr ctx q (answer pre u)
  have acc := (WhirHonestJointPlan.accepted pre choose pr ctx q u a p o).mpr accepted
  obtain ⟨tr,hit⟩ := trace r u a p o acc
  exact ⟨tr,hit,ok a p o tr hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestJointSamples

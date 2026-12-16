module
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk
public import FormalProof4FHE.HasteBoots.WhirHonestOuterCost

@[expose] public section
/-! The collector records the selector log exactly. Neither the selector's
claim and budget nor the verifier call bound requires agreement of roots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLayoutCost
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestPhaseReplay (Records)
open WhirHonestQueryState (collectState decode preflight exact_state claim)
open WhirHonestQuerySelector (program)
open WhirHonestSelectedVerifier (audit)
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestFixedSampling (commands)
open OracleProgram (Program)
noncomputable section

private theorem pair {A B : Type} (p : Program A) (r : Program B) (d : B → A)
    (h : Records p r d) (w : World) :
    value p w = d (value r w) ∧ cost p w = cost r w :=
  ⟨congrArg Prod.fst (h w),congrArg (fun t => t.2.length) (h w)⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem bounded (w : World) :
    let p := program aux l u recipes space fields
    (value p w).claim = u.claim ∧ (value p w).base.budget = u.base.budget ∧
      cost p w ≤ commands l u + budget l := by
  intro p
  obtain ⟨eq,len⟩ := pair p (collectState u recipes space aux l fields)
    (decode u recipes space fields) (exact_state u recipes space aux l fields) w
  rw [eq,len]
  exact ⟨claim u recipes space fields _,rfl,WhirHonestOuterCost.collector l w u recipes space aux fields⟩

theorem total (w : World) :
    cost (audit (program aux l u recipes space fields)) w ≤
      commands l u + budget l + 2 * u.base.budget := by
  obtain ⟨_,same,le⟩ := bounded u recipes space aux l fields w
  refine (WhirHonestSelectedVerifier.calls _ w).trans ?_
  rw [same]
  exact Nat.add_le_add_right le _

theorem calls (w : World) :
    cost (verifier u recipes space aux l fields) w ≤
      commands l u + budget l + 2 * u.base.budget := by
  by_cases ok : preflight u.base = true
  · rw [(WhirHonestRuleRisk.passed u recipes space aux l fields w ok).2]
    exact total u recipes space aux l fields w
  rw [verifier,ite_eq_right ok]
  exact Nat.zero_le _

end
end FormalProof4FHE.HasteBoots.WhirHonestLayoutCost

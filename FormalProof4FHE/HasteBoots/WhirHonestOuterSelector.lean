module
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRisk

@[expose] public section
/-! Transfer to the earlier selector and its exact finite-log criterion. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterSelector
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed assignment)
open WhirPbsAssignment (request)
open WhirHonestSelectedVerifier (wrong audit incorrect exact_risk calls)
open WhirHonestLogCount (count width)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySampling (selected Sampled)
open WhirHonestQuerySelector (program installed bounded actual)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestFourRoots (Roots budget)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestProducerRisk (pool)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
noncomputable section

open WhirHonestOuterTransfer (limit)
open WhirHonestQueryRisk (logs exact_test)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k)


theorem selector (first : FirstOnly l) (hq : limit u l ≤ 2^46)
    (hn : limit u l * u.base.n ≤ 2^140) :
    law (wrong (program aux l u recipes space fields)) ≤ 1 / 2^81 := by
  rw [← WhirHonestRuleRisk.same]
  exact WhirHonestOuterRisk.risk u recipes space aux l fields first hq hn

theorem standalone (hq : commands WhirHonestLayout.standalone u + 262140 + u.base.budget ≤ 2^46)
    (hn : (commands WhirHonestLayout.standalone u + 262140 + u.base.budget) * u.base.n ≤ 2^140) :
    law (wrong (program aux WhirHonestLayout.standalone u recipes space fields)) ≤ 1 / 2^81 := by
  apply selector aux _ u recipes space fields WhirHonestRecipeSelection.single
  · rwa [limit,WhirHonestFourRoots.standalone]
  · rwa [limit,WhirHonestFourRoots.standalone]

theorem threshold (first : FirstOnly l) (hq : limit u l ≤ 2^46)
    (hn : limit u l * u.base.n ≤ 2^140) :
    let bad := logs (program aux l u recipes space fields)
    count bad * 2^81 ≤ 256 ^ width bad :=
  (exact_test _ 81).mp (selector aux l u recipes space fields first hq hn)

theorem installed_bound (first : FirstOnly l) (hq : limit u l ≤ 2^46)
    (hn : limit u l * u.base.n ≤ 2^140) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover) :
    law (WhirHonestQueryRisk.violation aux l u recipes space fields) ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel +
        1 / 2^81 :=
  (WhirHonestQueryRisk.compare aux l u recipes space fields first positive cover covered).trans
    (add_le_add le_rfl (selector aux l u recipes space fields first hq hn))

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterSelector

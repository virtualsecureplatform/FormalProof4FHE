module
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedPool
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling
import all FormalProof4FHE.HasteBoots.WhirHonestQueryCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionTradeoff

@[expose] public section
/-! Bound producer and sampler failure by the largest individual recipe pool. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedSampling
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgramMachine (step)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job plan task program)
open WhirHonestAdaptivePlan (value)
open WhirHonestFixedSampling (Task commands)
open WhirHonestRecipeRisk (seedL seedR)
open WhirHonestJointHistory (produce)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestProducerRisk (pool success)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestQuerySampling (Sampled selected report install)
open WhirHonestQueryPhases (initial)
open WhirGroundQueries (answer)

private theorem readRecipe (p : OracleProgram.Program Roots)
    (build : Roots → Task u) (w : World) (eq : ∀ rs, (build rs).recipe = recipes (rs 0)) :
    (value (OracleProgram.bind p (fun rs => .pure (build rs))) w).recipe =
      recipes (answer p w 0) := by
  rw [WhirHonestAdaptivePlan.result]
  exact eq (value p w)

private theorem recipe (w : World) :
    (task u recipes aux l fields w).recipe =
      recipes (answer (initial u recipes aux l) w 0) :=
  readRecipe u recipes (initial u recipes aux l)
    (WhirHonestFixedSampling.build u recipes fields (seedL u recipes) (seedR u recipes)) w
    (fun _ => rfl)

private theorem successful (w : World) (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : pool (task u recipes aux l fields w).recipe ⊆ cover)
    (prog : OracleProgram.Program (Job u × World)) (cap : ℕ)
    (v : Task u) (j : Job u)
    (outside : w ∉ WhirHonestSampleCompletion.exceptionSet step prog cap cover
      u.base.d 1 u.base.fuel)
    (log : WhirHonestQuerySchedule.Report w prog j (produce u.base.d u.base.fuel v)
      (WhirHonestQuerySchedule.stage u j) cap)
    (hv : v = task u recipes aux l fields w)
    (hj : j = selected u recipes space aux l fields w) :
    Sampled u recipes aux l fields w j := by
  have sub : pool v.recipe ⊆ cover := by
    rw [hv]
    exact covered
  obtain ⟨out,obs,ok,_⟩ := success v.recipe step prog u.base.d cap 1 u.base.fuel cover v.memory
    v.fields v.roots v.left v.right positive (by decide) outside sub log.2.2.1
  have ready := WhirHonestStageHistory.ready step prog u.base.d u.base.fuel cap u.aux (plan u j)
    positive (fun h => outside (.inr h)) log.2.2.2
  subst v j
  exact install u recipes space aux l fields w first out obs ok ready

private theorem sampled (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (w : World) (cover : Pool)
    (sub : pool (task u recipes aux l fields w).recipe ⊆ cover)
    (outside : w ∉ WhirHonestSampleCompletion.exceptionSet step
      (program u recipes space aux l fields) (commands l u) cover u.base.d 1 u.base.fuel) :
    Sampled u recipes aux l fields w (selected u recipes space aux l fields w) :=
  successful u recipes space aux l fields w first positive cover sub _ _ _ _ outside
    (report u recipes space aux l fields w first) rfl rfl

private theorem short : WhirHonestFallbackKeys.Short (initial u recipes aux l) := by
  unfold initial WhirHonestRootSchedule.pick
  exact WhirHonestFallbackKeys.initial _ _ _ _

private theorem length_le (p : OracleProgram.Program Roots) (w : World) (n : ℕ)
    (h : WhirHonestAdaptivePlan.cost p w ≤ n) : (WhirLifetimeSearch.path p w).length ≤ n := h

private theorem len (w : World) :
    (WhirLifetimeSearch.path (initial u recipes aux l) w).length ≤ commands l u := by
  apply length_le
  unfold initial WhirHonestRootSchedule.pick
  rw [WhirHonestOuterCost.initial]
  unfold commands WhirHonestJointHistory.limit
  exact Nat.le_add_right _ _

private theorem localPools (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (covers : World → Pool)
    (contains : ∀ w, pool (task u recipes aux l fields w).recipe ⊆ covers w) :
    law {w | ¬ Sampled u recipes aux l fields w (selected u recipes space aux l fields w)} ≤
      law {w | w ∈ WhirHonestSampleCompletion.exceptionSet step
        (program u recipes space aux l fields) (commands l u) (covers w) u.base.d 1 u.base.fuel} := by
  refine measure_mono ?_
  intro w bad
  by_contra outside
  exact bad (sampled u recipes space aux l fields first positive w (covers w) (contains w) outside)

private theorem subset (x y : InputPlan u) (eq : x = y) : pool x ⊆ pool y := by
  subst x
  exact Finset.Subset.refl _

theorem sampling (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (E : ℕ) (bound : ∀ r, (pool (recipes r)).card ≤ E) :
    law {w | ¬ Sampled u recipes aux l fields w (selected u recipes space aux l fields w)} ≤
      risk (commands l u) 1 E + (commands l u : ENNReal) * loss u.base.fuel :=
  (localPools u recipes space aux l fields first positive
    (fun w => pool (recipes (answer (initial u recipes aux l) w 0)))
    (fun w => subset u _ _ (recipe u recipes aux l fields w))).trans
      (WhirHonestSelectedPool.charge (initial u recipes aux l) (commands l u) step
        (program u recipes space aux l fields) u.base.d (fun rs => pool (recipes (rs 0)))
        (short u recipes aux l) (len u recipes aux l) E (fun rs => bound (rs 0)) u.base.fuel)

open WhirHonestQueryCompletion (Completed actual)
open WhirHonestEarlyRoots (Separate)
open WhirGoldFour (K)

set_option maxHeartbeats 700000 in
theorem completionStable (v : ℕ → K) (tries : 0 < u.base.attempts)
    (route : WhirHonestCheckedRoutes.test u.base = true)
    (sources : ∀ r, WhirHonestRegistryWriter.Sources u (recipes r))
    (rows : ∀ r, WhirHonestStableRows.test u (recipes r) r = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (positive : 0 < u.base.fuel) (E : ℕ) (bound : ∀ r, (pool (recipes r)).card ≤ E)
    (grind : g = 17 ∨ g = 18) (first : FirstOnly l) (sep : Separate l) :
    law {w | ¬ Completed u recipes space aux l fields v w} ≤
      risk (commands l u) 1 E + (commands l u : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux l u := by
  let pick := program u recipes space aux l fields
  have le (w) : WhirHonestAdaptivePlan.cost pick w ≤ commands l u :=
    (report u recipes space aux l fields w first).2.1
  have seed := sampling u recipes space aux l fields first positive E bound
  have draw := WhirHonestQueryDraw.bound aux l u v pick first grind positive le
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add seed draw))
  intro w bad
  let j := selected u recipes space aux l fields w
  by_cases hit : Sampled u recipes aux l fields w j
  · right
    intro ok
    exact bad (actual u recipes space aux l fields v tries route sources rows result
      first sep w pick j (task u recipes aux l fields w)
      (report u recipes space aux l fields w first) hit ok rfl)
  · exact .inl hit


theorem completion (v : ℕ → K) (tries : 0 < u.base.attempts)
    (route : WhirHonestCheckedRoutes.test u.base = true)
    (sources : ∀ r, WhirHonestRegistryWriter.Sources u (recipes r))
    (rows : ∀ r, WhirHonestSeedRows.test u (recipes r) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (positive : 0 < u.base.fuel) (E : ℕ) (bound : ∀ r, (pool (recipes r)).card ≤ E)
    (grind : g = 17 ∨ g = 18) (first : FirstOnly l) (sep : Separate l) :
    law {w | ¬ Completed u recipes space aux l fields v w} ≤
      risk (commands l u) 1 E + (commands l u : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux l u := by
  exact completionStable u recipes space aux l fields v tries route sources
    (fun r => WhirHonestStableRows.previous u _ r (rows r)) result positive E bound grind first sep

end
end FormalProof4FHE.HasteBoots.WhirHonestSelectedSampling

module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedDraw
public import FormalProof4FHE.HasteBoots.WhirHonestReachedScore
import all FormalProof4FHE.HasteBoots.WhirHonestQueryCompletion
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

@[expose] public section
/-! Bound honest completion with a single scalar term over all continuation profiles. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedEstimate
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

open WhirHonestSelectedSampling (sampling)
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
    (grind : g = 17 ∨ g = 18) (small : WhirHonestReachedDraw.limit l u g ≤ 2^51) (first : FirstOnly l) (sep : Separate l) :
    law {w | ¬ Completed u recipes space aux l fields v w} ≤
      risk (commands l u) 1 E + (commands l u : ENNReal) * loss u.base.fuel +
        WhirHonestReachedDraw.risk l u g := by
  let pick := program u recipes space aux l fields
  have le (w) : WhirHonestAdaptivePlan.cost pick w ≤ commands l u :=
    (report u recipes space aux l fields w first).2.1
  have seed := sampling u recipes space aux l fields first positive E bound
  have draw := WhirHonestReachedDraw.bound aux l u v pick first grind positive small le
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



open WhirHonestQueryInputs (Inputs fixed plans space sources)
open WhirHonestQueryOutput (computed correct)
open WhirHonestQueryBounds (failure)
open WhirHonestReachedScore (price fits exactTest)
open WhirHonestCompletionLimit (through)
open WhirHonestReachedDraw (limit)
open WhirHonestGateCover (isolation)
open WhirHonestStableEstimate (same_rows)
variable (i : Inputs) (header : Roots → Fields i.c.index i.c.k) (v : ℕ → K)

private theorem same_risk (g : ℕ) : WhirHonestReachedDraw.risk l (fixed (computed i)) g =
    WhirHonestReachedDraw.risk l (fixed i) g := by
  unfold WhirHonestReachedDraw.risk WhirHonestEtaSelector.limit WhirHonestFixedSampling.commands
  rfl

private theorem same_limit (g : ℕ) : limit l (fixed (computed i)) g = limit l (fixed i) g := by
  unfold limit WhirHonestEtaSelector.limit WhirHonestFixedSampling.commands
  rfl

set_option maxHeartbeats 900000 in
theorem estimate (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestStableRows.test (fixed i) (plans i r) r = true)
    (fuel : 0 < i.c.fuel) (grind : g = 17 ∨ g = 18)
    (small : limit l (fixed i) g ≤ 2^51)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (E : ℕ) (bound : ∀ r, (pool (plans i r)).card ≤ E) :
    law (failure i aux l header v) ≤ price i.c.fuel (commands l (fixed i)) E
      (through l (fixed i)) (limit l (fixed i) g) := by
  obtain ⟨first,sep⟩ := (isolation l).mpr ⟨w0,w3⟩
  let j := computed i
  have h := completionStable (fixed j) (plans j) (space j) aux l header v
    tries route (sources j) (fun r => (same_rows i r).trans (rows r))
    (correct i) fuel E (fun r => bound r) grind (by rw [show j = computed i from rfl,same_limit]; exact small) first sep
  unfold j at h
  rw [same_risk] at h
  rw [price]
  exact h

theorem calibrated (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestStableRows.test (fixed i) (plans i r) r = true)
    (grind : g = 17 ∨ g = 18)
    (small : limit l (fixed i) g ≤ 2^51)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (E : ℕ) (bound : ∀ r, (pool (plans i r)).card ≤ E)
    (pass : fits i.c.fuel (commands l (fixed i)) E
      (through l (fixed i)) (limit l (fixed i) g) = true) :
    law (failure i aux l header v) ≤ 1 / 2^128 := by
  have fuel : 0 < i.c.fuel := by
    have ht : 4*(2^17 * 128) ≤ limit l (fixed i) g := by
      rw [WhirHonestReachedDraw.formula]
      refine le_trans ?_ (Nat.le_add_left _ _)
      rcases grind with rfl|rfl <;> decide
    by_contra! h
    rw [WhirHonestReachedScore.sevenTooShort _ _ _ _ _ (by omega) ht] at pass
    contradiction
  exact (estimate aux l i header v tries route rows fuel grind small w0 w3 E bound).trans
    ((exactTest ..).mp pass)

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedEstimate

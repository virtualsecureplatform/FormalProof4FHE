module
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedVerifier
public import FormalProof4FHE.HasteBoots.WhirHonestLogCount
public import FormalProof4FHE.HasteBoots.WhirHonestQuerySelector

@[expose] public section
/-! Same-world verification after the query schedule. No output equation
or independence hypothesis is needed for the risk comparison. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryRisk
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

def logs (pick : Program Fixed) := WhirAcceptTransfer.flagged (audit pick) incorrect

theorem exact_test (pick : Program Fixed) (bits : ℕ) :
    law (wrong pick) ≤ 1 / (2 : ENNReal)^bits ↔
      count (logs pick) * 2^bits ≤ 256 ^ width (logs pick) := by
  rw [exact_risk]
  exact WhirHonestLogCount.threshold _ bits

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k)

def violation : Set World := {w |
  let j := selected u recipes space aux l fields w
  w ∈ WhirPbsCase.wrong (request (assignment (installed aux l u w j)))}

private theorem limit (pick : Program Fixed) (w : World) (n : ℕ)
    (h : (value pick w).claim = u.claim ∧ (value pick w).base.budget = u.base.budget ∧
      cost pick w ≤ n) : cost (audit pick) w ≤ n + 2 * u.base.budget := by
  refine (calls pick w).trans ?_
  rw [h.2.1]
  exact Nat.add_le_add_right h.2.2 _

theorem total (first : FirstOnly l) (w : World) :
    cost (audit (program aux l u recipes space fields)) w ≤
      commands l u + budget l + 2 * u.base.budget :=
  limit u (program aux l u recipes space fields) w _ (bounded aux l u w recipes space fields first)

private theorem splitRisk (pick : Program Fixed) (inst : World → Fixed)
    (hit : World → Prop) (cap : ENNReal) (seed : law {w | ¬ hit w} ≤ cap)
    (same : ∀ w, hit w → value pick w = inst w) :
    law {w | w ∈ WhirPbsCase.wrong (request (assignment (inst w)))} ≤
      cap + law (wrong pick) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add seed le_rfl))
  intro w bad
  by_cases h : hit w
  · right
    change w ∈ WhirPbsCase.wrong (request (assignment (value pick w)))
    rw [same w h]
    exact bad
  · exact .inl h

set_option maxHeartbeats 500000 in
theorem compare (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover) :
    law (violation aux l u recipes space fields) ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel +
        law (wrong (program aux l u recipes space fields)) := by
  exact splitRisk (program aux l u recipes space fields)
    (fun w => installed aux l u w (selected u recipes space aux l fields w))
    (fun w => Sampled u recipes aux l fields w (selected u recipes space aux l fields w)) _
    (WhirHonestQuerySampling.bound u recipes space aux l fields first positive cover covered)
    (fun w => actual aux l u w recipes space fields first)

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryRisk

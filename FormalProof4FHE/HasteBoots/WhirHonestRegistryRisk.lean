module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryRun
public import FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk

@[expose] public section
/-! Transfer the fixed sampling estimate to the installed verifier
prefix. Registration is constructed separately in each oracle world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk
open InputIndexedOracle MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestFixedSampling (commands)
open WhirHonestMatchedSampling (Compatible automatic)
open WhirHonestMatch (Flat)
open WhirHonestRecipeRisk (chosen)
open WhirHonestRegistryPlacement (Within original)
open WhirHonestRegistryReplay (key)
open WhirHonestRegistryRun (Registered registered)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestProducerRisk (pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
open WhirHonestCheckedRoutes (test)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)
    (positive : 0 < u.base.fuel) (tries : 0 < u.base.attempts)
    (route : test u.base = true) (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
include positive tries route covered

theorem bound (first : FirstOnly l) (sep : Separate l)
    (space : ∀ r, Within u r (recipes r).base) :
    law {w | Compatible aux l u (chosen aux l u recipes w) fields w ∧
      ¬ Registered aux l u w (chosen aux l u recipes w) fields} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  refine (measure_mono ?_).trans
    (WhirHonestRecipeRisk.bound aux l u recipes fields first positive cover covered)
  rintro w ⟨agree,no⟩
  exact ⟨agree,fun matched => no (registered aux l u w _ fields first sep tries route
    (space (key aux l u w)) matched)⟩

theorem single (seed : ∀ r, (recipes r).base = u.base.reg.template r)
    (zero : ∀ r, Flat (recipes r)) :
    let q := commands standalone u
    law {w | ¬ Registered aux standalone u w (chosen aux standalone u recipes w) fields} ≤
      risk q 1 cover.card + (q : ENNReal) * loss u.base.fuel := by
  intro q
  have space (r) : Within u r (recipes r).base := by
    rw [seed]
    exact original u r
  refine (measure_mono ?_).trans (bound aux standalone u recipes fields positive tries
    route cover covered WhirHonestRecipeSelection.single WhirHonestEarlyRoots.single space)
  intro w no
  exact ⟨automatic aux standalone u _ fields w (zero (key aux standalone u w)),no⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk

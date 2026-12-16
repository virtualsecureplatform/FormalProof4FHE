module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowStages

@[expose] public section
/-! Bound missing reports on accepted runs with arbitrary layouts and sampler fuel. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowRelease
open MeasureTheory
open WhirHonestOuterTransfer (limit)
open WhirHonestQueryRule (verifier)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWireBudget (Guarded)
open WhirHonestWireRun (Matched)
open WhirHonestScalarSelection (Selected)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestScalarRelease (Accepted aligned)

theorem unrounded (hq : limit u l ≤ 2^46) :
    ∃ e : Set World, law e ≤
      WhirHonestWireBudget.allowance (limit u l)
        (WhirPriorScalars.rate (limit u l) 1) ∧
      ∀ w ∉ e,
      value (verifier u recipes space aux l fields) w ≠ none →
        Accepted u recipes space aux l fields w := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
    have guard : WhirHonestQueryState.preflight u.base = true := by
      unfold verifier at ok
      split at ok
      · assumption
      · exact (ok rfl).elim
    have hn := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard).2.1
    obtain ⟨ab,right⟩ := Bool.and_eq_true_iff.mp guard
    have left := (Bool.and_eq_true_iff.mp ab).2
    obtain ⟨gl,gr⟩ := WhirHonestWindowMatched.groups (changeFixed (limit u l) u)
      recipes (room (limit u l) u recipes space) aux l fields hl hr hq w
      (WhirHonestWireRun.transfer u recipes space aux l fields hl hr w ok)
    obtain ⟨e,price,good⟩ := WhirHonestWindowStages.covered (changeFixed (limit u l) u)
      recipes (room (limit u l) u recipes space) aux l fields hl hr
      (show WhirHonestFourRoots.budget l ≤ limit u l by unfold limit; omega)
      u.base.budget ⟨left,right⟩ hq gl gr hn
    obtain ⟨s,cost,safe⟩ := WhirHonestScalarSelection.selected (changeFixed (limit u l) u)
      recipes (room (limit u l) u recipes space) aux l fields hl hr (Nat.le_add_right _ _)
    refine ⟨e ∪ s,((measure_union_le _ _).trans (add_le_add le_rfl cost)).trans price,?_⟩
    intro v out hit
    have matched := WhirHonestWireRun.transfer u recipes space aux l fields hl hr v hit
    have fit := WhirHonestWindowMatched.transfer u recipes space aux l fields hl hr v hit
    obtain ⟨same,ready⟩ := good v (fun h => out (.inl h)) fit matched
    exact ⟨hl,hr,aligned (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
      aux l fields hl hr v same matched ready (safe v (fun h => out (.inr h)))⟩
  · exact ⟨∅,by rw [measure_empty]; exact bot_le,fun w _ ok => (yes ⟨w,ok⟩).elim⟩

theorem anyLayout (hq : limit u l ≤ 2^46) :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ Accepted u recipes space aux l fields w} ≤ 1 / 2^80 := by
  obtain ⟨e,cost,good⟩ := unrounded u recipes space aux l fields hq
  refine (measure_mono ?_).trans (cost.trans (WhirHonestFallbackBudget.price _ hq))
  intro w fail
  by_contra out
  exact fail.2 (good w out fail.1)

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowRelease

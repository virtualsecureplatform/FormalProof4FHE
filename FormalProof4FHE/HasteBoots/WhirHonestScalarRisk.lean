module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarSelection

@[expose] public section
/-! Account for accepted outer runs at the combined budget, including both scalar schedules. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarRisk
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

def Covered (w : World) :=
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    let v := changeFixed (limit u l) u
    let r := room (limit u l) u recipes space
    Matched v recipes r aux l fields hl hr w ∧
    Guarded v recipes r aux l fields hl hr w ∧
    Selected v recipes r aux l fields hl hr w

theorem reindex (w : World)
    (same : WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w) :
    WhirHonestAdaptiveRoot.Same
      (WhirHonestQueryState.collectState (changeFixed (limit u l) u) recipes
        (room (limit u l) u recipes space) aux l fields) w := by
  rw [WhirHonestWirePrefix.samePrefix]
  exact same

theorem aligned (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤
      WhirHonestWireBudget.allowance (limit u l)
        ((commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel) ∧
      ∀ w ∉ e,
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      value (verifier u recipes space aux l fields) w ≠ none →
        Covered u recipes space aux l fields w := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
    have fuel := WhirHonestWireFuel.accepted u recipes space aux l fields w ok
    have guard : WhirHonestQueryState.preflight u.base = true := by
      unfold verifier at ok
      split at ok
      · assumption
      · exact (ok rfl).elim
    obtain ⟨e,price,good⟩ := WhirHonestWireBudget.aligned (changeFixed (limit u l) u)
      recipes (room (limit u l) u recipes space) aux l fields hl hr fuel
      (WhirHonestWireLift.guarded (limit u l) u hq hn guard)
    obtain ⟨s,cost,safe⟩ := WhirHonestScalarSelection.selected (changeFixed (limit u l) u)
      recipes (room (limit u l) u recipes space) aux l fields hl hr (Nat.le_add_right _ _)
    refine ⟨e ∪ s,((measure_union_le _ _).trans (add_le_add le_rfl cost)).trans price,?_⟩
    intro v out matchRoot hit
    exact ⟨hl,hr,WhirHonestWireRun.transfer u recipes space aux l fields hl hr v hit,
      good v (fun h => out (.inl h)) (reindex u recipes space aux l fields v matchRoot),
      safe v (fun h => out (.inr h))⟩
  · exact ⟨∅,by rw [measure_empty]; exact bot_le,fun w _ _ ok => (yes ⟨w,ok⟩).elim⟩

theorem unrounded (first : FirstOnly l)
    (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤
      WhirHonestWireBudget.allowance (limit u l)
        ((commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel) ∧
      ∀ w ∉ e, value (verifier u recipes space aux l fields) w ≠ none →
        Covered u recipes space aux l fields w := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields hq hn
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

theorem selected (first : FirstOnly l)
    (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤
      1 / 2^80 + (commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel ∧
      ∀ w ∉ e, value (verifier u recipes space aux l fields) w ≠ none →
        Covered u recipes space aux l fields w := by
  obtain ⟨e,cost,good⟩ := unrounded u recipes space aux l fields first hq hn
  exact ⟨e,cost.trans (WhirHonestWireBudget.price _ hq _),good⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarRisk

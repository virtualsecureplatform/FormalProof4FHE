module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestReaderPlan

@[expose] public section
/-! Choose both readers from the bounded seed transcript and complete
the installed proof on the live oracle, without a reader premise. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderCompletion
open InputIndexedOracle MeasureTheory
open WhirGoldFour (K)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRegistryPlacement (Within)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestCheckedRoutes (test)
open WhirHonestRegistryWriter (Sources)
open WhirHonestRecipeSelection (FirstOnly)
open NativeRootMessage (Digest)
open WhirHonestMatchedSampling (Matched Compatible automatic)
open WhirHonestRecipeRisk (chosen seedL seedR)
open WhirHonestMatch (Flat)
open WhirHonestFixedSampling (commands)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestProducerRisk (pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
open WhirHonestAdaptivePlan (value)
open WhirHonestAdaptiveRisk (installed taped)
open WhirHonestReaderFixed (fixed recipe)
open WhirHonestReaderReplay (frozen)
open WhirHonestReaderTape (recorded)
open WhirHonestReaderPlan (select bounded selected)
open WhirHonestAdaptiveCompletion (Completed finish)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k) (v : ℕ → K)

def Success (w : World) :=
  let x := chosen aux l u recipes w
  let t := recorded u x w
  Completed aux l (fixed t u) (fun r => recipe t u (recipes r)) (frozen aux l w u x fields) v w

variable (positive : 0 < u.base.fuel) (tries : 0 < u.base.attempts)
    (route : test u.base = true) (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
    (sources : ∀ r, Sources u (recipes r)) (rows : ∀ r, WhirHonestSeedRows.test u (recipes r) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim) (grind : g = 17 ∨ g = 18)
include positive tries route covered sources rows result grind

theorem bound (first : FirstOnly l) (sep : Separate l)
    (space : ∀ r, Within u r (recipes r).base) :
    law {w | Compatible aux l u (chosen aux l u recipes w) fields w ∧
      ¬ Success aux l u recipes fields v w} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux l u := by
  have seed := WhirHonestFixedSampling.bound aux l u recipes fields
    (seedL u recipes) (seedR u recipes) first positive cover covered
  have draw := taped aux l u v (select aux l u recipes fields) first grind positive
    (bounded aux l u recipes fields first)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add seed draw))
  rintro w ⟨agree,no⟩
  by_cases done : WhirHonestJointHistory.Complete u.base.d u.base.fuel
      (WhirHonestFixedSampling.actual aux l u recipes fields (seedL u recipes) (seedR u recipes) w) w
  · right
    intro ok
    apply no
    let x := chosen aux l u recipes w
    let t := recorded u x w
    let k := key aux l u w
    let f := fixed t u
    let z := recipe t u x
    let fs := frozen aux l w u x fields
    let rs := fun r => recipe t u (recipes r)
    have ready : WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux w x := done.1
    obtain ⟨y,hit⟩ := WhirHonestReaderSampling.matched aux l u recipes fields w first sep done agree t
    have room : Within f (key aux l f w) (entry f.base.d f.base.fuel f.aux w y) := by
      obtain ⟨b,d,fit,rfl⟩ := hit.refreshed
      have start : Within f (key aux l f w) z.base := ⟨(space k).row,(space k).gate⟩
      exact WhirHonestRegistryPlacement.transfer f _ z w b d fit start
    apply finish aux l f rs fs v first w
    · refine ⟨y,hit,room,?_⟩
      intro pkg new h mask ns
      have pair := (WhirHonestSeedReader.preserved f w z aux l fs y hit).mpr
        (WhirHonestReaderTape.agree u x w ready)
      have template := ((WhirHonestSeedRows.exact_test f z aux l w fs y first hit room
        h.header).mp (rows k)).2
      exact WhirHonestRegistryComplete.grouped aux l f w z fs y tries route
        (WhirHonestReaderFixed.sources t u x (sources k)) result pair mask ns first sep hit room template
    · change installed aux l u v (value (select aux l u recipes fields) w) w at ok
      rw [selected aux l u recipes fields w first sep ready y hit] at ok
      rw [WhirHonestAdaptivePlan.selected aux l f rs fs w y first hit]
      exact ok
  · exact .inl done

theorem single (seed : ∀ r, (recipes r).base = u.base.reg.template r)
    (zero : ∀ r, Flat (recipes r)) :
    let count := commands standalone u
    law {w | ¬ Success aux standalone u recipes fields v w} ≤
      risk count 1 cover.card + (count : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux standalone u := by
  intro count
  have space (r) : Within u r (recipes r).base := by
    rw [seed]
    exact WhirHonestRegistryPlacement.original u r
  refine (measure_mono ?_).trans (bound aux standalone u recipes fields v positive tries
    route cover covered sources rows result grind WhirHonestRecipeSelection.single
    WhirHonestEarlyRoots.single space)
  intro w bad
  exact ⟨automatic aux standalone u _ fields w (zero (key aux standalone u w)),bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderCompletion

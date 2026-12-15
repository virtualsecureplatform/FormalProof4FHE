module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderSampling

@[expose] public section
/-! The fixed experiment pays for a completeness equivalence with
per-world readers. Reader agreement is derived inside the event. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderRisk
open WhirHonestReaderFixed (fixed recipe readers)
open WhirHonestReaderReplay (frozen)
open WhirHonestRecipeRisk (seedL seedR)
open InputIndexedOracle
open WhirGoldFour (K)
open WhirFixedAssignment (Fixed assignment compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRegistryPlacement (Within selected)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments install Valid)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestMatchedSampling (Matched)
open WhirHonestCheckedRoutes (test)
open WhirHonestLocalReader (Pair)
open WhirHonestPackageSampler (left right)
open WhirHonestRegistryWriter (Sources valid_iff)
open WhirHonestRecipeSelection (FirstOnly early)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestParent (Clean)
open WhirHonestCompiledFields (br ks)
open MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestSeedReader (frames)
open WhirHonestMatchedSampling (Compatible automatic)
open WhirHonestRecipeRisk (chosen)
open WhirHonestMatch (Flat)
open WhirHonestFixedSampling (commands)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestProducerRisk (pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)

def Written (w : World) :=
  let x := chosen aux l u recipes w
  WhirHonestSeedRisk.Written aux l (fixed w u) (fun r => recipe w u (recipes r))
    (frozen aux l w u x fields) w

variable (positive : 0 < u.base.fuel) (tries : 0 < u.base.attempts)
    (route : test u.base = true) (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
    (sources : ∀ r, Sources u (recipes r)) (rows : ∀ r, WhirHonestSeedRows.test u (recipes r) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
include positive tries route covered sources rows result

theorem bound (first : FirstOnly l) (sep : Separate l)
    (space : ∀ r, Within u r (recipes r).base) :
    law {w | Compatible aux l u (chosen aux l u recipes w) fields w ∧
      ¬ Written aux l u recipes fields w} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  refine (measure_mono ?_).trans (WhirHonestFixedSampling.bound aux l u recipes fields
    (seedL u recipes) (seedR u recipes) first positive cover covered)
  rintro w ⟨agree,no⟩ done
  let x := chosen aux l u recipes w
  let k := key aux l u w
  let t := fixed w u
  let z := recipe w u x
  let g := frozen aux l w u x fields
  obtain ⟨y,ok⟩ := WhirHonestReaderSampling.matched aux l u recipes fields w first sep done agree
  have room : Within t (key aux l t w) (entry t.base.d t.base.fuel t.aux w y) := by
    obtain ⟨b,d,fit,rfl⟩ := ok.refreshed
    have seed : Within t (key aux l t w) z.base := ⟨(space k).row,(space k).gate⟩
    exact WhirHonestRegistryPlacement.transfer t _ z w b d fit seed
  refine no ⟨y,ok,room,?_⟩
  intro pkg f h v ns
  have pair := (WhirHonestSeedReader.preserved t w z aux l g y ok).mpr
    (WhirHonestSeedReader.configured t w z aux l g y ok (readers w u))
  have template := ((WhirHonestSeedRows.exact_test t z aux l w g y first ok room
    h.header).mp (rows k)).2
  exact WhirHonestRegistryComplete.grouped aux l t w z g y tries route
    (WhirHonestReaderFixed.sources w u x (sources k)) result pair v ns first sep ok room template

theorem single (seed : ∀ r, (recipes r).base = u.base.reg.template r)
    (zero : ∀ r, Flat (recipes r)) :
    let q := commands standalone u
    law {w | ¬ Written aux standalone u recipes fields w} ≤
      risk q 1 cover.card + (q : ENNReal) * loss u.base.fuel := by
  intro q
  have space (r) : Within u r (recipes r).base := by
    rw [seed]
    exact WhirHonestRegistryPlacement.original u r
  refine (measure_mono ?_).trans (bound aux standalone u recipes fields positive tries
    route cover covered sources rows result WhirHonestRecipeSelection.single
    WhirHonestEarlyRoots.single space)
  intro w h
  exact ⟨automatic aux standalone u _ fields w (zero (key aux standalone u w)),h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderRisk

module
public import FormalProof4FHE.HasteBoots.WhirHonestSeedRows
public import FormalProof4FHE.HasteBoots.WhirHonestSeedReader
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk

@[expose] public section
/-! Transfer sampling risk to the completeness equivalence on worlds
where the seed's stage readers agree with the sampled frames. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSeedRisk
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

def Agree (w : World) (x : InputPlan u) :=
  WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux w x → frames u w x

theorem configured (w : World) (x : InputPlan u) (setup : WhirHonestReaderPair.Setup u w) :
    Agree u w x := by
  intro ready
  obtain ⟨_,run⟩ := (WhirHonestStageRegistry.exact_entry _ _ _ _ x).mpr ready
  exact (WhirHonestSeedReader.assembled u w x).mp
    ((WhirHonestLocalReader.readers w u x run).mp
      (WhirHonestReaderPair.readers u w x setup run))

def Written (w : World) :=
  let x := chosen aux l u recipes w
  ∃ y, Matched aux l u x fields w y ∧
    ∃ room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y),
      let pkg := entry u.base.d u.base.fuel u.aux w y
      let f := updated aux l u w pkg room
      let h := fields (commitments u y w aux l)
      ∀ (v : ℕ → K) (ns : Nonces),
        complete aux l w (compiled (install f y w aux l h)) h.header f.aux
          (br f (left y)) (ks f (right y)) v ns ↔
        draws aux l w (compiled f) h.header f.aux (br f (left y)) (ks f (right y)) v ns ∧
        Clean aux l w (compiled f) f.aux (br f (left y)) (ks f (right y))

variable (positive : 0 < u.base.fuel) (tries : 0 < u.base.attempts)
    (route : test u.base = true) (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
    (sources : ∀ r, Sources u (recipes r)) (rows : ∀ r, WhirHonestSeedRows.test u (recipes r) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
include positive tries route covered sources rows result

theorem bound (first : FirstOnly l) (sep : Separate l)
    (space : ∀ r, Within u r (recipes r).base) :
    law {w | Compatible aux l u (chosen aux l u recipes w) fields w ∧
      Agree u w (chosen aux l u recipes w) ∧ ¬ Written aux l u recipes fields w} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  refine (measure_mono ?_).trans
    (WhirHonestRecipeRisk.bound aux l u recipes fields first positive cover covered)
  rintro w ⟨agree,read,no⟩
  refine ⟨agree,?_⟩
  rintro ⟨y,ok⟩
  let x := chosen aux l u recipes w
  let k := key aux l u w
  have room : Within u k (entry u.base.d u.base.fuel u.aux w y) := by
    obtain ⟨b,d,fit,rfl⟩ := ok.refreshed
    exact WhirHonestRegistryPlacement.transfer u k x w b d fit (space k)
  refine no ⟨y,ok,room,?_⟩
  intro pkg f h v ns
  have ready : WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux w x := by
    have readyY := (WhirHonestStageRegistry.exact_entry _ _ _ _ y).mp ok.sampled
    obtain ⟨_,_,_,rfl⟩ := ok.refreshed
    exact readyY
  have pair := (WhirHonestSeedReader.preserved u w x aux l fields y ok).mpr (read ready)
  have template := ((WhirHonestSeedRows.exact_test u x aux l w fields y first ok room
    h.header).mp (rows k)).2
  exact WhirHonestRegistryComplete.grouped aux l u w x fields y tries route (sources k)
    result pair v ns first sep ok room template

theorem single (seed : ∀ r, (recipes r).base = u.base.reg.template r)
    (zero : ∀ r, Flat (recipes r)) :
    let q := commands standalone u
    law {w | Agree u w (chosen aux standalone u recipes w) ∧
      ¬ Written aux standalone u recipes fields w} ≤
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
end FormalProof4FHE.HasteBoots.WhirHonestSeedRisk

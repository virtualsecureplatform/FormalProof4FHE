module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRisk
public import FormalProof4FHE.HasteBoots.WhirHonestSeedRisk

@[expose] public section
/-! Complete the installed proof for a fixed assignment and mask.
The frame and terminal conditions are events on the same world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveCompletion
open InputIndexedOracle MeasureTheory
open WhirGoldFour (K)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRegistryPlacement (Within)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments install)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestCheckedRoutes (test)
open WhirHonestPackageSampler (left right)
open WhirHonestRegistryWriter (Sources)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestHeader (complete)
open WhirHonestCompiledFields (br ks)
open NativeRootMessage (Digest)
open WhirHonestMatchedSampling (Matched Compatible automatic)
open WhirHonestRecipeRisk (chosen)
open WhirHonestMatch (Flat)
open WhirHonestFixedSampling (commands)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestProducerRisk (pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
open WhirHonestPostReplay (Small)
open WhirHonestSeedRisk (Written Agree)
open WhirHonestAdaptivePlan (value select packet selected)
open WhirHonestAdaptiveRisk (Success placed)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k) (v : ℕ → K)

def Completed (w : World) :=
  ∃ y, Matched aux l u (chosen aux l u recipes w) fields w y ∧
    ∃ room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y),
      let pkg := entry u.base.d u.base.fuel u.aux w y
      let f := updated aux l u w pkg room
      let h := fields (commitments u y w aux l)
      ∃ ns, Small g 267 ns ∧ complete aux l w (compiled (install f y w aux l h)) h.header
        f.aux (br f (left y)) (ks f (right y)) v ns

theorem finish (first : FirstOnly l) (w : World)
    (written : Written aux l u recipes fields w)
    (ok : Success aux l u v (value (select aux l u recipes fields) w) w) :
    Completed aux l u recipes fields v w := by
  obtain ⟨y,matchY,room,iff⟩ := written
  rw [selected aux l u recipes fields w y first matchY] at ok
  let p := packet aux l u fields w y
  let pkg := entry u.base.d u.base.fuel u.aux w y
  have eq : placed u p = ⟨pkg,room⟩ := by
    unfold placed
    exact dite_eq_left room
  let drawsFor (t : {x // Within u p.root x}) :=
    let f := WhirHonestRegistryPlacement.install u p.root t.1 t.2
    ∃ ns, Small g 267 ns ∧ WhirHonestHeader.draws aux l w (compiled f) p.header.header
      u.aux (br f (left y)) (ks f (right y)) v ns
  obtain ⟨ns,small,draw⟩ := Eq.mp (congrArg drawsFor eq) ok
  refine ⟨y,matchY,room,ns,small,(iff v ns).mpr ⟨draw,?_⟩⟩
  exact WhirHonestClean.clean l first aux _ _ _ _ w

variable (positive : 0 < u.base.fuel) (tries : 0 < u.base.attempts)
    (route : test u.base = true) (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
    (sources : ∀ r, Sources u (recipes r)) (rows : ∀ r, WhirHonestSeedRows.test u (recipes r) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim) (grind : g = 17 ∨ g = 18)
include positive tries route covered sources rows result grind

theorem bound (first : FirstOnly l) (sep : Separate l)
    (space : ∀ r, Within u r (recipes r).base) :
    law {w | Compatible aux l u (chosen aux l u recipes w) fields w ∧
      Agree u w (chosen aux l u recipes w) ∧ ¬ Completed aux l u recipes fields v w} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux l u := by
  have seed := WhirHonestSeedRisk.bound aux l u recipes fields positive tries route cover covered
    sources rows result first sep space
  have draw := WhirHonestAdaptiveRisk.bound aux l u recipes fields v first grind positive
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add seed draw))
  rintro w ⟨agree,read,no⟩
  by_cases written : Written aux l u recipes fields w
  · exact .inr fun ok => no (finish aux l u recipes fields v first w written ok)
  · exact .inl ⟨agree,read,written⟩

theorem single (seed : ∀ r, (recipes r).base = u.base.reg.template r)
    (zero : ∀ r, Flat (recipes r)) :
    let count := commands standalone u
    law {w | Agree u w (chosen aux standalone u recipes w) ∧
      ¬ Completed aux standalone u recipes fields v w} ≤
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
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveCompletion

module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryWriter

@[expose] public section
/-! Derive reader agreement after changing the queries. The selector
obtains the package solely by replay on the new stage transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryTape
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestRegistryPlacement (Within)
open WhirHonestRegistryReplay (key)
open WhirHonestCommitPlan (Fields)
open WhirHonestStageRegistry (entry Ready)
open WhirHonestCheckedRoutes (test)
open WhirHonestRegistryWriter (Sources)
open WhirHonestAdaptiveRisk (installed Family)
open WhirHonestReaderFixed (fixed recipe)
open WhirHonestReaderTape (recorded messages agree)
open WhirHonestQueryWriter (Produced Completed packet)
open WhirGoldFour (K)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k) (w : World)

def family (k : Digest) (t : World) : Family u :=
  let y := recipe t u x
  ⟨t,k,h,y,some (entry u.base.d u.base.fuel u.aux t y)⟩

theorem exact_family (ready : Ready u.base.d u.base.fuel u.aux w x) :
    let t := recorded u x w
    family u x h (key aux l u w) t =
      ⟨t,packet aux l (fixed t u) (recipe t u x) h w⟩ := by
  intro t
  let y := recipe t u x
  have eq : entry u.base.d u.base.fuel u.aux t y = entry u.base.d u.base.fuel u.aux w y :=
    congrArg (WhirHonestPackageSampler.assemble u.aux y) (messages u x w ready).2.symm
  exact congrArg (fun pkg => (⟨t,key aux l u w,h,y,some pkg⟩ : Family u)) eq

def Success (v : ℕ → K) :=
  let t := recorded u x w
  Completed aux l (fixed t u) (recipe t u x) h w v

theorem finishStable (first : FirstOnly l) (sep : Separate l)
    (route : test u.base = true) (src : Sources u x)
    (rows : WhirHonestStableRows.test u x (key aux l u w) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (ready : Ready u.base.d u.base.fuel u.aux w x)
    (prod : Produced aux l u x h w)
    (space : Within u (key aux l u w) x.base) (v : ℕ → K)
    (ok : installed aux l u v (family u x h (key aux l u w) (recorded u x w)) w) :
    Success aux l u x h w v := by
  let t := recorded u x w
  let f := fixed t u
  let y := recipe t u x
  rw [exact_family aux l u x h w ready] at ok
  have pair := (WhirHonestSeedReader.assembled f w y).mpr (agree u x w ready)
  have run : Produced aux l f y h w := by
    obtain ⟨b,d,r,s,log,hit⟩ := prod
    refine ⟨b,d,r,s,log,?_⟩
    have eq := WhirHonestReaderReplay.seeded aux l w u x sep u.base.attempts t h b d
    exact (congrArg (fun p => WhirHonestLoop.Run w p
      (WhirHonestProducerPair.output y r s) log) eq).mpr hit
  exact WhirHonestQueryWriter.finishStable aux l f y h w first sep route
    (WhirHonestReaderFixed.sources t u x src) result pair
    ((WhirHonestReaderFixed.ready t u x w).mpr ready) run rows ⟨space.row,space.gate⟩ v ok

theorem finish (first : FirstOnly l) (sep : Separate l)
    (route : test u.base = true) (src : Sources u x)
    (rows : WhirHonestSeedRows.test u x = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (ready : Ready u.base.d u.base.fuel u.aux w x)
    (prod : Produced aux l u x h w)
    (space : Within u (key aux l u w) x.base) (v : ℕ → K)
    (ok : installed aux l u v (family u x h (key aux l u w) (recorded u x w)) w) :
    Success aux l u x h w v := by
  exact finishStable aux l u x h w first sep route src (WhirHonestStableRows.previous u x _ rows)
    result ready prod space v ok

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryTape

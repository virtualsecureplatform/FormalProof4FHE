module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay
public import FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling
public import FormalProof4FHE.HasteBoots.WhirHonestCombinedRun

@[expose] public section
/-! The package and producer logs give a run of the combined verifier
prefix using the updated registry and the recomputed gate root. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryRun
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRegistryPlacement (Within selected transfer)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments install trace attached)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestMatchedSampling (Matched)
open WhirHonestProducerPair (output branches)
open WhirHonestGuardedProducer (checked exact_run)
open WhirHonestCheckedRoutes (test routes)
open WhirHonestLoop (Run)
open WhirRootRegistration (packets)
open WhirGkrLayout (Chain)
open WhirDeltaExecution (Built)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (w : World) (x : InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)

def Registered :=
  ∃ y : InputPlan u, Matched aux l u x fields w y ∧
    ∃ room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y),
      let pkg := entry u.base.d u.base.fuel u.aux w y
      let f := updated aux l u w pkg room
      let h := fields (commitments u y w aux l)
      let p := parent f y w aux l h.header
      packets f.base.reg p = pkg ∧
        ∃ log, Run w (WhirHonestCombined.program (install f y w aux l h)) (p,h.body) log

theorem registered (first : FirstOnly l) (sep : Separate l)
    (pos : 0 < u.base.attempts) (route : test u.base = true)
    (space : Within u (key aux l u w) x.base)
    (matched : ∃ y, Matched aux l u x fields w y) :
    Registered aux l u w x fields := by
  obtain ⟨y,ok⟩ := matched
  have room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y) := by
    obtain ⟨b,d,fit,rfl⟩ := ok.refreshed
    exact transfer u _ x w b d fit space
  refine ⟨y,ok,room,?_⟩
  intro pkg f h p
  have eq : packets f.base.reg p = pkg := selected u _ pkg room p
    (WhirHonestRegistryReplay.selected aux l u w pkg room y first h.header)
  refine ⟨eq,?_⟩
  obtain ⟨r,s,obs,prod⟩ := ok.produced
  have run := prod u.base.attempts pos
  apply WhirHonestCombinedRun.execute aux l f w y h
    x.base.job.layout.plan.left x.base.job.layout.plan.right (r := r) (s := s) (obs := obs)
  · have same := WhirHonestRegistryReplay.replay aux l u w pkg room y sep h
      x.base.job.layout.plan.left x.base.job.layout.plan.right
    have result := congrArg (fun prog => Run w prog (output y r s) obs) same
    exact result.mpr run
  · exact route
  · change ∃ log, Run w (sample f y) (packets f.base.reg p) log
    rw [eq]
    exact ok.sampled

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryRun

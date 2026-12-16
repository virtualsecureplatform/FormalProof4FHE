module
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackRelease
import all FormalProof4FHE.HasteBoots.WhirHonestFallbackTape

@[expose] public section
/-! The recorded sampler returns the same packet even when it selects defaults. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstalledTape
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestStageRegistry (entry Ready payloads)
open WhirHonestReaderFixed (fixed recipe ready)
open WhirHonestReaderTape (recorded messages)
open WhirHonestQueryTape (family)
open WhirHonestRegistryReplay (key)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestQueryWriter (packet)
noncomputable section

private theorem fallback (u : Fixed) (x : InputPlan u) (w : World)
    (bad : ¬ Ready u.base.d u.base.fuel u.aux w x) :
    payloads u.base.d u.base.fuel u.aux w x = (x.base.left.payload,x.base.right.payload) := by
  let p := WhirHonestStagePair.both u.base.d u.base.fuel u.aux x.br x.ks
  have failed : WhirGroundQueries.answer p w = none := by
    cases eq : WhirGroundQueries.answer p w with
    | none => rfl
    | some out =>
      apply False.elim
      apply bad
      unfold Ready
      rw [← WhirHonestStagePair.succeeds]
      exact ⟨out,WhirLifetimeSearch.path p w,Prod.ext eq rfl⟩
  unfold payloads
  unfold p at failed
  rw [failed,Option.getD_none]

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k) (w : World)

theorem replay :
    let t := recorded u x w
    let y := recipe t u x
    payloads u.base.d u.base.fuel u.aux w y = payloads u.base.d u.base.fuel u.aux t y := by
  intro t y
  by_cases ok : Ready u.base.d u.base.fuel u.aux w x
  · exact (messages u x w ok).2
  have left := fallback (fixed t u) y w (fun h => ok ((ready t u x w).mp h))
  have right := fallback (fixed t u) y t
    (fun h => ok (WhirHonestFallbackTape.live u w x ((ready t u x t).mp h)))
  exact left.trans right.symm

theorem exactFamily :
    let t := recorded u x w
    family u x h (key aux l u w) t =
      ⟨t,packet aux l (fixed t u) (recipe t u x) h w⟩ := by
  intro t
  let y := recipe t u x
  have eq : entry u.base.d u.base.fuel u.aux t y = entry u.base.d u.base.fuel u.aux w y :=
    congrArg (WhirHonestPackageSampler.assemble u.aux y) (replay u x w).symm
  exact congrArg (fun pkg => (⟨t,key aux l u w,h,y,some pkg⟩ : WhirHonestAdaptiveRisk.Family u)) eq

end
end FormalProof4FHE.HasteBoots.WhirHonestInstalledTape

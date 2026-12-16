module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarRelease

@[expose] public section
/-! A mismatched key and a failed sampler both retain the same default DEEP value. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFallbackPacket
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestStageRegistry (Ready entry)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestQueryState (finish)
open WhirRootRegistration (packets root)
open WhirAuxFork (Parent)
open WhirHonestCommitPlan (Fields)
open WhirStageReader (Package Spec)
open WhirLookupRegistration (Setup)
open WhirHonestPackageSampler (Recipe)
open WhirOtp (Memory)
open scoped Classical
noncomputable section

def stamp {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pkg : Package l z s t n m k) := pkg.left.payload.out.second.2

private theorem defaultStamp {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (w : World) (x : Recipe l z s t n m k)
    (bad : ¬ Ready pr fuel a w x) :
    stamp (entry pr fuel a w x) = stamp x.base := by
  let p := WhirHonestStagePair.both pr fuel a x.br x.ks
  have noneSeen : WhirGroundQueries.answer p w = none := by
    cases eq : WhirGroundQueries.answer p w with
    | none => rfl
    | some out =>
      apply False.elim
      apply bad
      unfold Ready
      rw [← WhirHonestStagePair.succeeds]
      exact ⟨out,WhirLifetimeSearch.path p w,Prod.ext eq rfl⟩
  let pkg := WhirHonestPackageSampler.fill x (x.base.left.payload,x.base.right.payload)
  have same := WhirHonestPackageWriter.payloads a pkg (WhirHonestPackageSampler.left x)
    (WhirHonestPackageSampler.right x) x.flags
  unfold entry WhirHonestStageRegistry.payloads
  unfold p at noneSeen
  rw [noneSeen,Option.getD_none]
  unfold stamp WhirHonestPackageSampler.assemble
  rw [same.1]
  rfl

theorem actual (u : Fixed) (j : Job u) (t : World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (a : Parent)
    (ne : stamp (packets (compiled (finish u (j,t) rs)).reg a) ≠ stamp j.seed.base) :
    root a = j.key ∧ Ready u.base.d u.base.fuel u.aux t (plan u j) := by
  let f := fixed u j
  let v := WhirHonestReaderFixed.fixed t f
  let y := WhirHonestReaderFixed.recipe t f (plan u j)
  let p := (WhirHonestQueryTape.family f (plan u j) j.h j.key t).2
  let pkg := entry v.base.d v.base.fuel v.aux t y
  have room : Within v j.key pkg := ⟨le_rfl,le_rfl⟩
  change stamp (packets (WhirHonestRegistryUpdate.update v.base.reg
    (WhirHonestAdaptiveRisk.placed v p).1 j.key) a) ≠ stamp j.seed.base at ne
  rw [WhirHonestRegistryUpdate.packet] at ne
  split at ne
  · rename_i eq
    change stamp (if ok : Within v j.key pkg then
      (⟨pkg,ok⟩ : {q // Within v j.key q}) else ⟨_,WhirHonestRegistryPlacement.original v j.key⟩).1 ≠ _ at ne
    rw [dite_eq_left room] at ne
    refine ⟨eq,(WhirHonestReaderFixed.ready t f (plan u j) t).mp ?_⟩
    by_contra bad
    exact ne (defaultStamp v.base.d v.base.fuel v.aux t y bad)
  · exact (ne rfl).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestFallbackPacket

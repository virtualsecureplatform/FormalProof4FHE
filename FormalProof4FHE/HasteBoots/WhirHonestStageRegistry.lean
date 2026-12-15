module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderPair

@[expose] public section
/-! Honest registration from root-indexed recipes in a single world.
Default payloads totalize unused entries. A failed sampler cannot give
a successful run, even when a default happens to match its prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageRegistry
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup)
open WhirStageReader (Spec)
open WhirRootRegistration (Registry packets root)
open WhirHonestLoop (Run)
open WhirHonestPackageSampler (Recipe Pair generate assemble)
open WhirHonestStagePair (both)
open WhirHonestStageFailure (Failure)
open WhirGroundQueries (answer)
open WhirOtp (Memory)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (w : World) (x : Recipe l z s t n m k)

def payloads : Pair x :=
  (answer (both pr fuel a x.br x.ks) w).getD (x.base.left.payload,x.base.right.payload)

def entry := assemble a x (payloads pr fuel a w x)

theorem sampled {pkg} {obs : List Observation} (run : Run w (generate pr fuel a x) pkg obs) :
    entry pr fuel a w x = pkg := by
  obtain ⟨out,ok,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a x).mp run
  have eq : answer (both pr fuel a x.br x.ks) w = some out := congrArg Prod.fst ok
  unfold entry payloads
  rw [eq]
  rfl

def Ready := ¬ Failure pr fuel w _ a x.br ∧ ¬ Failure pr fuel w _ a x.ks

theorem exact_entry :
    (∃ obs, Run w (generate pr fuel a x) (entry pr fuel a w x) obs) ↔ Ready pr fuel a w x := by
  unfold Ready
  rw [← WhirHonestPackageSampler.success]
  constructor
  · rintro ⟨obs,h⟩
    exact ⟨_,obs,h⟩
  · rintro ⟨pkg,obs,h⟩
    rw [sampled pr fuel a w x h]
    exact ⟨obs,h⟩

variable (recipes : Digest → Recipe l z s t n m k)

def registry : Registry l z s t n m k where
  template d := entry pr fuel a w (recipes d)
  left p := (entry pr fuel a w (recipes (root p))).left.payload
  right p := (entry pr fuel a w (recipes (root p))).right.payload

theorem registered (p : Parent) (eq : recipes (root p) = x) :
    (∃ obs, Run w (generate pr fuel a x) (packets (registry pr fuel a w recipes) p) obs) ↔
      Ready pr fuel a w x := by
  subst x
  exact exact_entry pr fuel a w _

end
end FormalProof4FHE.HasteBoots.WhirHonestStageRegistry

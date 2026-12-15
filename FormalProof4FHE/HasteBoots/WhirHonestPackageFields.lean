module
public import FormalProof4FHE.HasteBoots.WhirHonestPackageSampler

@[expose] public section
/-! Transfer both sampler traces to the populated package. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPackageFields
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirStageReader (Spec Package pre resize)
open WhirHonestPackageSampler (Recipe generate left right assemble fill)
open WhirHonestStageReplay (Reads)
open WhirHonestRoutes (Compatible)
open WhirHonestLoop (Run)
open WhirHonestResolved (Fields prover)
open WhirHonestLogs (Local history)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (u : Recipe l z s t n m k)

def Routes := Compatible (resize l u.base.leftWidth).book u.br.src ∧
  Compatible (resize z u.base.rightWidth).book u.ks.src

def Readers (pkg : Package l z s t n m k) (obs : List Observation) :=
  Reads (resize l pkg.leftWidth) pr fuel obs (pre _ pkg.left.payload) ∧
  Reads (resize z pkg.rightWidth) pr fuel obs (pre _ pkg.right.payload)

variable {w : World} {obs : List Observation} {pkg : Package l z s t n m k}

theorem fields (h : Run w (generate pr fuel a u) pkg obs)
    (routes : Routes u) (readers : Readers pr fuel pkg obs) :
    Fields pr fuel a pkg.left (left u) w obs ∧ Fields pr fuel a pkg.right (right u) w obs := by
  obtain ⟨out,run,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a u).mp h
  let p := fill u out
  have eq := WhirHonestPackageWriter.payloads a p (left u) (right u) u.flags
  unfold Readers at readers
  unfold assemble at readers
  rw [eq.1,eq.2] at readers
  have pair := WhirHonestStagePair.emitted pr fuel a u.br u.ks p.left p.right
    (prover pr p.left (left u)) (prover pr p.right (right u)) run readers.1 readers.2
    rfl rfl routes.1 routes.2
  have br := WhirHonestBranchWriter.generated pr fuel a p.left (left u) u.flags.left
    rfl (fun _ => rfl) pair.1
  have ks := WhirHonestBranchWriter.generated pr fuel a p.right (right u) u.flags.right
    rfl (fun _ => rfl) pair.2
  exact ⟨br,ks⟩

theorem stages (h : Run w (generate pr fuel a u) pkg obs)
    (routes : Routes u) (readers : Readers pr fuel pkg obs) :
    Local pr fuel a pkg.left (left u) w ∧ Local pr fuel a pkg.right (right u) w := by
  obtain ⟨br,ks⟩ := fields pr fuel a u h routes readers
  have ok := WhirHonestPackageSampler.truthful pr fuel a u h
  exact ⟨(WhirHonestLogs.local_iff _ _ _ _ _ _).mpr ⟨obs,ok,br⟩,
    (WhirHonestLogs.local_iff _ _ _ _ _ _).mpr ⟨obs,ok,ks⟩⟩

theorem exact_log (h : Run w (generate pr fuel a u) pkg obs) :
    obs = history pr fuel pkg.left w ++ history pr fuel pkg.right w := by
  obtain ⟨out,run,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a u).mp h
  let p := fill u out
  have eq := WhirHonestPackageWriter.payloads a p (left u) (right u) u.flags
  obtain ⟨xs,ys,br,ks,rfl⟩ := (WhirHonestStagePair.split pr fuel a u.br u.ks
    (b := p.left.payload) (d := p.right.payload)).mp run
  rw [← WhirHonestLogs.trace pr fuel a p.left w br,← WhirHonestLogs.trace pr fuel a p.right w ks]
  unfold history assemble
  rw [eq.1,eq.2]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestPackageFields

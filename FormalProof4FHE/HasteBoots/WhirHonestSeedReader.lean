module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryComplete

@[expose] public section
/-! Reader comparisons depend only on the seed's stage messages.
Neither lookup chain replacement nor terminal writing changes them. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSeedReader
open InputIndexedOracle
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry payloads)
open WhirHonestMatchedSampling (Matched)
open WhirHonestLocalReader (Pair Matches)
open WhirHonestPackageSampler (fill left right)
noncomputable section

variable (u : Fixed) (w : World) (x : InputPlan u)

def frames :=
  let msgs := payloads u.base.d u.base.fuel u.aux w x
  Matches msgs.1 ∧ Matches msgs.2

theorem assembled : Pair u (entry u.base.d u.base.fuel u.aux w x) ↔ frames u w x := by
  let msgs := payloads u.base.d u.base.fuel u.aux w x
  have eq := WhirHonestPackageWriter.payloads u.aux (fill x msgs) (left x) (right x) x.flags
  unfold Pair entry WhirHonestPackageSampler.assemble
  rw [eq.1,eq.2]
  rfl

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (y : InputPlan u)

theorem preserved (ok : Matched aux l u x fields w y) :
    Pair u (entry u.base.d u.base.fuel u.aux w y) ↔ frames u w x := by
  rw [assembled]
  obtain ⟨_,_,_,rfl⟩ := ok.refreshed
  rfl

theorem configured (ok : Matched aux l u x fields w y) (setup : WhirHonestReaderPair.Setup u w) :
    frames u w x := by
  obtain ⟨_,run⟩ := ok.sampled
  exact (preserved u w x aux l fields y ok).mp
    ((WhirHonestLocalReader.readers w u y run).mp
      (WhirHonestReaderPair.readers u w y setup run))

end
end FormalProof4FHE.HasteBoots.WhirHonestSeedReader

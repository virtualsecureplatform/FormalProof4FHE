module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer

@[expose] public section
/-! Transfer the two actual draw exclusions to the assembled job.
This step requires no universal condition on padded source entries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks
open InputIndexedOracle
open WhirAuxFork (Parent)
open WhirRootRegistration (root)
open WhirHonestEncodedReader (Bank Uses uses retained)
open WhirHonestReaderSetup (Instance fixed run_iff Plan)
open WhirHonestEncodedSetup (Inputs build)
open WhirHonestStageRegistry (Ready sampled)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (Checks)
open WhirHonestDenominatorPair (Safe)
noncomputable section

variable {w : World}

theorem derive (i : Instance w) (x : Plan i.c w) (p : Parent)
    (b : Bank i.c.rl) (d : Bank i.c.rr) (lb : Uses i.c.l b) (rd : Uses i.c.z d)
    (bs : (b x.br.head).rows = x.br.src.v) (ds : (d x.ks.head).rows = x.ks.src.v)
    (matchRoot : i.recipes (root p) = x) (ready : Ready i.c.d i.c.fuel i.aux w x)
    (safe : Safe x) : Checks (fixed i) (left x) (right x) p := by
  obtain ⟨_,run⟩ := (run_iff i x p matchRoot).mpr ready
  obtain ⟨br,ks⟩ := WhirHonestEncodedPackage.compatible i.c.d i.c.fuel i.aux x b d
    (retained _ _ _ _ w lb) (retained _ _ _ _ w rd) bs ds run
  have eq := sampled i.c.d i.c.fuel i.aux w x run
  refine ⟨br,ks,?_,?_⟩
  · unfold WhirHonestPrelude.job
    rw [← eq]
    exact safe.1
  · unfold WhirHonestPrelude.job
    rw [← eq]
    exact safe.2

theorem checks (u : Inputs w) (x : Plan (build u).c w) (p : Parent)
    (matchRoot : (build u).recipes (root p) = x)
    (ready : Ready u.c.d u.c.fuel u.aux w x) (safe : Safe x) :
    Checks (fixed (build u)) (left x) (right x) p :=
  derive (build u) x p u.br u.ks
    (retained _ _ _ _ w (uses u.c.l u.br)) (retained _ _ _ _ w (uses u.c.z u.ks))
    (by rw [← matchRoot]; rfl) (by rw [← matchRoot]; rfl) matchRoot ready safe

end
end FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks

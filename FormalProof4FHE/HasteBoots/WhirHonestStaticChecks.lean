module
public import FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes

@[expose] public section
/-! Sufficient conditions on the original specifications and selected
source rows. These checks do not require the compiled parent or draws. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStaticChecks
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Spec resize read)
open WhirHonestWorldReader (reader)
open WhirHonestDeepFields (Regular)
open WhirHonestRetries (ValidPadding)
open WhirHonestCompiledFields (Checks)
open WhirHonestPackageSampler (left right)
open WhirHonestReaderSetup (Instance fixed Plan)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirRootRegistration (packets)
noncomputable section

variable {p r : ℕ} (cfg : Spec p r)

def Points := ∀ xs, Regular (cfg.base xs)

theorem resized {q : ℕ} (h : p = q) (ok : Points cfg) : Points (resize cfg h) := by
  subst q
  exact ok

theorem retained (pr : Digest) (fuel : ℕ) (w : World) (ok : Points cfg) :
    Points (reader cfg pr fuel w) := fun xs => ok xs

theorem regular (pr : Digest) (xs : Input) (ok : Points cfg) :
    Regular (read cfg pr xs) := ok xs

structure Layout (c : Case) : Prop where
  routes : WhirHonestCheckedRoutes.test c = true
  br : Points c.l
  ks : Points c.z

variable {w : World} (i : Instance w) (x : Plan i.c w)

theorem checks (ok : Layout i.c) (bl : ValidPadding (left x)) (dr : ValidPadding (right x))
    (p : Parent) : Checks (fixed i) (left x) (right x) p := by
  let pkg := packets (fixed i).base.reg p
  apply WhirHonestCompiledFields.automatic _ _ _ _ _ _ bl dr
  · exact regular _ _ _ (resized _ pkg.leftWidth (retained i.c.l i.c.d i.c.fuel w ok.br))
  · exact regular _ _ _ (resized _ pkg.rightWidth (retained i.c.z i.c.d i.c.fuel w ok.ks))

end
end FormalProof4FHE.HasteBoots.WhirHonestStaticChecks

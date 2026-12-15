module
public import FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling

@[expose] public section
/-! With the template chains as seeds, the joint ROM bound supplies
a filled recipe for every compatible terminal registration. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestParent (digest)
open WhirHonestFourRoots (Roots)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestFixedSampling (bl dr actual commands)
open WhirHonestJointHistory (Complete)
open WhirHonestMatchedSampling (produce Matched Compatible automatic filled)
open WhirHonestMatch (Flat)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestProducerRisk (pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
open WhirHonestLoop (Run)
open WhirHonestGuardedProducer (checked)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)

def seedL (v : Roots) := (recipes (v 0)).base.job.layout.plan.left
def seedR (v : Roots) := (recipes (v 0)).base.job.layout.plan.right

def chosen (w : World) := recipes (digest aux l w (compiled u) u.aux 0 0)

theorem selected (w : World) (ok : FirstOnly l) :
    let x := chosen aux l u recipes w
    recipes (commitments u x w aux l 0) = x :=
  congrArg recipes (WhirHonestRootSchedule.root aux l (compiled u) u.aux
    (bl u recipes) (dr u recipes) w ok)

theorem matched (w : World) (ok : FirstOnly l)
    (done : Complete u.base.d u.base.fuel (actual aux l u recipes fields
      (seedL u recipes) (seedR u recipes) w) w)
    (agree : Compatible aux l u (chosen aux l u recipes w) fields w) :
    ∃ y, Matched aux l u (chosen aux l u recipes w) fields w y := by
  let x := chosen aux l u recipes w
  let v := commitments u x w aux l
  obtain ⟨stage,out,obs,run⟩ := done
  have eq : recipes (v 0) = x := selected aux l u recipes w ok
  apply filled aux l u x fields w stage out obs _ agree
  intro attempts pos
  have h := run attempts pos
  change Run w (checked u.base.d u.base.fuel attempts u.aux x (fields v) v
    (seedL u recipes v) (seedR u recipes v)) out obs at h
  unfold seedL seedR at h
  rw [eq] at h
  exact h

variable (ok : FirstOnly l) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
include ok positive covered

theorem bound :
    law {w | Compatible aux l u (chosen aux l u recipes w) fields w ∧
      ¬ ∃ y, Matched aux l u (chosen aux l u recipes w) fields w y} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  refine (measure_mono ?_).trans (WhirHonestFixedSampling.bound aux l u recipes fields
    (seedL u recipes) (seedR u recipes) ok positive cover covered)
  rintro w ⟨agree,no⟩ done
  exact no (matched aux l u recipes fields w ok done agree)

theorem flat (zero : ∀ r, Flat (recipes r)) :
    law {w | ¬ ∃ y, Matched aux l u (chosen aux l u recipes w) fields w y} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  refine (measure_mono ?_).trans (bound aux l u recipes fields ok positive cover covered)
  intro w no
  exact ⟨automatic aux l u _ fields w (zero (digest aux l w (compiled u) u.aux 0 0)),no⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk

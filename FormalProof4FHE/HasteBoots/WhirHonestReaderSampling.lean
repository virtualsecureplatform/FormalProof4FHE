module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderReplay

@[expose] public section
/-! Recover matching in the reconfigured instance from the original
fixed sampling experiment. The choice of readers costs no new draws. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderSampling
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestReaderFixed (fixed recipe ready)
open WhirHonestReaderReplay (frozen replay compatible)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestMatchedSampling (produce Compatible Matched filled)
open WhirHonestRecipeRisk (chosen seedL seedR selected)
open WhirHonestJointHistory (Complete)
open WhirHonestFixedSampling (actual)
open WhirHonestLoop (Run)
open WhirHonestGuardedProducer (checked)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

theorem matched (first : FirstOnly l) (sep : Separate l)
    (done : Complete u.base.d u.base.fuel (actual aux l u recipes fields
      (seedL u recipes) (seedR u recipes) w) w)
    (agree : Compatible aux l u (chosen aux l u recipes w) fields w) (t : World := w) :
    let x := chosen aux l u recipes w
    ∃ y, Matched aux l (fixed t u) (recipe t u x) (frozen aux l w u x fields) w y := by
  intro x
  let v := commitments u x w aux l
  obtain ⟨stage,out,obs,run⟩ := done
  have eq : recipes (v 0) = x := selected aux l u recipes w first
  refine filled aux l (fixed t u) (recipe t u x) (frozen aux l w u x fields) w
    ((ready t u x w).mpr stage) out obs ?_ (compatible aux l w u x fields sep agree t)
  intro attempts pos
  have h := run attempts pos
  change Run w (checked u.base.d u.base.fuel attempts u.aux x (fields v) v
    (seedL u recipes v) (seedR u recipes v)) out obs at h
  unfold seedL seedR at h
  rw [eq] at h
  erw [replay aux l w u x fields sep attempts t]
  exact h

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderSampling

module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSelection
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReady

@[expose] public section
/-! Any header and body may be written after sampling. No additional
exceptional event is required to reuse a successful sample. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeFilled
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeSelection (edit write)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base sampled chosen)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySchedule (Job)
open WhirHonestQuerySampling (Sampled selected)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestHeader (Header)
open WhirHonestCompleteBody (body)
open WhirHonestRecipeSelection (FirstOnly)
open WhirForkVerifier (Wire)
open WhirFixedAssignment (Fixed)
noncomputable section

variable (u : Fixed) (jobs : Digest → InputPlan u) (room : ∀ i, Within u i (jobs i).base)
    (h : Header) (f : Wire u.base.k) {S R : Type} {q g : ℕ}
    (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
    (fields : WhirHonestFourRoots.Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (w : World)

def updated := fun roots => {fields roots with header := h, body := body f}

theorem kept (j : Job u) (hit : Sampled u jobs aux l fields w j) :
    Sampled u jobs aux l (updated u h f fields) w (edit u h f j) := by
  refine ⟨hit.digest,hit.seed,?_,hit.ready,hit.produced⟩
  exact congrArg (fun a => {a with header := h, body := body f}) hit.header

theorem transfer (first : FirstOnly l)
    (hit : Sampled u jobs aux l fields w (selected u jobs room aux l fields w)) :
    Sampled u jobs aux l (updated u h f fields) w
      (selected u jobs room aux l (updated u h f fields) w) := by
  unfold updated
  rw [write u jobs room h f aux l fields w first]
  exact kept u jobs h f aux l fields w _ hit

theorem reuse (r : Request) (ok : r.table.ready = true) (head : Header)
    (wire : Wire r.table.design.c.k) (first : FirstOnly r.layout) (hit : sampled r ok w) :
    sampled (fill r head wire) ok w :=
  transfer (fixed (base r ok)) (plans (base r ok)) (space (base r ok)) head wire
    r.advice.aux r.layout r.fields w first hit

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeFilled

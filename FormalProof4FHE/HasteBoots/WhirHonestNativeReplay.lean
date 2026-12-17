module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDispatch
public import FormalProof4FHE.HasteBoots.WhirHonestNativeCoverage
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

@[expose] public section
/-! The pre-wire program covers the stage observations of the emitted request. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeCoverage (logged replay)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base)
open WhirHonestCompleteCoverage (covered exposure)
open WhirHonestCompleteFinal (logOf)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySchedule (build task stage)
open WhirHonestQuerySampling (picked selected)
open WhirHonestFixedSampling (Task)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestHeader (Header)
open WhirHonestCompleteBody (body)
open WhirHonestJointHistory (produce)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Wire)
open WhirFixedAssignment (Fixed)
open WhirHonestNativeBounds (Shape)
noncomputable section

variable (u : Fixed) (jobs : Digest → InputPlan u) (room : ∀ i, Within u i (jobs i).base)
    (v : Task u) (h : Header) (f : Wire u.base.k)

def finish : Task u := {v with fields := {v.fields with header := h, body := body f}}

theorem same : produce u.base.d u.base.fuel (finish u v h f) =
    produce u.base.d u.base.fuel v := by
  simp only [finish,produce,WhirHonestProducerPair.generate,WhirHonestProducerPair.br,
    WhirHonestProducerPair.ks,WhirHonestCommitPlan.context]

def trial (w : World) (log : List Observation) :=
  exposure w u (build u jobs room v (value (produce u.base.d u.base.fuel v) w)) log

theorem eq (w : World) (log : List Observation) :
    trial u jobs room (finish u v h f) w log = trial u jobs room v w log := by
  unfold trial
  rw [same]
  cases value (produce u.base.d u.base.fuel v) w with
  | none => rfl
  | some o =>
    cases v
    unfold finish build
    dsimp only
    split <;> rfl

private theorem transfer {S R : Type} {q g : ℕ}
    (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
    (fields : WhirHonestFourRoots.Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (w : World) (first : WhirHonestRecipeSelection.FirstOnly l) (log : List Observation) :
    exposure w u (selected u jobs room aux l fields w) log →
    exposure w u (selected u jobs room aux l
      (fun roots => {fields roots with header := h, body := body f}) w) log := by
  have update : task u jobs aux l (fun roots =>
      {fields roots with header := h, body := body f}) w =
      finish u (task u jobs aux l fields w) h f := by
    rw [picked u jobs aux l _ w first,picked u jobs aux l fields w first]
    rfl
  have e := eq u jobs room (task u jobs aux l fields w) h f w log
  rw [← update] at e
  exact Eq.mpr e

theorem stageLog (r : Request) (ok : r.table.ready = true) (s : Shape r ok)
    (head : Header) (wire : Wire r.table.design.c.k) (w : World) :
    covered (fill r head wire) ok w (logOf (replay r ok) w) := by
  have first : WhirHonestRecipeSelection.FirstOnly r.layout := by
    rw [s.mode]
    exact WhirHonestRecipeSelection.single
  exact transfer (fixed (base r ok)) (plans (base r ok)) (space (base r ok))
    head wire r.advice.aux r.layout r.fields w first _ (logged r ok s w)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeReplay

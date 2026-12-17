module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecord
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

@[expose] public section
/-! Writing the proof cannot change the sampled arithmetic assignment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSelection
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeReplay (finish same)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestCompleteIssue (assignment)
open WhirHonestCompleteInstalled (target)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySchedule (Job build task)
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
noncomputable section

variable (u : Fixed) (jobs : Digest → InputPlan u) (room : ∀ i, Within u i (jobs i).base)
    (v : Task u) (h : Header) (f : Wire u.base.k)

def edit (j : Job u) : Job u := {j with h := {j.h with header := h, body := body f}}

def choose (w : World) := build u jobs room v (value (produce u.base.d u.base.fuel v) w)

theorem update (w : World) :
    choose u jobs room (finish u v h f) w = edit u h f (choose u jobs room v w) := by
  unfold choose
  rw [same]
  cases value (produce u.base.d u.base.fuel v) w with
  | none => rfl
  | some o =>
    cases v
    unfold finish build
    dsimp only
    split <;> rfl

theorem write {S R : Type} {q g : ℕ}
    (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
    (fields : WhirHonestFourRoots.Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (w : World) (first : WhirHonestRecipeSelection.FirstOnly l) :
    selected u jobs room aux l (fun roots => {fields roots with header := h, body := body f}) w =
      edit u h f (selected u jobs room aux l fields w) := by
  have e : task u jobs aux l (fun roots =>
      {fields roots with header := h, body := body f}) w =
      finish u (task u jobs aux l fields w) h f := by
    rw [picked u jobs aux l _ w first,picked u jobs aux l fields w first]
    rfl
  have a := update u jobs room (task u jobs aux l fields w) h f w
  rw [← e] at a
  exact a

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout)
    (fields : WhirHonestFourRoots.Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (w : World)

def atJob (j : Job u) := target aux l u w j

private theorem sameJob (j : Job u) : atJob u aux l w (edit u h f j) = atJob u aux l w j := rfl

def sampledTarget := atJob u aux l w (selected u jobs room aux l fields w)

theorem kept (first : WhirHonestRecipeSelection.FirstOnly l) :
    sampledTarget u jobs room aux l
      (fun roots => {fields roots with header := h, body := body f}) w =
      sampledTarget u jobs room aux l fields w := by
  exact (congrArg (atJob u aux l w) (write u jobs room h f aux l fields w first)).trans
    (sameJob u h f aux l w (selected u jobs room aux l fields w))

def forRequest (r : Request) (ok : r.table.ready = true) :=
  sampledTarget (fixed (base r ok)) (plans (base r ok)) (space (base r ok))
    r.advice.aux r.layout r.fields w

theorem unchanged (r : Request) (ok : r.table.ready = true)
    (head : Header) (wire : Wire r.table.design.c.k)
    (first : WhirHonestRecipeSelection.FirstOnly r.layout) :
    forRequest w (fill r head wire) ok = forRequest w r ok :=
  kept (fixed (base r ok)) (plans (base r ok)) (space (base r ok)) head wire
    r.advice.aux r.layout r.fields w first

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSelection

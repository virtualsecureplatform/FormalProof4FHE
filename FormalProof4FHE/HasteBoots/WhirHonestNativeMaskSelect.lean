module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProducer
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFilled
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

@[expose] public section
/-! Separate the initial roots and branch output from the selected stage sampler. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelect
open InputIndexedOracle NativeTranscript
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base sampled chosen)
open WhirHonestCompleteCoverage (finished producer)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQueryPhases (task)
open WhirHonestQuerySchedule (build Job)
open WhirHonestJointHistory (produce)
open WhirHonestDenominatorPair (Pair)
open WhirHonestFourRoots (Roots)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeRecord (start)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable (r : Request) (ok : r.table.ready = true)
local notation "I" => base r ok
local notation "F" => fixed I
abbrev Output := Pair (F).base.br (F).base.ks (F).base.n (F).base.m
def attempt (rs : Roots) :=
  produce (F).base.d (F).base.fuel (task F (plans I) r.fields rs)
def select (rs : Roots) (out : Option (Output r ok)) :=
  build F (plans I) (space I) (task F (plans I) r.fields rs) out
def prepared (w : World) (j : Job F) :=
  Ready (F).base.d (F).base.fuel (F).aux w (WhirHonestQuerySchedule.plan F j)

variable (w : World)
theorem selection :
    let rs := value (start r ok) w
    chosen r ok w = select r ok rs (value (attempt r ok rs) w) := by
  unfold chosen WhirHonestQuerySampling.selected WhirHonestQuerySchedule.chosen
    WhirHonestQuerySchedule.task WhirHonestAdaptivePlan.pick WhirHonestFixedSampling.program
  rw [WhirHonestAdaptivePlan.result]
  rfl

private theorem complete (u : WhirFixedAssignment.Fixed)
    (jobs : NativeRootMessage.Digest → WhirHonestPackageRun.InputPlan u)
    (room : ∀ i, WhirHonestRegistryPlacement.Within u i (jobs i).base)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout)
    (fields : Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (first : FirstOnly l)
    (done : let v := WhirHonestQuerySchedule.task u jobs aux l fields w
            finished w ⟨_,WhirHonestGuardedProducer.checked u.base.d u.base.fuel 1 v.memory
              v.recipe v.fields v.roots v.left v.right⟩)
    (stage : Ready u.base.d u.base.fuel u.aux w
      (WhirHonestQuerySchedule.plan u (WhirHonestQuerySampling.selected u jobs room aux l fields w))) :
    WhirHonestQuerySampling.Sampled u jobs aux l fields w
      (WhirHonestQuerySampling.selected u jobs room aux l fields w) := by
  obtain ⟨out,obs,run⟩ := done
  exact WhirHonestQuerySampling.install u jobs room aux l fields w first out obs run stage

set_option maxHeartbeats 700000 in
theorem sufficient (first : FirstOnly r.layout) (done : finished w (producer r ok w))
    (stage : prepared r ok w (chosen r ok w)) : sampled r ok w := by
  unfold prepared chosen at stage
  exact complete w F (plans I) (space I) r.advice.aux r.layout r.fields first done stage
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelect

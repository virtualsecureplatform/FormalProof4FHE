module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePair
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

@[expose] public section
/-! Reuse the fixed branch producer when a submission fills the stage headers and proof body. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteCoverage
open InputIndexedOracle NativeTranscript
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base chosen sampled)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySampling (picked install)
open WhirHonestQuerySchedule (task stage)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestGuardedProducer (checked)
open WhirHonestLoop (Run)
open WhirForkExecution (Check)
open WhirHonestCompleteClear (Safe)
open WhirSharedMachine (shared)
noncomputable section

variable (u : Request) (ok : u.table.ready = true) (w : World)

abbrev seed := fixed (base u ok)

def producer : Σ A : Type, Check A :=
  let v := task (seed u ok) (plans (base u ok)) u.advice.aux u.layout u.fields w
  ⟨_,checked (seed u ok).base.d (seed u ok).base.fuel 1 v.memory v.recipe v.fields v.roots v.left v.right⟩

def finished (p : Σ A : Type, Check A) := ∃ out obs, Run w p.2 out obs

theorem branch (first : FirstOnly u.layout) (hit : sampled u ok w) :
    finished w (producer u ok w) := by
  let j := chosen u ok w
  obtain ⟨a,b,obs,run⟩ := hit.produced
  have done := run 1 (by decide)
  have eq : j.seed = WhirHonestRecipeRisk.chosen u.advice.aux u.layout
      (seed u ok) (plans (base u ok)) w :=
    hit.seed.trans (congrArg _ hit.digest)
  unfold finished producer
  rw [picked (seed u ok) (plans (base u ok)) u.advice.aux u.layout u.fields w first]
  refine ⟨((j.b,a),(j.d,b)),obs,?_⟩
  change (chosen u ok w).seed = _ at eq
  rw [hit.header,eq] at done
  exact done

def exposure (a : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job a)
    (log : List Observation) :=
  (OracleProgram.run (stage a j) (shared w)).run.2.Sublist log

def covered (log : List Observation) :=
  exposure w (fixed (base u ok)) (WhirHonestQuerySampling.selected (fixed (base u ok))
    (plans (base u ok)) (space (base u ok)) u.advice.aux u.layout u.fields w) log

private theorem ready (a : WhirFixedAssignment.Fixed) (x : WhirHonestPackageRun.InputPlan a)
    (pos : 0 < a.base.fuel) (log : List Observation)
    (safe : Safe a.base.d a.base.fuel w log)
    (sub : (OracleProgram.run (WhirHonestPackageRun.sample a x) (shared w)).run.2.Sublist log) :
    WhirHonestStageRegistry.Ready a.base.d a.base.fuel a.aux w x := by
  by_contra bad
  have fail : WhirGroundQueries.answer (WhirHonestPackageRun.sample a x) w = none := by
    unfold WhirGroundQueries.answer
    cases h : (OracleProgram.run (WhirHonestPackageRun.sample a x) (shared w)).run.1 with
    | none => rfl
    | some msg =>
      exfalso
      apply bad
      apply (WhirHonestPackageSampler.success a.base.d a.base.fuel a.aux x).mp
      exact ⟨msg,_,Prod.ext h rfl⟩
  obtain ⟨tag,pre,exhaust,obs⟩ := WhirHonestStageExposure.combined a.base.d a.base.fuel w pos a.aux x fail
  obtain ⟨o,mem,h⟩ := List.any_eq_true.mp obs
  exact safe.enough tag pre (List.any_eq_true.mpr ⟨o,sub.subset mem,h⟩) exhaust

private theorem enough (a : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job a)
    (pos : 0 < a.base.fuel) (log : List Observation)
    (safe : Safe a.base.d a.base.fuel w log)
    (sub : exposure w a j log) :
    WhirHonestStageRegistry.Ready a.base.d a.base.fuel a.aux w (WhirHonestQuerySchedule.plan a j) :=
  ready w (WhirHonestQuerySchedule.fixed a j) (WhirHonestQuerySchedule.plan a j) pos log safe sub

private theorem combined (a : WhirFixedAssignment.Fixed)
    (recipes : NativeRootMessage.Digest → WhirHonestPackageRun.InputPlan a)
    (room : ∀ d, WhirHonestRegistryPlacement.Within a d (recipes d).base)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout)
    (fields : WhirHonestFourRoots.Roots → WhirHonestCommitPlan.Fields a.base.index a.base.k)
    (first : FirstOnly layout) (pos : 0 < a.base.fuel)
    (done : let v := task a recipes aux layout fields w
            finished w ⟨_,checked a.base.d a.base.fuel 1 v.memory v.recipe v.fields v.roots v.left v.right⟩)
    (log : List Observation) (safe : Safe a.base.d a.base.fuel w log)
    (sub : exposure w a (WhirHonestQuerySampling.selected a recipes room aux layout fields w) log) :
    WhirHonestQuerySampling.Sampled a recipes aux layout fields w
      (WhirHonestQuerySampling.selected a recipes room aux layout fields w) := by
  obtain ⟨out,xs,run⟩ := done
  exact install a recipes room aux layout fields w first out xs run
    (enough w a (WhirHonestQuerySampling.selected a recipes room aux layout fields w) pos log safe sub)

theorem collect (first : FirstOnly u.layout) (pos : 0 < (seed u ok).base.fuel)
    (done : finished w (producer u ok w)) (log : List Observation)
    (safe : Safe (seed u ok).base.d (seed u ok).base.fuel w log) (sub : covered u ok w log) :
    sampled u ok w := by
  exact combined w (fixed (base u ok)) (plans (base u ok)) (space (base u ok)) u.advice.aux
    u.layout u.fields first pos done log safe sub

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteCoverage

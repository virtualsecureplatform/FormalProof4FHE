module
public import FormalProof4FHE.HasteBoots.WhirHonestQuerySampling
public import FormalProof4FHE.HasteBoots.WhirHonestQueryDraw

@[expose] public section
/-! Honest completion with terminal queries derived from the producer
and readers derived from the resulting stage transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryCompletion
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job fixed plan program)
open WhirHonestQuerySampling (selected Sampled report)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout standalone)
open WhirOodBinding (Auxiliary)
open WhirHonestRegistryReplay (key)
open WhirHonestReaderTape (recorded)
open WhirHonestQueryDraw (success)
open WhirHonestProducerRisk (pool)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
open WhirHonestRegistryWriter (Sources)
open WhirHonestCheckedRoutes (test)
open WhirGoldFour (K)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (v : ℕ → K)

def Completed (w : World) :=
  let j := selected u recipes space aux l fields w
  Sampled u recipes aux l fields w j ∧
    WhirHonestQueryTape.Success aux l (fixed u j) (plan u j) j.h w v

private theorem readout {A : Type} (p : OracleProgram.Program (Job u × World)) (j : Job u)
    (w : World) (producer : OracleProgram.Program A) (cap : ℕ)
    (log : WhirHonestQuerySchedule.Report w p j producer (WhirHonestQuerySchedule.stage u j) cap)
    (draw : success aux l u v (value p w) w) :
    success aux l u v (j,recorded (fixed u j) (plan u j) w) w := by
  have eq : value p w = (j,recorded (fixed u j) (plan u j) w) := log.1
  rw [eq] at draw
  exact draw

variable (tries : 0 < u.base.attempts) (route : test u.base = true)
    (sources : ∀ r, Sources u (recipes r)) (rows : ∀ r, WhirHonestSeedRows.test u (recipes r) = true)
    (stable : ∀ r, WhirHonestStableRows.test u (recipes r) r = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
include tries route sources stable result

theorem finishStable (first : FirstOnly l) (sep : Separate l) (w : World) (j : Job u)
    (hit : Sampled u recipes aux l fields w j)
    (draw : success aux l u v (j,recorded (fixed u j) (plan u j) w) w) :
    WhirHonestQueryTape.Success aux l (fixed u j) (plan u j) j.h w v := by
  let f := fixed u j
  let y := plan u j
  have r : test f.base = true :=
    (WhirHonestQueryFixed.routes u j.key j.seed j.b j.d j.pos j.room).trans route
  have src : Sources u j.seed := by rw [hit.seed]; exact sources _
  have check : WhirHonestStableRows.test f y (key aux l f w) = true := by
    refine (WhirHonestStableRows.retarget u j.seed j.key j.b j.d j.pos j.room _).trans ?_
    rw [hit.seed]
    exact stable _
  have prod : WhirHonestQueryWriter.Produced aux l f y j.h w := by
    obtain ⟨a,b,obs,run⟩ := hit.produced
    let p := j.seed.base.job.layout.plan
    refine ⟨p.left,p.right,a,b,obs,?_⟩
    have eq := WhirHonestQueryFixed.replay u j.key j.seed j.b j.d j.pos j.room
      aux l w sep u.base.attempts j.h
    exact (congrArg (fun prog => WhirHonestLoop.Run w prog
      (WhirHonestProducerPair.output y a b) obs) eq).mpr (run u.base.attempts tries)
  have dig : j.key = key aux l f w := hit.digest
  change WhirHonestAdaptiveRisk.installed aux l f v
    (WhirHonestQueryTape.family f y j.h j.key (recorded f y w)) w at draw
  rw [dig] at draw
  exact WhirHonestQueryTape.finishStable aux l f y j.h w first sep r
    (WhirHonestQueryFixed.sources u j.key j.seed j.b j.d j.pos j.room src) check result hit.ready
    prod ⟨le_rfl,le_rfl⟩ v draw

private theorem actual (first : FirstOnly l) (sep : Separate l) (w : World)
    (p : OracleProgram.Program (Job u × World)) (j : Job u)
    (a : WhirHonestFixedSampling.Task u)
    (log : WhirHonestQuerySchedule.Report w p j
      (WhirHonestJointHistory.produce u.base.d u.base.fuel a)
      (WhirHonestQuerySchedule.stage u j) (commands l u))
    (hit : Sampled u recipes aux l fields w j)
    (ok : success aux l u v (value p w) w)
    (hj : j = selected u recipes space aux l fields w) :
    Completed u recipes space aux l fields v w := by
  have draw := readout u aux l v p j w _ _ log ok
  have done := finishStable u recipes aux l fields v tries route sources stable result first sep w j hit draw
  subst j
  exact ⟨hit,done⟩

omit stable
include rows

theorem finish (first : FirstOnly l) (sep : Separate l) (w : World) (j : Job u)
    (hit : Sampled u recipes aux l fields w j)
    (draw : success aux l u v (j,recorded (fixed u j) (plan u j) w) w) :
    WhirHonestQueryTape.Success aux l (fixed u j) (plan u j) j.h w v := by
  exact finishStable u recipes aux l fields v tries route sources
    (fun r => WhirHonestStableRows.previous u _ r (rows r)) result first sep w j hit draw

variable (positive : 0 < u.base.fuel) (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
    (grind : g = 17 ∨ g = 18)
include positive covered grind

set_option maxHeartbeats 500000 in
theorem bound (first : FirstOnly l) (sep : Separate l) :
    law {w | ¬ Completed u recipes space aux l fields v w} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux l u := by
  let pick := program u recipes space aux l fields
  have le (w) : cost pick w ≤ commands l u := (report u recipes space aux l fields w first).2.1
  have seed := WhirHonestQuerySampling.bound u recipes space aux l fields first positive cover covered
  have draw := WhirHonestQueryDraw.bound aux l u v pick first grind positive le
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add seed draw))
  intro w bad
  let j := selected u recipes space aux l fields w
  by_cases hit : Sampled u recipes aux l fields w j
  · right
    intro ok
    exact bad (actual u recipes space aux l fields v tries route sources
      (fun r => WhirHonestStableRows.previous u _ r (rows r)) result
      first sep w (program u recipes space aux l fields) (selected u recipes space aux l fields w)
      (WhirHonestQuerySchedule.task u recipes aux l fields w)
      (report u recipes space aux l fields w first) hit ok rfl)
  · exact .inl hit

theorem single :
    law {w | ¬ Completed u recipes space aux standalone fields v w} ≤
      risk (commands standalone u) 1 cover.card + (commands standalone u : ENNReal) * loss u.base.fuel +
        WhirHonestAdaptiveRisk.risk aux standalone u :=
  bound u recipes space aux standalone fields v tries route sources rows result positive cover
    covered grind WhirHonestRecipeSelection.single WhirHonestEarlyRoots.single

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryCompletion

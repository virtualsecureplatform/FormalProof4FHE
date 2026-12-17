module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePair

@[expose] public section
/-! Recover a valid writer directly from the collector sample and static table checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteInstalled
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestRegistryPlacement (Within)
open WhirHonestRegistryReplay (key)
open WhirHonestCommitPlan (Fields)
open WhirHonestStageRegistry (entry Ready)
open WhirHonestCheckedRoutes (test)
open WhirHonestRegistryWriter (Sources)
open WhirHonestAdaptiveRisk (installed Family)
open WhirHonestReaderFixed (fixed recipe)
open WhirHonestReaderTape (recorded messages agree)
open WhirHonestQueryWriter (Produced Completed packet)
open WhirGoldFour (K)
open WhirHonestQuerySchedule (Job)
open WhirHonestQuerySampling (Sampled)
open WhirHonestRegistryReplay (updated)
open WhirHonestCompiledWriter (Valid)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k) (w : World)

abbrev reader := recipe (recorded u x w) u x

abbrev placed (space : Within u (key aux l u w) x.base) :=
  let f := fixed (recorded u x w) u
  let y := reader u x w
  updated aux l f w (entry f.base.d f.base.fuel f.aux w y) ⟨space.row,space.gate⟩

theorem writer (first : FirstOnly l) (sep : Separate l)
    (route : test u.base = true) (src : Sources u x)
    (rows : WhirHonestStableRows.test u x (key aux l u w) = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (ready : Ready u.base.d u.base.fuel u.aux w x)
    (prod : Produced aux l u x h w)
    (space : Within u (key aux l u w) x.base) :
    ∃ r s, Valid (placed aux l u x w space) (reader u x w) w aux l h r s := by
  let t := recorded u x w
  let f := fixed t u
  let y := recipe t u x
  have pair := (WhirHonestSeedReader.assembled f w y).mpr (agree u x w ready)
  have run : Produced aux l f y h w := by
    obtain ⟨b,d,r,s,log,hit⟩ := prod
    refine ⟨b,d,r,s,log,?_⟩
    have eq := WhirHonestReaderReplay.seeded aux l w u x sep u.base.attempts t h b d
    exact (congrArg (fun p => WhirHonestLoop.Run w p
      (WhirHonestProducerPair.output y r s) log) eq).mpr hit
  exact WhirHonestQueryWriter.validStable aux l f y h w first sep route
    (WhirHonestReaderFixed.sources t u x src) result pair
    ((WhirHonestReaderFixed.ready t u x w).mpr ready) run rows ⟨space.row,space.gate⟩

section
open WhirHonestQuerySchedule (plan)
open WhirHonestCompiledWriter (commitments)
variable (recipes : Digest → InputPlan u) (j : Job u)

abbrev target := placed aux l (WhirHonestQuerySchedule.fixed u j) (plan u j) w ⟨le_rfl,le_rfl⟩
abbrev selected := reader (WhirHonestQuerySchedule.fixed u j) (plan u j) w

theorem valid (tries : 0 < u.base.attempts) (route : test u.base = true)
    (sources : ∀ r, Sources u (recipes r))
    (stable : ∀ r, WhirHonestStableRows.test u (recipes r) r = true)
    (result : u.claim.output = WhirPbsRelation.result u.claim)
    (first : FirstOnly l) (sep : Separate l)
    (fields : WhirHonestFourRoots.Roots → Fields u.base.index u.base.k)
    (hit : Sampled u recipes aux l fields w j) :
    ∃ r s, Valid (target aux l u w j) (selected u w j) w aux l j.h r s := by
  let f := WhirHonestQuerySchedule.fixed u j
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
  exact writer aux l f y j.h w first sep r
    (WhirHonestQueryFixed.sources u j.key j.seed j.b j.d j.pos j.room src) check result hit.ready prod ⟨le_rfl,le_rfl⟩
end

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteInstalled

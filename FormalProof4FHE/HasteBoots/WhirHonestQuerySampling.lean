module
public import FormalProof4FHE.HasteBoots.WhirHonestQuerySchedule

@[expose] public section
/-! The original joint risk covers the producer and the subsequent
stage sampler with both terminal queries rebuilt from its output. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQuerySampling
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgramMachine (step)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job fixed plan task program scheduled build)
open WhirHonestRetarget (Positions)
open WhirHonestAdaptivePlan (value pick)
open WhirHonestFixedSampling (Task commands selected_job bl dr)
open WhirHonestRecipeRisk (seedL seedR chosen)
open WhirHonestJointHistory (produce)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestDenominatorPair (Pair)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestCompiledWriter (commitments)
open WhirHonestRegistryReplay (key)
open WhirHonestStageRegistry (Ready)
open WhirHonestGuardedProducer (checked)
open WhirHonestLoop (Run)
open WhirHonestProducerRisk (pool success)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

abbrev selected := WhirHonestQuerySchedule.chosen u recipes space aux l fields w

structure Sampled (j : Job u) : Prop where
  digest : j.key = key aux l u w
  seed : j.seed = recipes j.key
  header : j.h = fields (commitments u j.seed w aux l)
  ready : Ready u.base.d u.base.fuel u.aux w (plan u j)
  produced : ∃ r s obs, ∀ attempts : ℕ, 0 < attempts →
    Run w (checked u.base.d u.base.fuel attempts u.aux j.seed j.h
      (commitments u j.seed w aux l) j.seed.base.job.layout.plan.left
      j.seed.base.job.layout.plan.right) ((j.b,r),(j.d,s)) obs

private theorem picked (first : FirstOnly l) :
    let x := chosen aux l u recipes w
    let v := commitments u x w aux l
    task u recipes aux l fields w =
      ⟨u.aux,x,fields v,v,x.base.job.layout.plan.left,x.base.job.layout.plan.right⟩ := by
  intro x v
  refine (selected_job aux l u recipes fields (seedL u recipes) (seedR u recipes)
    first w).1.trans ?_
  change (⟨u.aux,x,fields v,v,seedL u recipes v,seedR u recipes v⟩ : Task u) = _
  have eq : recipes (v 0) = x := WhirHonestRecipeRisk.selected aux l u recipes w first
  unfold seedL seedR
  rw [eq]

private theorem install (first : FirstOnly l) (out : Pair u.base.br u.base.ks u.base.n u.base.m)
    (obs : List Observation)
    (ok : let v := task u recipes aux l fields w
          Run w (checked u.base.d u.base.fuel 1 v.memory v.recipe v.fields v.roots
            v.left v.right) out obs)
    (stage : Ready u.base.d u.base.fuel u.aux w
      (plan u (selected u recipes space aux l fields w))) :
    Sampled u recipes aux l fields w (selected u recipes space aux l fields w) := by
  let x := chosen aux l u recipes w
  let v := commitments u x w aux l
  have eq : recipes (v 0) = x := WhirHonestRecipeRisk.selected aux l u recipes w first
  have root : v 0 = key aux l u w := WhirHonestRootSchedule.root aux l (compiled u)
    u.aux (bl u recipes) (dr u recipes) w first
  dsimp only at ok
  rw [picked u recipes aux l fields w first] at ok
  have loc := WhirHonestChainPosition.pair u.base.d u.base.fuel 1 u.aux x _ _ _ _ ok
  have pos : Positions (recipes (v 0)) out.1.1 out.2.1 := by
    rw [eq]
    exact ⟨loc.1,loc.2⟩
  let a := x.base.job.layout.plan
  let j : Task u := ⟨u.aux,x,fields v,v,a.left,a.right⟩
  have raw : value (produce u.base.d u.base.fuel j) w = some out :=
    congrArg Prod.fst ((WhirHonestGuardedProducer.exact_run _ _ _ _ _ _ _ _ _ _).mp ok).1
  have hit : selected u recipes space aux l fields w =
      ⟨v 0,recipes (v 0),fields v,out.1.1,out.2.1,pos,space (v 0)⟩ := by
    unfold selected WhirHonestQuerySchedule.chosen
    rw [picked u recipes aux l fields w first]
    change build u recipes space j (value (produce u.base.d u.base.fuel j) w) = _
    rw [raw]
    unfold build
    dsimp only
    rw [dite_eq_left pos]
  rw [hit] at stage ⊢
  refine ⟨root,rfl,?_,stage,out.1.2,out.2.2,obs,?_⟩
  · change fields v = fields (commitments u (recipes (v 0)) w aux l)
    rw [eq]
  · intro attempts tries
    change Run w (checked u.base.d u.base.fuel attempts u.aux (recipes (v 0))
      (fields v) (commitments u (recipes (v 0)) w aux l)
      (recipes (v 0)).base.job.layout.plan.left (recipes (v 0)).base.job.layout.plan.right) out obs
    rw [eq]
    exact WhirHonestRetryExtension.guarded u.base.d u.base.fuel (show 1 ≤ attempts from tries)
      u.aux x (fields v) v a.left a.right ok

private theorem exposeReport {A B C : Type} {D : C → Type}
    (p : OracleProgram.Program A) (f : A → OracleProgram.Program B) (make : A → B → C)
    (g : ∀ c, OracleProgram.Program (D c)) (i j k : ℕ)
    (ok : WhirHonestQuerySchedule.Outcome w p f make g i j k)
    (prog : OracleProgram.Program (C × World)) (a : A) (c : C) (q : ℕ)
    (ep : prog = OracleProgram.bind p fun x => OracleProgram.bind (f x) fun b =>
      WhirPreludeReplay.observe (g (make x b)) (fun log => (make x b,WhirPreludeCases.tape log)))
    (ea : a = value p w) (ec : c = make a (value (f a) w)) (eq : q = i+(j+k)) :
    WhirHonestQuerySchedule.Report w prog c (f a) (g c) q := by
  subst prog c a q
  exact ok

theorem report (first : FirstOnly l) :
    let v := task u recipes aux l fields w
    let j := selected u recipes space aux l fields w
    WhirHonestQuerySchedule.Report w (program u recipes space aux l fields) j
      (produce u.base.d u.base.fuel v) (WhirHonestQuerySchedule.stage u j) (commands l u) :=
  exposeReport w _ _ _ _ _ _ _ (scheduled u recipes space aux l fields w first)
    (program u recipes space aux l fields) (task u recipes aux l fields w)
    (selected u recipes space aux l fields w) (commands l u) rfl rfl rfl rfl

private theorem successful (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover)
    (prog : OracleProgram.Program (Job u × World)) (cap : ℕ)
    (v : Task u) (j : Job u)
    (outside : w ∉ WhirHonestSampleCompletion.exceptionSet step prog cap cover
      u.base.d 1 u.base.fuel)
    (log : WhirHonestQuerySchedule.Report w prog j (produce u.base.d u.base.fuel v)
      (WhirHonestQuerySchedule.stage u j) cap)
    (hv : v = task u recipes aux l fields w)
    (hj : j = selected u recipes space aux l fields w) :
    Sampled u recipes aux l fields w j := by
  have sub : pool v.recipe ⊆ cover := by
    rw [hv,picked u recipes aux l fields w first]
    exact covered (key aux l u w)
  obtain ⟨out,obs,ok,_⟩ := success v.recipe step prog u.base.d cap 1 u.base.fuel cover v.memory
    v.fields v.roots v.left v.right positive (by decide) outside sub log.2.2.1
  have ready := WhirHonestStageHistory.ready step prog u.base.d u.base.fuel cap u.aux (plan u j)
    positive (fun h => outside (.inr h)) log.2.2.2
  subst v j
  exact install u recipes space aux l fields w first out obs ok ready

theorem bound (first : FirstOnly l) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover) :
    law {world | ¬ Sampled u recipes aux l fields world
      (selected u recipes space aux l fields world)} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  let prog := program u recipes space aux l fields
  let cap := commands l u
  refine (measure_mono ?_).trans (WhirHonestSampleCompletion.charge step prog cap cover
    u.base.d 1 u.base.fuel)
  intro world bad
  by_contra outside
  apply bad
  exact successful u recipes space aux l fields world first positive cover covered prog cap
    _ _ outside (report u recipes space aux l fields world first) rfl rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestQuerySampling

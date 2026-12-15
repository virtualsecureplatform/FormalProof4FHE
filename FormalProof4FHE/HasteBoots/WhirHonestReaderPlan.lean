module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderTape
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan

@[expose] public section
/-! Select an installation with readers determined by the recorded
seed transcript. All local evaluations on the tape cost no oracle calls. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderPlan
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirHonestFourRoots (Roots)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestFixedSampling (Task bl dr commands selected_job)
open WhirHonestRecipeRisk (seedL seedR chosen)
open WhirHonestMatchedSampling (Matched)
open WhirHonestRefresh (Fits)
open WhirHonestRegistryReplay (key)
open WhirHonestStageRegistry (entry Ready)
open WhirHonestProducerPair (output)
open WhirHonestJointHistory (produce)
open WhirHonestDenominatorPair (Pair)
open WhirHonestAdaptivePlan (Packet value cost result charge fill pick packet)
open WhirHonestReaderTape (recorded messages)
open WhirHonestReaderFixed (fixed recipe)
open WhirHonestReaderReplay (frozen replay)
open WhirPreludeReplay (observe observed)
open WhirPreludeCases (tape)
open scoped Classical
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)

abbrev Selection := Σ t : World, Packet (fixed t u)

def build (j : Task u) (out : Option (Pair u.base.br u.base.ks u.base.n u.base.m))
    (obs : List Observation) : Selection u :=
  let t := tape obs
  let y := fill (fixed t u) (recipe t u j.recipe) out
  ⟨t,j.roots 0,j.fields,y,some (entry u.base.d u.base.fuel u.aux t y)⟩

def resume (j : Task u) :=
  OracleProgram.bind (produce u.base.d u.base.fuel j) fun out =>
    observe (sample u j.recipe) (build u j out)

def select := OracleProgram.bind (pick aux l u recipes fields) (resume u)

private theorem appendCost {A B : Type} (p : Program A) (f : A → Program B) (w : World)
    {i j : ℕ} (hp : cost p w ≤ i) (hf : ∀ a, cost (f a) w ≤ j) :
    cost (OracleProgram.bind p f) w ≤ i + j := by
  rw [charge]
  exact Nat.add_le_add hp (hf _)

theorem bounded (first : FirstOnly l) (w : World) :
    cost (select aux l u recipes fields) w ≤ commands l u := by
  unfold select commands WhirHonestJointHistory.limit
  apply appendCost _ _ w (selected_job aux l u recipes fields (seedL u recipes)
    (seedR u recipes) first w).2.le
  intro j
  unfold resume
  apply appendCost _ _ w (WhirHonestProducerCost.pair u.base.d u.base.fuel 1 (shared w)
    j.memory j.recipe j.fields j.roots j.left j.right)
  intro out
  unfold cost
  rw [observed]
  exact WhirHonestStageRisk.packageCost u.base.d u.base.fuel (shared w) u.aux j.recipe

variable (w : World) (x : InputPlan u)

def job : Task u :=
  let v := commitments u x w aux l
  ⟨u.aux,x,fields v,v,x.base.job.layout.plan.left,x.base.job.layout.plan.right⟩

private theorem recover (t : World) (y : InputPlan (fixed t u)) (sep : Separate l)
    (ok : Matched aux l (fixed t u) (recipe t u x) (frozen aux l w u x fields) w y) :
    fill (fixed t u) (recipe t u x)
      (value (produce u.base.d u.base.fuel (job aux l u fields w x)) w) = y := by
  obtain ⟨r,s,obs,h⟩ := ok.produced
  have run := h 1 (by decide)
  dsimp only at run
  rw [ok.roots] at run
  obtain ⟨b,d,fit,rfl⟩ := ok.refreshed
  erw [WhirHonestMatch.program] at run
  let z := WhirHonestRefresh.recipe (recipe t u x) b d fit
  change WhirHonestLoop.Run w (WhirHonestMatchedSampling.produce aux l (fixed t u)
    (recipe t u x) (frozen aux l w u x fields) w 1) (output z r s) obs at run
  rw [replay aux l w u x fields sep 1 t] at run
  have gen := (WhirHonestGuardedProducer.exact_run _ _ _ _ _ _ _ _ _ _).mp run
  have eq : value (produce u.base.d u.base.fuel (job aux l u fields w x)) w =
      some (output z r s) := congrArg Prod.fst gen.1
  erw [eq]
  change (if h : Fits (recipe t u x) b d then WhirHonestRefresh.recipe (recipe t u x) b d h
    else recipe t u x) = _
  exact dite_eq_left fit

private theorem installed (ready : Ready u.base.d u.base.fuel u.aux w x)
    (y : InputPlan (fixed (recorded u x w) u))
    (ok : Matched aux l (fixed (recorded u x w) u) (recipe (recorded u x w) u x)
      (frozen aux l w u x fields) w y) :
    entry u.base.d u.base.fuel u.aux (recorded u x w) y =
      entry u.base.d u.base.fuel u.aux w y := by
  obtain ⟨b,d,fit,rfl⟩ := ok.refreshed
  exact congrArg (WhirHonestPackageSampler.assemble u.aux
    (WhirHonestRefresh.recipe _ b d fit)) (messages u x w ready).2.symm

def target (y : InputPlan (fixed (recorded u x w) u)) : Selection u :=
  let t := recorded u x w
  ⟨t,packet aux l (fixed t u) (frozen aux l w u x fields) w y⟩

theorem selected (first : FirstOnly l) (sep : Separate l)
    (ready : Ready u.base.d u.base.fuel u.aux w (chosen aux l u recipes w))
    (y : InputPlan (fixed (recorded u (chosen aux l u recipes w) w) u))
    (ok : let a := chosen aux l u recipes w
          let t := recorded u a w
          Matched aux l (fixed t u) (recipe t u a) (frozen aux l w u a fields) w y) :
    value (select aux l u recipes fields) w =
      target aux l u fields w (chosen aux l u recipes w) y := by
  let a := chosen aux l u recipes w
  let v := commitments u a w aux l
  let t := recorded u a w
  let j := job aux l u fields w a
  have picked : value (pick aux l u recipes fields) w = j := by
    refine (selected_job aux l u recipes fields (seedL u recipes) (seedR u recipes)
      first w).1.trans ?_
    change (⟨u.aux,a,fields v,v,seedL u recipes v,seedR u recipes v⟩ : Task u) = j
    have eq : recipes (v 0) = a := WhirHonestRecipeRisk.selected aux l u recipes w first
    unfold seedL seedR
    rw [eq]
    rfl
  have root : v 0 = key aux l u w := WhirHonestRootSchedule.root aux l (compiled u)
    u.aux (bl u recipes) (dr u recipes) w first
  have hit := recover aux l u fields w a t y sep ok
  have pkg := installed aux l u fields w a ready y ok
  unfold select resume
  rw [result,picked,result]
  let out := value (produce u.base.d u.base.fuel j) w
  have ret : value (observe (sample u j.recipe) (build u j out)) w =
      build u j out (WhirPreludeTrace.events w (sample u j.recipe)) :=
    congrArg Prod.fst (observed _ _ _)
  rw [ret]
  let z := fill (fixed t u) (recipe t u a) out
  change (⟨t,v 0,fields v,z,some (entry u.base.d u.base.fuel u.aux t z)⟩ : Selection u) = _
  unfold z out j
  erw [hit,pkg,root]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderPlan

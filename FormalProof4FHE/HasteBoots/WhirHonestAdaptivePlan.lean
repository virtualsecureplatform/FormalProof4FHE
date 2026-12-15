module
public import FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay

@[expose] public section
/-! Recover any matched recipe and its package inside the joint query budget.
Fallbacks totalize the selector on failed runs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan Output sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestFourRoots (Roots)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestFixedSampling (Task bl dr actual commands program selected_job)
open WhirHonestRecipeRisk (seedL seedR chosen)
open WhirHonestMatchedSampling (Matched)
open WhirHonestRefresh (Fits recipe)
open WhirHonestRegistryReplay (key)
open WhirHonestStageRegistry (entry)
open WhirHonestProducerPair (output)
open WhirHonestJointHistory (produce)
open WhirHonestDenominatorPair (Pair)
open scoped Classical
noncomputable section

def value {A : Type} (p : Program A) (w : World) := (run p (shared w)).run.1
def cost {A : Type} (p : Program A) (w : World) := (run p (shared w)).run.2.length

variable {A B : Type} (p : Program A) (f : A → Program B) (w : World)

theorem result : value (OracleProgram.bind p f) w = value (f (value p w)) w := by
  unfold value
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]

theorem charge : cost (OracleProgram.bind p f) w = cost p w + cost (f (value p w)) w := by
  unfold cost value
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append]

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)

structure Packet where
  root : Digest
  header : Fields u.base.index u.base.k
  plan : InputPlan u
  pkg : Option (Output u)

def fill (x : InputPlan u) (out : Option (Pair u.base.br u.base.ks u.base.n u.base.m)) :=
  match out with
  | none => x
  | some o => if ok : Fits x o.1.1 o.2.1 then recipe x o.1.1 o.2.1 ok else x

def pick := program aux l u recipes fields (seedL u recipes) (seedR u recipes)

def resume (j : Task u) : Program (Packet u) :=
  OracleProgram.bind (produce u.base.d u.base.fuel j) fun out =>
    let y := fill u j.recipe out
    OracleProgram.bind (sample u y) fun pkg => .pure ⟨j.roots 0,j.fields,y,pkg⟩

def select := OracleProgram.bind (pick aux l u recipes fields) (resume u)

private theorem appendCost {i j : ℕ} (hp : cost p w ≤ i)
    (hf : ∀ a, cost (f a) w ≤ j) : cost (OracleProgram.bind p f) w ≤ i + j := by
  rw [charge]
  exact Nat.add_le_add hp (hf _)

private theorem mapCost (g : A → B) {i : ℕ} (hp : cost p w ≤ i) :
    cost (OracleProgram.bind p fun a => .pure (g a)) w ≤ i := by
  rw [charge]
  exact hp

theorem bounded (first : FirstOnly l) (world : World) :
    cost (select aux l u recipes fields) world ≤ commands l u := by
  unfold select commands WhirHonestJointHistory.limit
  apply appendCost _ _ world (selected_job aux l u recipes fields (seedL u recipes)
    (seedR u recipes) first world).2.le
  intro j
  unfold resume
  apply appendCost _ _ world (WhirHonestProducerCost.pair u.base.d u.base.fuel 1 (shared world)
    j.memory j.recipe j.fields j.roots j.left j.right)
  intro out
  exact mapCost (sample u (fill u j.recipe out)) world (fun pkg => (⟨j.roots 0,j.fields,fill u j.recipe out,pkg⟩ : Packet u))
    (WhirHonestStageRisk.packageCost u.base.d u.base.fuel (shared world) u.aux
      (fill u j.recipe out))

variable (world : World) (y : InputPlan u)

def packet : Packet u :=
  ⟨key aux l u world,fields (commitments u y world aux l),y,
    some (entry u.base.d u.base.fuel u.aux world y)⟩

private theorem recover (x : InputPlan u) (ok : Matched aux l u x fields world y) :
    let v := commitments u x world aux l
    let j : Task u := ⟨u.aux,x,fields v,v,x.base.job.layout.plan.left,x.base.job.layout.plan.right⟩
    fill u x (value (produce u.base.d u.base.fuel j) world) = y := by
  obtain ⟨r,s,obs,h⟩ := ok.produced
  have run := h 1 (by decide)
  dsimp only at run
  rw [ok.roots] at run
  obtain ⟨b,d,fit,rfl⟩ := ok.refreshed
  rw [WhirHonestMatch.program] at run
  have gen := (WhirHonestGuardedProducer.exact_run _ _ _ _ _ _ _ _ _ _).mp run
  intro v j
  have eq : value (produce u.base.d u.base.fuel j) world =
      some (output (recipe x b d fit) r s) := congrArg Prod.fst gen.1
  rw [eq]
  change (if h : Fits x b d then recipe x b d h else x) = _
  exact dite_eq_left fit

theorem selected (first : FirstOnly l)
    (ok : Matched aux l u (chosen aux l u recipes world) fields world y) :
    value (select aux l u recipes fields) world = packet aux l u fields world y := by
  let x := chosen aux l u recipes world
  let v := commitments u x world aux l
  let j : Task u := ⟨u.aux,x,fields v,v,x.base.job.layout.plan.left,x.base.job.layout.plan.right⟩
  have job : value (pick aux l u recipes fields) world = j := by
    refine (selected_job aux l u recipes fields (seedL u recipes) (seedR u recipes)
      first world).1.trans ?_
    change (⟨u.aux,x,fields v,v,seedL u recipes v,seedR u recipes v⟩ : Task u) = j
    have eq : recipes (v 0) = x := WhirHonestRecipeRisk.selected aux l u recipes world first
    unfold seedL seedR
    rw [eq]
  have root : v 0 = key aux l u world := WhirHonestRootSchedule.root aux l (compiled u)
    u.aux (bl u recipes) (dr u recipes) world first
  obtain ⟨_,sampled⟩ := ok.sampled
  have pkg : value (sample u y) world = some (entry u.base.d u.base.fuel u.aux world y) :=
    congrArg Prod.fst sampled
  unfold select resume
  rw [result,job,result]
  have eq : fill u j.recipe (value (produce u.base.d u.base.fuel j) world) = y :=
    recover aux l u fields world y x ok
  rw [eq,result,pkg]
  change (⟨v 0,fields v,y,_⟩ : Packet u) = _
  unfold packet
  rw [root,ok.roots]

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan

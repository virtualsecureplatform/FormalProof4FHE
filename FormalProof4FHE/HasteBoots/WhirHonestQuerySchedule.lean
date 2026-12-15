module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryFixed
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan
public import FormalProof4FHE.HasteBoots.WhirPreludeReplay

@[expose] public section
/-! Select the terminal queries after the first producer attempt,
then observe the sampler for that choice on the same oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQuerySchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open OracleProgramMachine (step)
open WhirSharedMachine (shared history)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan sample)
open WhirHonestRegistryPlacement (Within)
open WhirHonestRetarget (Positions)
open WhirHonestAdaptivePlan (value cost pick)
open WhirHonestFixedSampling (Task commands selected_job)
open WhirHonestRecipeRisk (seedL seedR)
open WhirHonestJointHistory (produce)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestDenominatorPair (Pair)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGkrLayout (Chain)
open WhirPreludeReplay (observe observed)
open WhirPreludeCases (tape)
open scoped Classical
noncomputable section

variable (u : Fixed)

structure Job where
  key : Digest
  seed : InputPlan u
  h : Fields u.base.index u.base.k
  b : Chain u.base.br u.base.n u.base.m
  d : Chain u.base.ks u.base.n u.base.m
  pos : Positions seed b d
  room : Within u key seed.base

variable (j : Job u)

abbrev fixed := WhirHonestQueryFixed.fixed u j.key j.seed j.b j.d j.pos j.room
abbrev plan : InputPlan (fixed u j) := WhirHonestQueryFixed.plan u j.key j.seed j.b j.d j.pos j.room

def stage := sample (fixed u j) (plan u j)

variable (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)

def build (v : Task u) (out : Option (Pair u.base.br u.base.ks u.base.n u.base.m)) : Job u :=
  let k := v.roots 0
  let x := recipes k
  let p := x.base.job.layout.plan
  let fallback : Job u := ⟨k,x,v.fields,p.left,p.right,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,space k⟩
  match out with
  | none => fallback
  | some o =>
    if pos : Positions x o.1.1 o.2.1 then ⟨k,x,v.fields,o.1.1,o.2.1,pos,space k⟩ else fallback

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def program := OracleProgram.bind (pick aux l u recipes fields) fun a =>
  OracleProgram.bind (produce u.base.d u.base.fuel a) fun b =>
    observe (stage u (build u recipes space a b)) fun log => (build u recipes space a b,tape log)

variable (w : World)

def task := value (pick aux l u recipes fields) w
def chosen :=
  let v := task u recipes aux l fields w
  build u recipes space v (value (produce u.base.d u.base.fuel v) w)

def Report {A B C : Type} (prog : Program (C × World)) (c : C)
    (f : Program A) (g : Program B) (q : ℕ) :=
  let log := (run g (shared w)).run.2
  let all := (history step q prog w).2
  value prog w = (c,tape log) ∧ cost prog w ≤ q ∧
    (run f (shared w)).run.2.Sublist all ∧ log.Sublist all

def Outcome {A B C : Type} {D : C → Type}
    (p : Program A) (f : A → Program B) (make : A → B → C) (g : ∀ c, Program (D c))
    (i j k : ℕ) :=
    let prog := OracleProgram.bind p fun a => OracleProgram.bind (f a) fun b =>
      observe (g (make a b)) (fun log => (make a b,tape log))
    let a := value p w
    let c := make a (value (f a) w)
    Report w prog c (f a) (g c) (i+(j+k))

private theorem facts {A B C : Type} {D : C → Type}
    (p : Program A) (f : A → Program B) (make : A → B → C) (g : ∀ c, Program (D c))
    (i j k : ℕ) (hp : cost p w ≤ i) (hf : ∀ a, cost (f a) w ≤ j) (hg : ∀ c, cost (g c) w ≤ k) :
    Outcome w p f make g i j k := by
  unfold Outcome
  intro prog a c
  let q := i+(j+k)
  unfold Report
  intro log all
  have eq : (run prog (shared w)).run = ((c,tape log),
      (run p (shared w)).run.2 ++ ((run (f a) (shared w)).run.2 ++ log)) := by
    unfold prog
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,observed]
    rfl
  have le : cost prog w ≤ q := by
    unfold cost
    rw [eq,List.length_append,List.length_append]
    exact Nat.add_le_add hp (Nat.add_le_add (hf a) (hg c))
  refine ⟨congrArg Prod.fst eq,le,?_⟩
  unfold all history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data prog (shared w) q).1,
    List.take_of_length_le le,eq]
  exact ⟨(List.sublist_append_left _ _).trans (List.sublist_append_right _ _),
    (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)⟩

private theorem pickCost (first : FirstOnly l) :
    cost (pick aux l u recipes fields) w ≤ WhirHonestFourRoots.budget l :=
  (selected_job aux l u recipes fields (seedL u recipes) (seedR u recipes) first w).2.le

private theorem producerCost (v : Task u) :
    cost (produce u.base.d u.base.fuel v) w ≤
      WhirHonestProducerCost.budget u.base.fuel 1 u.base.br u.base.ks :=
  WhirHonestProducerCost.pair u.base.d u.base.fuel 1 (shared w)
    v.memory v.recipe v.fields v.roots v.left v.right

private theorem stageCost (y : Job u) :
    cost (stage u y) w ≤ (u.base.rl+u.base.rr+8)*(u.base.fuel+3) :=
  WhirHonestStageRisk.packageCost u.base.d u.base.fuel (shared w) u.aux (plan u y)

theorem scheduled (first : FirstOnly l) :
  Outcome w (pick aux l u recipes fields) (produce u.base.d u.base.fuel)
    (build u recipes space) (D := fun y => Option (WhirHonestPackageRun.Output (fixed u y)))
    (stage u) (WhirHonestFourRoots.budget l)
    (WhirHonestProducerCost.budget u.base.fuel 1 u.base.br u.base.ks)
    ((u.base.rl+u.base.rr+8)*(u.base.fuel+3)) :=
  facts w (pick aux l u recipes fields) (produce u.base.d u.base.fuel)
    (build u recipes space) (D := fun y => Option (WhirHonestPackageRun.Output (fixed u y)))
    (stage u) (WhirHonestFourRoots.budget l)
    (WhirHonestProducerCost.budget u.base.fuel 1 u.base.br u.base.ks)
    ((u.base.rl+u.base.rr+8)*(u.base.fuel+3))
    (pickCost u recipes aux l fields w first) (producerCost u w) (stageCost u w)

end
end FormalProof4FHE.HasteBoots.WhirHonestQuerySchedule

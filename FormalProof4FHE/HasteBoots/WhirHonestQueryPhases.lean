module
public import FormalProof4FHE.HasteBoots.WhirHonestPhaseReplay

@[expose] public section
/-! The producer and stage sampler leave only four initial roots and
two observation lists. No job, reader function or world is an input. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryPhases
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFixedSampling (Task bl dr)
open WhirHonestRecipeRisk (seedL seedR)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQuerySchedule (Job build stage)
open WhirHonestJointHistory (produce)
open WhirHonestPhaseReplay (Log Records collect log replay mapped recorded observed_log)
open WhirPreludeCases (tape)
noncomputable section

abbrev Prefix := Roots × Log × Log

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def initial := WhirHonestRootSchedule.pick aux l (compiled u) u.aux (bl u recipes) (dr u recipes)

def task := WhirHonestFixedSampling.build u recipes fields (seedL u recipes) (seedR u recipes)

def derive {A : Type} (p : OracleProgram.Program A) (make : A → Job u) (xs : Log) :=
  make (replay p xs)

def capture {A : Type} (p : OracleProgram.Program A) (make : A → Job u) :=
  collect (log p) fun xs => log (stage u (derive u p make xs))

def trace (a : Task u) :=
  capture u (produce u.base.d u.base.fuel a) (build u recipes space a)

def job (a : Task u) :=
  derive u (produce u.base.d u.base.fuel a) (build u recipes space a)

def record := collect (initial u recipes aux l) fun rs =>
  trace u recipes space (task u recipes fields rs)

def read (t : Prefix) : Job u × World :=
  (job u recipes space (task u recipes fields t.1) t.2.1,tape t.2.2)

private theorem first :
    Records (WhirHonestAdaptivePlan.pick aux l u recipes fields)
      (initial u recipes aux l) (task u recipes fields) := by
  unfold WhirHonestAdaptivePlan.pick WhirHonestFixedSampling.program initial task
  exact mapped _ _

private def after (a : Task u) :=
  OracleProgram.bind (produce u.base.d u.base.fuel a) fun b =>
    WhirPreludeReplay.observe (stage u (build u recipes space a b))
      fun xs => (build u recipes space a b,tape xs)

private theorem logged {A : Type} (p : OracleProgram.Program A) (make : A → Job u) :
    Records (OracleProgram.bind p fun b =>
        WhirPreludeReplay.observe (stage u (make b)) (fun xs => (make b,tape xs)))
      (capture u p make) (fun t => (derive u p make t.1,tape t.2)) := by
  unfold capture derive
  refine WhirHonestPhaseReplay.sequence (recorded p)
    (f := fun b => WhirPreludeReplay.observe (stage u (make b)) (fun xs => (make b,tape xs)))
    (g := fun xs => log (stage u (make (replay p xs))))
    (h := fun xs ys => (make (replay p xs),tape ys)) ?_
  intro xs
  exact observed_log (stage u (make (replay p xs))) (fun ys => (make (replay p xs),tape ys))

private theorem tail (a : Task u) :
    Records (after u recipes space a) (trace u recipes space a)
      (fun t => (job u recipes space a t.1,tape t.2)) := by
  unfold after trace job
  exact @logged u (Option (WhirHonestDenominatorPair.Pair u.base.br u.base.ks u.base.n u.base.m))
    (produce u.base.d u.base.fuel a) (build u recipes space a)

theorem exact_schedule :
    Records (WhirHonestQuerySchedule.program u recipes space aux l fields)
      (record u recipes space aux l fields) (read u recipes space fields) := by
  unfold WhirHonestQuerySchedule.program record read
  exact WhirHonestPhaseReplay.sequence (first u recipes aux l fields)
    (f := after u recipes space)
    (g := fun rs => trace u recipes space (task u recipes fields rs))
    (h := fun rs t => (job u recipes space (task u recipes fields rs) t.1,tape t.2))
    (fun rs => tail u recipes space (task u recipes fields rs))

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryPhases

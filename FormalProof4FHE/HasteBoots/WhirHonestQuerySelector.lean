module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryCompletion

@[expose] public section
/-! Select the installed verifier on the same oracle as the producer.
Failed draws still select a verifier with the original claim and budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQuerySelector
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestQuerySampling (selected Sampled report)
open WhirHonestAdaptivePlan (value cost Packet result charge)
open WhirHonestAdaptiveRisk (placed Family b d)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly early)
open WhirHonestFourRoots (Roots budget)
open WhirHonestCommitPlan (Fields write)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestRegistryReplay (key updated)
open WhirHonestReaderTape (recorded)
open WhirHonestStageRegistry (entry)
open WhirHonestCompiledWriter (install)
open WhirHonestDrawRoots (schedule scheduled)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (p : Packet u) (w : World)

private theorem mapped {A B : Type} (prog : Program A) (f : A → B) (a : A) (n : ℕ)
    (ok : (OracleProgram.run prog (WhirSharedMachine.shared w)).run.1 = a ∧
      (OracleProgram.run prog (WhirSharedMachine.shared w)).run.2.length = n)
    (out : Program B) (target : B)
    (hp : out = OracleProgram.bind prog (fun x => .pure (f x))) (ht : f a = target) :
    value out w = target ∧ cost out w = n := by
  have eq : value prog w = a := ok.1
  have c : cost prog w = n := ok.2
  rw [hp,result,charge,eq,c,← ht]
  exact ⟨rfl,Nat.add_zero _⟩

def writeRoots (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) : Fixed :=
  let f := WhirHonestAdaptiveRisk.fixed u p
  let roots : Roots := fun i => (rs i).2
  {f with base := {f.base with mode := write u.base.d u.base.fuel u.aux p.plan p.header roots}}

def choose : Program Fixed :=
  let f := WhirHonestAdaptiveRisk.fixed u p
  OracleProgram.bind (schedule l aux (compiled f) u.aux (b u p) (d u p)) fun rs =>
    .pure (writeRoots u p rs)

theorem chosen (first : FirstOnly l) :
    value (choose aux l u p) w =
      install (WhirHonestAdaptiveRisk.fixed u p) p.plan w aux l p.header ∧
    cost (choose aux l u p) w = budget l := by
  have h := scheduled l aux (compiled (WhirHonestAdaptiveRisk.fixed u p)) u.aux
    (b u p) (d u p) w (early first)
  exact mapped w (schedule l aux (compiled (WhirHonestAdaptiveRisk.fixed u p)) u.aux
    (b u p) (d u p)) (writeRoots u p) _ _ h (choose aux l u p)
    (install (WhirHonestAdaptiveRisk.fixed u p) p.plan w aux l p.header) rfl rfl

def resume (a : Family u) :=
  choose aux l (WhirHonestReaderFixed.fixed a.1 u) a.2

def nextStep (z : Job u × World) :=
  resume aux l (fixed u z.1) (WhirHonestQueryDraw.packet u z)

variable (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k)

def program := OracleProgram.bind (WhirHonestQuerySchedule.program u recipes space aux l fields)
  (nextStep aux l u)

private def Keeps (prog : Program Fixed) (c : WhirPbsRelation.Claim) (n : ℕ) :=
  let f := value prog w
  f.claim = c ∧ f.base.budget = n ∧ cost prog w = budget l

private theorem preserves (first : FirstOnly l) :
    Keeps l w (choose aux l u p) u.claim u.base.budget := by
  unfold Keeps
  have h := chosen aux l u p w first
  dsimp only
  rw [h.1,h.2]
  exact ⟨rfl,rfl,rfl⟩

private theorem step (z : Job u × World) (first : FirstOnly l) :
    Keeps l w (nextStep aux l u z) u.claim u.base.budget := by
  let a := WhirHonestQueryDraw.packet u z
  unfold nextStep resume
  exact preserves aux l (WhirHonestReaderFixed.fixed a.1 (fixed u z.1)) a.2 w first

private theorem compose (pre : Program (Job u × World)) (first : FirstOnly l)
    (le : cost pre w ≤ commands l u) :
    let pick := OracleProgram.bind pre (nextStep aux l u)
    let f := value pick w
    f.claim = u.claim ∧ f.base.budget = u.base.budget ∧
      cost pick w ≤ commands l u + budget l := by
  have h := step aux l u w (value pre w) first
  dsimp only
  rw [result,charge]
  exact ⟨h.1,h.2.1,Nat.add_le_add le h.2.2.le⟩

set_option maxHeartbeats 500000 in
theorem bounded (first : FirstOnly l) :
    let pick := program aux l u recipes space fields
    let f := value pick w
    f.claim = u.claim ∧ f.base.budget = u.base.budget ∧
      cost pick w ≤ commands l u + budget l := by
  unfold program
  exact compose aux l u w (WhirHonestQuerySchedule.program u recipes space aux l fields)
    first (report u recipes space aux l fields w first).2.1

variable (x : InputPlan u) (h : Fields u.base.index u.base.k)

theorem placed_install (first : FirstOnly l)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w x)) :
    value (choose aux l u (WhirHonestQueryWriter.packet aux l u x h w)) w =
      install (updated aux l u w _ room) x w aux l h := by
  let a := WhirHonestQueryWriter.packet aux l u x h w
  have eq : placed u a = ⟨_,room⟩ := by
    unfold placed
    exact dite_eq_left room
  have same := congrArg
    (fun t : {z // Within u a.root z} =>
      install (WhirHonestRegistryPlacement.install u a.root t.1 t.2) x w aux l h) eq
  exact (chosen aux l u a w first).1.trans same

def installed (j : Job u) : Fixed :=
  let t := recorded (fixed u j) (plan u j) w
  let f := WhirHonestReaderFixed.fixed t (fixed u j)
  let y := WhirHonestReaderFixed.recipe t (fixed u j) (plan u j)
  let pkg := entry f.base.d f.base.fuel f.aux w y
  install (updated aux l f w pkg ⟨le_rfl,le_rfl⟩) y w aux l j.h

private theorem replay (j : Job u) (first : FirstOnly l)
    (hit : Sampled u recipes aux l fields w j) :
    value (nextStep aux l u (j,recorded (fixed u j) (plan u j) w)) w =
      installed aux l u w j := by
  let f := fixed u j
  let y := plan u j
  have digest : j.key = key aux l f w := hit.digest
  change value (resume aux l f (WhirHonestQueryTape.family f y j.h j.key (recorded f y w))) w = _
  rw [digest,WhirHonestQueryTape.exact_family aux l f y j.h w hit.ready]
  let t := recorded f y w
  exact placed_install aux l (WhirHonestReaderFixed.fixed t f) w
    (WhirHonestReaderFixed.recipe t f y) j.h first ⟨le_rfl,le_rfl⟩

set_option maxHeartbeats 500000 in
theorem actual (first : FirstOnly l)
    (hit : Sampled u recipes aux l fields w (selected u recipes space aux l fields w)) :
    value (program aux l u recipes space fields) w =
      installed aux l u w (selected u recipes space aux l fields w) := by
  let j := selected u recipes space aux l fields w
  have eq : value (WhirHonestQuerySchedule.program u recipes space aux l fields) w =
      (j,recorded (fixed u j) (plan u j) w) :=
    (report u recipes space aux l fields w first).1
  unfold program
  rw [result,eq]
  exact replay aux l u w recipes fields j first hit

end
end FormalProof4FHE.HasteBoots.WhirHonestQuerySelector

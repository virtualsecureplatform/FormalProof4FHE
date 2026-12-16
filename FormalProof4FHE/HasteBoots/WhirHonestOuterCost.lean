module
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRun
import all FormalProof4FHE.HasteBoots.WhirHonestQuerySchedule

@[expose] public section
/-! Both passes hash four rows for every layout. The first digest can
change the later row contents without changing their command counts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterCost
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestLayout (Layout)
open WhirHonestFourRoots (Roots budget total)
open WhirGroupSlots (Blocks)
open WhirHonestAdaptivePlan (value cost charge pick)
open WhirHonestRootSelector.Row (selector exact_cost)
open WhirHonestDrawRoots (one row)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirFixedAssignment (Fixed)
open WhirHonestFixedSampling (commands)
open WhirHonestQuerySchedule (Job stage producerCost stageCost fixed build)
open WhirHonestJointHistory (produce)
open WhirHonestQueryState (collectState)
open OracleProgram (Program)
noncomputable section

variable (l : Layout) (ctx : Digest) (init : Blocks) (later : Digest → Blocks) (w : World)

theorem initial :
    cost (WhirHonestFourRoots.program l ctx init later) w = budget l := by
  unfold WhirHonestFourRoots.program WhirHonestFourRoots.collect budget total
  have eq (b : Blocks) (i : WhirGroupSlots.Row) :
      cost (selector l ctx b i) w = WhirHonestRootSelector.Row.cost l i :=
    (exact_cost l ctx b i w).2
  simp only [charge,eq]
  rfl

theorem finalPass :
    cost (WhirHonestDrawRoots.collect (one l ctx init 0) (fun r => one l ctx (later r))) w =
      budget l := by
  unfold WhirHonestDrawRoots.collect budget total
  have eq (b : Blocks) (i : WhirGroupSlots.Row) :
      cost (one l ctx b i) w = WhirHonestRootSelector.Row.cost l i := (row l ctx w b i).2
  simp only [charge,eq]
  rfl

private theorem mapped {A B : Type} (p : Program A) (f : A → B) :
    cost (OracleProgram.bind p fun x => .pure (f x)) w = cost p w := by
  rw [charge]
  rfl

private theorem pair {A B : Type} (p : Program A) (f : A → Program B)
    {s t : ℕ} (left : cost p w ≤ s) (right : ∀ a, cost (f a) w = t) :
    cost (WhirHonestPhaseReplay.collect p f) w ≤ s + t := by
  rw [WhirHonestPhaseReplay.collect,charge,charge,right]
  exact Nat.add_le_add_right left _

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem picked : cost (pick aux l u recipes fields) w ≤ budget l := by
  unfold pick WhirHonestFixedSampling.program
  rw [mapped]
  exact (initial _ _ _ _ _).le

private theorem phases {A B C : Type} {D : C → Type}
    (p : Program A) (f : A → Program B) (make : A → B → C) (g : ∀ c, Program (D c))
    (i j k : ℕ) (hp : cost p w ≤ i) (hf : ∀ a, cost (f a) w ≤ j) (hg : ∀ c, cost (g c) w ≤ k) :
    cost (OracleProgram.bind p fun a => OracleProgram.bind (f a) fun b =>
      WhirPreludeReplay.observe (g (make a b)) (fun log => (make a b,WhirPreludeCases.tape log))) w ≤
      i + (j + k) := by
  rw [charge]
  refine Nat.add_le_add hp ?_
  rw [charge]
  refine Nat.add_le_add (hf _) ?_
  unfold cost
  rw [WhirPreludeReplay.observed]
  exact hg _

private theorem fromRecord {A B : Type} {p : Program A} {r : Program B} {d : B → A}
    (h : WhirHonestPhaseReplay.Records p r d) {n : ℕ} (le : cost p w ≤ n) :
    cost r w ≤ n := by
  have eq : cost p w = cost r w := congrArg (fun z => z.2.length) (h w)
  exact eq.ge.trans le

private theorem firstPass :
    cost (WhirHonestQueryPhases.record u recipes space aux l fields) w ≤ commands l u := by
  have h := phases w (pick aux l u recipes fields) (produce u.base.d u.base.fuel)
    (build u recipes space) (D := fun y => Option (WhirHonestPackageRun.Output (fixed u y)))
    (stage u) (budget l) (WhirHonestProducerCost.budget u.base.fuel 1 u.base.br u.base.ks)
    ((u.base.rl+u.base.rr+8)*(u.base.fuel+3))
    (picked l w u recipes aux fields) (producerCost u w) (stageCost u w)
  exact fromRecord w (WhirHonestQueryPhases.exact_schedule u recipes space aux l fields) h

theorem collector :
    cost (collectState u recipes space aux l fields) w ≤ commands l u + budget l := by
  unfold collectState
  apply pair w _ _ (firstPass l w u recipes space aux fields)
  intro t
  unfold WhirHonestQueryState.commit WhirHonestDrawRoots.schedule
  exact finalPass _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterCost

module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCollector
import all FormalProof4FHE.HasteBoots.WhirHonestOuterCost
public import FormalProof4FHE.HasteBoots.WhirHonestShortRelease

@[expose] public section
/-! Count distinct input streams in the original collector, including both root passes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamHistory
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestLayout (Layout)
open WhirHonestFourRoots (Roots budget)
open WhirHonestAdaptivePlan (cost pick)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (build)
open WhirHonestQueryState (collectState)
noncomputable section

open WhirHonestStreamScalar (Bound bindCost pureCost ofCost)
open WhirHonestOuterCost (picked finalPass)
open WhirHonestStreamCollector (pair packageCost)
open MeasureTheory

variable (l : Layout) (w : World) (u : Fixed) (recipes : Digest → InputPlan u)
    (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H)
    (fields : Roots → Fields u.base.index u.base.k)

def count := budget l + (WhirHonestStreamCollector.budget 1 u.base.br u.base.ks +
  (u.base.rl+u.base.rr+8)*2) + budget l

open OracleProgram (Program)
open WhirHonestQuerySchedule (stage fixed)
open WhirHonestJointHistory (produce)

private theorem phases {A B C : Type} {D : C → Type}
    (p : Program A) (f : A → Program B) (make : A → B → C) (g : ∀ c, Program (D c))
    (i j k : ℕ) (hp : cost p w ≤ i) (hf : ∀ a, Bound w (f a) j)
    (hg : ∀ c, Bound w (g c) k) :
    Bound w (OracleProgram.bind p fun a => OracleProgram.bind (f a) fun b =>
      WhirPreludeReplay.observe (g (make a b)) (fun log => (make a b,WhirPreludeCases.tape log)))
      (i + (j + k)) := by
  apply bindCost w (ofCost w hp)
  intro a
  apply bindCost w (hf a)
  intro b
  unfold Bound
  rw [WhirPreludeReplay.observed]
  exact hg _

private theorem logs {A B : Type} {p : Program A} {r : Program B} {d : B → A}
    (h : WhirHonestPhaseReplay.Records p r d) {n : ℕ}
    (le : Bound w p n) : Bound w r n := by
  have eq : (OracleProgram.run p (WhirSharedMachine.shared w)).run.2 =
      (OracleProgram.run r (WhirSharedMachine.shared w)).run.2 := congrArg Prod.snd (h w)
  unfold Bound
  rw [← eq]
  exact le

private theorem lastPair {A B : Type} (p : Program A) (f : A → Program B)
    {s t : ℕ} (left : Bound w p s) (right : ∀ a, cost (f a) w = t) :
    Bound w (WhirHonestPhaseReplay.collect p f) (s+t) := by
  unfold WhirHonestPhaseReplay.collect
  apply bindCost w left
  intro a
  rw [← Nat.add_zero t]
  apply bindCost w (ofCost w (right a).le)
  exact fun _ => pureCost ..

private theorem record :
    Bound w (WhirHonestQueryPhases.record u recipes space aux l fields)
      (budget l + (WhirHonestStreamCollector.budget 1 u.base.br u.base.ks + (u.base.rl+u.base.rr+8)*2)) := by
  apply logs w (WhirHonestQueryPhases.exact_schedule u recipes space aux l fields)
  refine phases w (pick aux l u recipes fields) (produce u.base.d u.base.fuel)
    (build u recipes space) (D := fun y => Option (WhirHonestPackageRun.Output (fixed u y)))
    (stage u) (budget l) (WhirHonestStreamCollector.budget 1 u.base.br u.base.ks)
    ((u.base.rl+u.base.rr+8)*2) (picked l w u recipes aux fields) ?_ ?_
  · intro a
    exact pair u.base.d u.base.fuel w 1 a.memory a.recipe a.fields a.roots a.left a.right
  · intro y
    exact packageCost u.base.d u.base.fuel w u.aux (WhirHonestQuerySchedule.plan u y)

theorem collector :
    Bound w (collectState u recipes space aux l fields) (count l u) := by
  unfold collectState
  apply lastPair w _ _ (record l w u recipes space aux fields)
  intro t
  unfold WhirHonestQueryState.commit WhirHonestDrawRoots.schedule
  exact finalPass _ _ _ _ _


theorem formula : count l u = 2 * budget l + 14 + WhirHonestShortRelease.requests u * 2 := by
  unfold count WhirHonestStreamCollector.budget WhirHonestStreamCollector.cap
    WhirHonestShortRelease.requests WhirHonestShortRelease.draws
  ring

private theorem compact {A : Type} (p : Program A) (ok : WhirHonestNonceScope.Guarded p)
    (m : ℕ) (le : Bound w p m) : cost (WhirHonestStreamCache.packed p) w ≤ m :=
  (WhirHonestStreamCache.exactReplay p ok w).2.trans le

theorem packedCost :
    cost (WhirHonestStreamCache.packed (collectState u recipes space aux l fields)) w ≤ count l u :=
  compact w _ (WhirHonestNonceState.guarded u recipes space aux l fields) _
    (collector l w u recipes space aux fields)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamHistory

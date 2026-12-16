module
public import FormalProof4FHE.HasteBoots.WhirHonestShortCollector
import all FormalProof4FHE.HasteBoots.WhirHonestOuterCost

@[expose] public section
/-! Bound collection time using only the first commands of the original adaptive run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestShortHistory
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

open WhirHonestShortScalar (Bound bindCost pureCost tail)
open WhirHonestOuterCost (picked finalPass)
open WhirHonestShortCollector (pair packageCost)
open MeasureTheory

variable (l : Layout) (w : World) (u : Fixed) (recipes : Digest → InputPlan u)
    (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H)
    (fields : Roots → Fields u.base.index u.base.k) (cut : ℕ)

def count := WhirHonestJointHistory.limit cut (budget l) u.base.br u.base.ks u.base.rl u.base.rr +
  budget l

open OracleProgram (Program)
open WhirHonestQuerySchedule (stage fixed)
open WhirHonestJointHistory (produce)

private theorem phases {A B C : Type} {D : C → Type} (pr : Digest)
    (p : Program A) (f : A → Program B) (make : A → B → C) (g : ∀ c, Program (D c))
    (i j k : ℕ) (hp : cost p w ≤ i) (hf : ∀ a, Bound pr cut w (f a) j)
    (hg : ∀ c, Bound pr cut w (g c) k) :
    Bound pr cut w (OracleProgram.bind p fun a => OracleProgram.bind (f a) fun b =>
      WhirPreludeReplay.observe (g (make a b)) (fun log => (make a b,WhirPreludeCases.tape log)))
      (i + (j + k)) := by
  apply bindCost pr cut w (.inl hp)
  intro a
  apply bindCost pr cut w (hf a)
  intro b
  unfold Bound
  rw [WhirPreludeReplay.observed]
  exact hg _

private theorem logs {A B : Type} {p : Program A} {r : Program B} {d : B → A}
    (pr : Digest) (h : WhirHonestPhaseReplay.Records p r d) {n : ℕ}
    (le : Bound pr cut w p n) : Bound pr cut w r n := by
  have eq : (OracleProgram.run p (WhirSharedMachine.shared w)).run.2 =
      (OracleProgram.run r (WhirSharedMachine.shared w)).run.2 := congrArg Prod.snd (h w)
  unfold Bound
  rw [← eq]
  exact le

private theorem lastPair {A B : Type} (pr : Digest) (p : Program A) (f : A → Program B)
    {s t : ℕ} (left : Bound pr cut w p s) (right : ∀ a, cost (f a) w = t) :
    Bound pr cut w (WhirHonestPhaseReplay.collect p f) (s+t) := by
  unfold WhirHonestPhaseReplay.collect
  apply bindCost pr cut w left
  intro a
  rw [← Nat.add_zero t]
  apply bindCost pr cut w (.inl (right a).le)
  exact fun _ => pureCost ..

private theorem record (pos : 0 < cut) :
    Bound u.base.d cut w (WhirHonestQueryPhases.record u recipes space aux l fields)
      (WhirHonestJointHistory.limit cut (budget l) u.base.br u.base.ks u.base.rl u.base.rr) := by
  apply logs w cut u.base.d (WhirHonestQueryPhases.exact_schedule u recipes space aux l fields)
  refine phases w cut u.base.d (pick aux l u recipes fields) (produce u.base.d u.base.fuel)
    (build u recipes space) (D := fun y => Option (WhirHonestPackageRun.Output (fixed u y)))
    (stage u) (budget l) (WhirHonestProducerCost.budget cut 1 u.base.br u.base.ks)
    ((u.base.rl+u.base.rr+8)*(cut+3)) (picked l w u recipes aux fields) ?_ ?_
  · intro a
    exact pair u.base.d u.base.fuel w pos 1 a.memory a.recipe a.fields a.roots a.left a.right
  · intro y
    exact packageCost u.base.d u.base.fuel w pos u.aux (WhirHonestQuerySchedule.plan u y)

theorem collector (pos : 0 < cut) :
    Bound u.base.d cut w (collectState u recipes space aux l fields) (count l u cut) := by
  unfold collectState
  apply lastPair w cut _ _ _ (record l w u recipes space aux fields cut pos)
  intro t
  unfold WhirHonestQueryState.commit WhirHonestDrawRoots.schedule
  exact finalPass _ _ _ _ _

theorem overrun (pos : 0 < cut) :
    law {v | count l u cut < cost (collectState u recipes space aux l fields) v} ≤
      count l u cut * WhirHonestScalarLoss.loss cut :=
  tail u.base.d cut (collectState u recipes space aux l fields) (count l u cut) (fun v => collector l v u recipes space aux fields cut pos)

end
end FormalProof4FHE.HasteBoots.WhirHonestShortHistory

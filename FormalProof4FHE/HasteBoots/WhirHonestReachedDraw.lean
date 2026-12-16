module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedPost
public import FormalProof4FHE.HasteBoots.WhirHonestProfileEstimate
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRisk

@[expose] public section
/-! Compose the pre-eta draw and continuation estimates after adaptive job selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedDraw
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirFixedAssignment (Fixed compiled)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptiveRisk (scalar tail transfer scalarCost tailCost after)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestFixedSampling (commands)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestQueryTape (family)
open WhirHonestFourRoots (budget)
open WhirGoldFour (K)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (v : ℕ → K)

open WhirHonestQueryDraw (success packet)
open WhirHonestAdaptivePlan (result charge)
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)

open WhirHonestCompletionLimit (through)

def limit (bits : ℕ) := WhirHonestReachedPost.commands u.base.fuel
  (commands l u + WhirHonestEtaSelector.limit l (compiled u)) bits

theorem ledger (bits : ℕ) :
    limit l u bits = through l u + 4 + WhirHonestPostChain.budget u.base.fuel 128 bits := by
  unfold limit through WhirHonestReachedPost.commands WhirHonestEtaSelector.limit
    WhirHonestEtaProgram.cost WhirHonestDrawRisk.limit WhirHonestDrawSelector.cost
  change commands l u + (WhirHonestFourRoots.budget l + ((2^16-1) +
    (7 + WhirHonestDrawCost.budget u.base.fuel u.base.k + 4 + 0))) + _ = _
  omega

theorem formula (bits : ℕ) :
    limit l u bits = commands l u + WhirHonestFourRoots.budget l + 106517 +
      (2*u.base.k + 20)*(u.base.fuel+3) + 4*(2^bits * 128) := by
  rw [ledger]
  unfold through WhirHonestDrawRisk.limit WhirHonestDrawSelector.cost
    WhirHonestDrawCost.budget WhirHonestPostChain.budget WhirHonestPostStage.cost
    WhirHonestMining.cap
  simp only [show (2^16-1 : ℕ) = 65535 from rfl,
    show (2^14-1 : ℕ) = 16383 from rfl,show (2^13-1 : ℕ) = 8191 from rfl]
  ring

def risk (g : ℕ) :=
  WhirHonestDrawSearch.risk u.base.fuel
    (WhirHonestDrawRisk.limit u.base.fuel (commands l u + budget l) u.base.k) +
  WhirHonestReachedPost.risk u.base.fuel (WhirHonestReachedPost.commands u.base.fuel
    (commands l u + WhirHonestEtaSelector.limit l (compiled u)) g)

theorem combine {A : Type} {n m k : ℕ} [NeZero k] (pr : Digest)
    (fuel cap i j : ℕ) (pick : OracleProgram.Program A)
    (sc : A → OracleProgram.Program (WhirHonestDrawSelector.Task n m k))
    (post : A → WhirForkExecution.Check WhirHonestChain.Setup)
    (done : A → World → Prop) (grind : g = 17 ∨ g = 18) (pos : 0 < fuel)
    (small : WhirHonestReachedPost.commands fuel (cap + j) g ≤ 2^51)
    (hp : ∀ w, cost pick w ≤ cap) (hs : ∀ z w, cost (sc z) w ≤ i)
    (ht : ∀ z w, cost (post z) w ≤ j)
    (transfer : ∀ z w, WhirHonestDrawRisk.good pr fuel w (value (sc z) w) →
      ¬ done z w → ∃ x, answer (post z) w = some x ∧ x.fuel = fuel ∧
        ¬ WhirHonestPostRisk.Success aux w x) :
    law {w | ¬ done (value pick w) w} ≤
      WhirHonestDrawSearch.risk fuel (WhirHonestDrawRisk.limit fuel (cap + i) k) +
      WhirHonestReachedPost.risk fuel (WhirHonestReachedPost.commands fuel (cap + j) g) := by
  have left := WhirHonestDrawRisk.bound pr fuel (OracleProgram.bind pick sc) (cap + i) pos
  have right := WhirHonestReachedPost.bound aux fuel (OracleProgram.bind pick post)
    (cap + j) grind pos small
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add left right))
  intro w bad
  by_cases ok : WhirHonestDrawRisk.good pr fuel w (value (sc (value pick w)) w)
  · right
    refine ⟨?_,?_⟩
    · change cost (OracleProgram.bind pick post) w ≤ _
      rw [charge]
      exact Nat.add_le_add (hp w) (ht _ w)
    · simp only [after]
      exact transfer _ w ok bad
  · left
    refine ⟨?_,?_⟩
    · change cost (OracleProgram.bind pick sc) w ≤ _
      rw [charge]
      exact Nat.add_le_add (hp w) (hs _ w)
    · change ¬ WhirHonestDrawRisk.good pr fuel w (value (OracleProgram.bind pick sc) w)
      rw [result]
      exact ok

theorem bound (pick : OracleProgram.Program (Job u × World)) (first : FirstOnly l)
    (grind : g = 17 ∨ g = 18) (pos : 0 < u.base.fuel)
    (small : limit l u g ≤ 2^51)
    (le : ∀ w, cost pick w ≤ commands l u) :
    law {w | ¬ success aux l u v (value pick w) w} ≤ risk l u g := by
  let _ : NeZero u.base.k := (compiled u).nz
  let f (a : Job u × World) := WhirHonestReaderFixed.fixed a.2 (fixed u a.1)
  let sc (a : Job u × World) : OracleProgram.Program
      (WhirHonestDrawSelector.Task u.base.n u.base.m u.base.k) :=
    scalar aux l (f a) v (packet u a).2
  exact combine aux u.base.d u.base.fuel (commands l u) (budget l)
    (WhirHonestEtaSelector.limit l (compiled u)) pick sc
    (fun a => tail aux l (f a) v (packet u a).2) (success aux l u v) grind pos small le
    (fun a => scalarCost aux l (f a) v (packet u a).2 first)
    (fun a => tailCost aux l (f a) v (packet u a).2 first)
    (fun a => transfer aux l (f a) v (packet u a).2 first)

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedDraw

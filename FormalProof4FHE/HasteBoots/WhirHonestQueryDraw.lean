module
public import FormalProof4FHE.HasteBoots.WhirHonestQuerySchedule
public import FormalProof4FHE.HasteBoots.WhirHonestQueryTape

@[expose] public section
/-! Charge the joint query selection before both continuation experiments.
Neither the terminal coefficients nor the readers must be fixed in advance. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryDraw
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirFixedAssignment (Fixed compiled)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptiveRisk (combine installed scalar tail transfer scalarCost tailCost risk)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestFixedSampling (commands)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestQueryTape (family)
open WhirHonestFourRoots (budget)
open WhirGoldFour (K)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (v : ℕ → K) (z : Job u × World)

def packet := family (fixed u z.1) (plan u z.1) z.1.h z.1.key z.2

def success := installed aux l (fixed u z.1) v (packet u z)

theorem bound (pick : OracleProgram.Program (Job u × World)) (first : FirstOnly l)
    (grind : g = 17 ∨ g = 18) (pos : 0 < u.base.fuel)
    (le : ∀ w, cost pick w ≤ commands l u) :
    law {w | ¬ success aux l u v (value pick w) w} ≤ risk aux l u := by
  let _ : NeZero u.base.k := (compiled u).nz
  let f (a : Job u × World) := WhirHonestReaderFixed.fixed a.2 (fixed u a.1)
  let sc (a : Job u × World) : OracleProgram.Program
      (WhirHonestDrawSelector.Task u.base.n u.base.m u.base.k) :=
    scalar aux l (f a) v (packet u a).2
  exact combine aux u.base.d u.base.fuel (commands l u) (budget l)
    (WhirHonestEtaSelector.limit l (compiled u)) pick sc
    (fun a => tail aux l (f a) v (packet u a).2) (success aux l u v) grind pos le
    (fun a => scalarCost aux l (f a) v (packet u a).2 first)
    (fun a => tailCost aux l (f a) v (packet u a).2 first)
    (fun a => transfer aux l (f a) v (packet u a).2 first)

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryDraw

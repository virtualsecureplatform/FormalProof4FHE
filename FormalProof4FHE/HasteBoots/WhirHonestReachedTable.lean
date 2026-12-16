module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedEstimate

public import FormalProof4FHE.HasteBoots.WhirHonestProfileTable

@[expose] public section
/-! Retain the unrestricted proof and also accept the shorter bounded search. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedTable
open NativeRootMessage (Digest)
open WhirHonestReachable (Keys capacity checked rows wires)
open WhirHonestGateTable (Table design)
open WhirHonestGateInputs (build check)
open WhirHonestQueryInputs (plans)
open WhirHonestProducerRisk (pool)
open WhirHonestEncodedRecipe (recipe)
open WhirPbsHonest (Wiring)
open WhirHonestWireShape (Data)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestPostRisk (profiles)
open WhirHonestCompletionTable (initial Reliable)
open WhirHonestCompletionTradeoff (preCost)
open WhirHonestReachedScore (fits)
noncomputable section

variable {ι α : Type} [Fintype α] (t : Table ι) (keys : Keys α) (route : α → ι)
    (pattern : α → Wiring t.c.m t.claim.n) (payload : Digest → Data t.c.m t.claim.n)

open WhirHonestReachableScore (count maximum least exactPool)
variable (g : ℕ) (l : Layout)

def total :=
  initial t l + WhirHonestFourRoots.budget l + 106517 +
    (2*t.c.k + 20)*(t.c.fuel+3) + 4*(2^g * 128)

def short := capacity t route pattern && decide (0 < t.c.attempts ∧
  WhirHonestCheckedRoutes.test t.c = true ∧ rows t route pattern = true ∧
  (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
  total t g l ≤ 2^51 ∧
  fits t.c.fuel (initial t l) (maximum t route) (preCost t l) (total t g l) = true)

def ready := short t route pattern g l || WhirHonestProfileTable.ready t route pattern g l

theorem previous (pass : WhirHonestProfileTable.ready t route pattern g l = true) :
    ready t route pattern g l = true := by simp [ready,pass]

variable {S R : Type} {q : ℕ} (aux : Auxiliary S R q g)

theorem reliable (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)
    (pass : ready t route pattern g l = true) :
    Reliable l aux v (checked t keys route pattern payload) fields := by
  rcases Bool.or_eq_true_iff.mp pass with pass|old
  case inr => exact WhirHonestProfileTable.reliable t keys route pattern payload g l aux fields v old
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (checked t keys route pattern payload).valid room
  obtain ⟨tries,routes,seed,grind,w0,w3,limit,cost⟩ := of_decide_eq_true price
  refine ⟨room,WhirHonestReachedEstimate.calibrated aux l
    (build (design t (route ∘ keys.read) (wires t keys pattern payload)) ok) fields v tries routes
    ((WhirHonestReachable.exactRows t keys route pattern payload ok).mp seed) grind ?_ w0 w3
    (maximum t route) ((exactPool t keys route pattern payload ok _).mp le_rfl) ?_⟩
  · rw [WhirHonestReachedDraw.formula]
    exact limit
  rw [WhirHonestReachedDraw.formula]
  exact cost

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedTable

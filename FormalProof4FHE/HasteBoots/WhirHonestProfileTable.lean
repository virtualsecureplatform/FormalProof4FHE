module
public import FormalProof4FHE.HasteBoots.WhirHonestProfileEstimate

public import FormalProof4FHE.HasteBoots.WhirHonestDecisionTest

@[expose] public section
/-! A reachable capacity and completion test independent of the four challenge profiles. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProfileTable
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
open WhirHonestCompletionTable (initial total Reliable)
open WhirHonestCompletionTradeoff (preCost)
open WhirHonestCompletionScore (fits)
noncomputable section

variable {ι α : Type} [Fintype α] (t : Table ι) (keys : Keys α) (route : α → ι)
    (pattern : α → Wiring t.c.m t.claim.n) (payload : Digest → Data t.c.m t.claim.n)

open WhirHonestReachableScore (count maximum least exactPool)
variable (g : ℕ) (l : Layout)

def score (e : ℕ) :=
  fits t.c.fuel (initial t l) e (preCost t l) (total t l g) 1

theorem smaller {e b : ℕ} (le : e ≤ b) (pass : score t g l b = true) :
    score t g l e = true := by
  unfold score fits at pass ⊢
  apply decide_eq_true
  refine le_trans ?_ (of_decide_eq_true pass)
  unfold WhirHonestCompletionScore.score
  gcongr

theorem exactScore :
    score t g l (maximum t route) = true ↔
      ∀ r, score t g l (count t (route (keys.read r))) = true := by
  refine ⟨fun pass r => smaller t g l ((least t keys route _).mp le_rfl r) pass,?_⟩
  intro pass
  have nonempty : Nonempty α := ⟨keys.read (fun _ => 0)⟩
  obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty) (count t ∘ route)
  obtain ⟨r,rfl⟩ := keys.covers j
  unfold maximum
  rw [eq]
  exact pass r

def ready := capacity t route pattern && decide (0 < t.c.attempts ∧
  WhirHonestCheckedRoutes.test t.c = true ∧ rows t route pattern = true ∧
  (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
  score t g l (maximum t route) = true)

variable {S R : Type} {q : ℕ} (aux : Auxiliary S R q g)

theorem reliable (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)
    (pass : ready t route pattern g l = true) :
    Reliable l aux v (checked t keys route pattern payload) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (checked t keys route pattern payload).valid room
  obtain ⟨tries,routes,seed,grind,w0,w3,cost⟩ := of_decide_eq_true price
  refine ⟨room,WhirHonestProfileEstimate.calibrated aux l
    (build (design t (route ∘ keys.read) (wires t keys pattern payload)) ok) fields v tries routes
    ((WhirHonestReachable.exactRows t keys route pattern payload ok).mp seed) grind w0 w3
    (maximum t route) ((exactPool t keys route pattern payload ok _).mp le_rfl) ?_⟩
  rw [WhirHonestCompletionLimit.formula]
  exact cost


theorem previous (pass : WhirHonestReachableScore.ready t route pattern aux l = true) :
    ready t route pattern g l = true := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨tries,routes,seed,grind,w0,w3,cost⟩ := of_decide_eq_true price
  refine Bool.and_eq_true_iff.mpr ⟨room,decide_eq_true ⟨tries,routes,seed,grind,w0,w3,?_⟩⟩
  unfold WhirHonestReachableScore.score fits at cost
  unfold score fits
  apply decide_eq_true
  refine le_trans ?_ (of_decide_eq_true cost)
  have hd : 1 ≤ (profiles aux).card := Finset.card_pos.mpr ⟨aux.first.profile,by simp [profiles]⟩
  unfold WhirHonestCompletionScore.score
  gcongr

theorem strictGain :
    fits 9 (2^55) 1 (2^55 + 2^20) (2^55 + 2^30) 1 = true ∧
    fits 9 (2^55) 1 (2^55 + 2^20) (2^55 + 2^30) 4 = false := by
  decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirHonestProfileTable

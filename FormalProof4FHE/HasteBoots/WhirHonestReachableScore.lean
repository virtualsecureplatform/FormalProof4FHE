module
public import FormalProof4FHE.HasteBoots.WhirHonestReachable

@[expose] public section
/-! Charge the largest distinct candidate set selected by a reachable routing decision. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachableScore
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

def count (j : ι) := (pool (recipe (t.seed j))).card

def maximum := Finset.univ.sup (count t ∘ route)

theorem least (e : ℕ) :
    maximum t route ≤ e ↔ ∀ r, count t (route (keys.read r)) ≤ e := by
  unfold maximum
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_univ,true_implies,Function.comp_apply,keys.covers.forall]

theorem exactPool (ok : ∀ r, check (design t (route ∘ keys.read)
    (wires t keys pattern payload)) r = true) (e : ℕ) :
    maximum t route ≤ e ↔
      let i := build (design t (route ∘ keys.read) (wires t keys pattern payload)) ok
      ∀ r, (pool (plans i r)).card ≤ e :=
  least t keys route e

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)

def score (e : ℕ) :=
  fits t.c.fuel (initial t l) e (preCost t l) (total t l g) (profiles aux).card

theorem smaller {e b : ℕ} (le : e ≤ b) (pass : score t aux l b = true) :
    score t aux l e = true := by
  unfold score fits at pass ⊢
  apply decide_eq_true
  refine le_trans ?_ (of_decide_eq_true pass)
  unfold WhirHonestCompletionScore.score
  gcongr

theorem exactScore :
    score t aux l (maximum t route) = true ↔
      ∀ r, score t aux l (count t (route (keys.read r))) = true := by
  refine ⟨fun pass r => smaller t aux l ((least t keys route _).mp le_rfl r) pass,?_⟩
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
  score t aux l (maximum t route) = true)

theorem reliable (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)
    (pass : ready t route pattern aux l = true) :
    Reliable l aux v (checked t keys route pattern payload) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (checked t keys route pattern payload).valid room
  obtain ⟨tries,routes,seed,grind,w0,w3,cost⟩ := of_decide_eq_true price
  refine ⟨room,WhirHonestStableEstimate.calibrated
    (build (design t (route ∘ keys.read) (wires t keys pattern payload)) ok) aux l fields v tries routes
    ((WhirHonestReachable.exactRows t keys route pattern payload ok).mp seed) grind w0 w3
    (maximum t route) ((exactPool t keys route pattern payload ok _).mp le_rfl) ?_⟩
  rw [WhirHonestCompletionLimit.formula]
  exact cost

variable [Fintype ι] {κ : ι → Type} [∀ j, Fintype (κ j)]
    (menu : ∀ j, κ j → Wiring t.c.m t.claim.n) (pick : ∀ j, κ (route j))

include keys in
theorem previous (pass : WhirHonestMenuCompletion.ready t menu aux l = true) :
    ready t route (fun j => menu (route j) (pick j)) aux l = true := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  simp only [WhirHonestStableTable.test,decide_eq_true_eq] at price
  obtain ⟨tries,routes,seed,grind,w0,w3,cost⟩ := price
  have ok := WhirHonestWireMenu.sufficient t menu (route ∘ keys.read) (fun r => pick (keys.read r))
    (fun r => WhirHonestWireShape.data (menu (route (keys.read r)) (pick (keys.read r)))) room
  refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true ⟨tries,routes,?_,grind,w0,w3,?_⟩⟩
  · unfold capacity WhirHonestGateTable.staticTest
    unfold WhirHonestWireMenu.capacity at room
    exact decide_eq_true fun j => of_decide_eq_true room (route j) (pick j)
  · unfold rows WhirHonestStableTable.rows
    unfold WhirHonestStableTable.rows at seed
    apply decide_eq_true
    intro j
    have h := of_decide_eq_true seed (route j)
    unfold WhirHonestStableRows.check at *
    apply decide_eq_true
    intro i
    obtain ⟨guard,zero⟩ := of_decide_eq_true h i
    have le : WhirHonestGateLayout.gates t.claim (menu (route j) (pick j)) ≤
        WhirHonestWireMenu.reserved t menu (route j) :=
      Finset.le_sup (f := fun k => WhirHonestGateLayout.gates t.claim (menu (route j) k))
        (Finset.mem_univ (pick j))
    exact ⟨fun e he => ⟨(Nat.add_le_add_left le _).trans (guard e he).1,(guard e he).2⟩,zero⟩
  · refine smaller t aux l ?_ cost
    apply (least t keys route _).mpr
    intro r
    exact WhirHonestSelectedTable.selected t (route ∘ keys.read) _ ok r

end
end FormalProof4FHE.HasteBoots.WhirHonestReachableScore

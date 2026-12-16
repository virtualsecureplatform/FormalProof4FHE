module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionScore
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionTable

@[expose] public section
/-! Use one combined budget for tables with either wiring strategy. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletionTradeoff
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQueryInputs (Inputs fixed plans)
open WhirHonestQueryBounds (failure sampling completion)
open WhirHonestQueryCover (cover)
open WhirHonestFixedSampling (commands)
open WhirHonestFourRoots (Roots budget)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestPostRisk (profiles)
open WhirHonestGateCover (capacity eligible recipes routed isolation)
open WhirHonestGateTable (Table design fixedWires dynamicWires staticTest dynamicTest)
open WhirHonestGateInputs (build check)
open WhirPbsHonest (Wiring)
open WhirHonestCompletionTable (initial candidates total seedRows Reliable)
open WhirHonestCompletionScore (price fits exactTest extendsPrevious eightTooShort)
open WhirHonestCompletionLimit (through limit formula distinct)
noncomputable section

variable {ι : Type} [Fintype ι] (t : Table ι) (l : Layout)
variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)

def preCost := WhirHonestDrawRisk.limit t.c.fuel (initial t l + budget l) t.c.k

def test := decide (0 < t.c.attempts ∧ WhirHonestCheckedRoutes.test t.c = true ∧
  seedRows t = true ∧ (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
  fits t.c.fuel (initial t l) (candidates t) (preCost t l) (total t l g) (profiles aux).card = true)

theorem previous (ok : WhirHonestCompletionTable.test t l g = true) : test t l aux = true := by
  simp only [WhirHonestCompletionTable.test,decide_eq_true_eq] at ok
  obtain ⟨tries,checked,seed,hf,he,grind,w0,w3,ht⟩ := ok
  refine decide_eq_true ⟨tries,checked,seed,grind,w0,w3,?_⟩
  apply extendsPrevious _ _ _ _ _ _ hf he _ _ ht (distinct aux)
  · unfold total
    omega
  · unfold preCost total WhirHonestDrawRisk.limit WhirHonestDrawSelector.cost WhirHonestDrawCost.budget
    have := Nat.mul_le_mul_right (t.c.fuel+3) (show 2*t.c.k+5 ≤ 2*t.c.k+20 by omega)
    omega

theorem fuel (pass : test t l aux = true) : 9 ≤ t.c.fuel := by
  simp only [test,decide_eq_true_eq] at pass
  obtain ⟨_,_,_,grind,_,_,cost⟩ := pass
  have hd : 1 ≤ (profiles aux).card := Finset.card_pos.mpr ⟨aux.first.profile,by simp [profiles]⟩
  have ht : 4*(2^17 * 267) ≤ total t l g := by
    unfold total
    apply le_trans _ (Nat.le_add_left _ _)
    rcases grind with rfl|rfl <;> decide
  by_contra! h
  rw [eightTooShort _ _ _ _ _ _ (by omega) ht hd] at cost
  contradiction

theorem aggregate (i : Inputs) (e : ℕ) (he : (cover (fixed i) (plans i)).card ≤ e)
    (pass : fits i.c.fuel (commands l (fixed i)) e (through l (fixed i))
      (limit l (fixed i) g) (profiles aux).card = true) :
    sampling i l + WhirHonestAdaptiveRisk.risk aux l (fixed i) ≤ 1 / 2^128 := by
  have mono (f j u n d : ℕ) :
      price f j (cover (fixed i) (plans i)).card u n d ≤ price f j e u n d := by
    unfold price WhirHonestRetryRisk.risk
    gcongr
  exact (mono i.c.fuel _ _ _ _).trans ((exactTest ..).mp pass)

variable (route : Digest → ι) (wires : Digest → Wiring t.c.m t.claim.n)
    (ok : ∀ r, check (design t route wires) r = true)
    (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)

theorem table (pass : test t l aux = true) :
    law (failure (build (design t route wires) ok) aux l fields v) ≤ 1 / 2^128 := by
  let i := build (design t route wires) ok
  let items := recipes route t wires ok
  have hf := fuel t l aux pass
  simp only [test,decide_eq_true_eq] at pass
  obtain ⟨tries,routes,valid,grind,w0,w3,cost⟩ := pass
  have rows : WhirHonestGateCover.rowTest (fixed i) items = true := valid
  obtain ⟨first,sep⟩ := (isolation l).mpr ⟨w0,w3⟩
  have same : plans i = items ∘ route := routed route t wires ok
  have seed (r : Digest) : WhirHonestSeedRows.test (fixed i) (plans i r) = true := by
    rw [same]
    unfold WhirHonestGateCover.rowTest at rows
    exact (of_decide_eq_true rows) (route r)
  refine (completion i aux l fields v tries routes seed (by change 0 < t.c.fuel; omega)
    grind first sep).trans (aggregate l aux i (candidates t) ?_ ?_)
  · rw [same]
    exact (Finset.card_le_card (WhirHonestGateCover.upper (fixed i) items route)).trans
      (WhirHonestGateCover.bound (fixed i) items)
  · rw [formula]
    exact cost

theorem perDigest (pass : (dynamicTest t && test t l aux) = true) :
    Reliable l aux v (dynamicWires t route wires) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (dynamicWires t route wires).valid room
  exact ⟨room,table t l aux route wires ok fields v price⟩

theorem perEntry (w : ι → Wiring t.c.m t.claim.n)
    (pass : (staticTest t w && test t l aux) = true) :
    Reliable l aux v (fixedWires t route w) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (fixedWires t route w).valid room
  exact ⟨room,table t l aux route (w ∘ route) ok fields v price⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletionTradeoff

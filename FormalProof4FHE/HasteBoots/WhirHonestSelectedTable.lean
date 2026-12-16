module
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedEstimate

@[expose] public section
/-! Use the maximum padding count across recipes for either table wiring strategy. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedTable
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestQueryBounds (failure)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestPostRisk (profiles)
open WhirHonestGateCover (recipes routed item)
open WhirHonestGateTable (Table design fixedWires dynamicWires staticTest dynamicTest)
open WhirHonestGateInputs (build check)
open WhirPbsHonest (Wiring)
open WhirHonestCompletionTable (initial candidates total seedRows Reliable)
open WhirHonestCompletionScore (fits exactTest)
open WhirHonestCompletionTradeoff (preCost)
open WhirHonestEncodedRecipe (recipe)
open WhirHonestPackageSampler (left right)
open WhirHonestPaddingCandidates (positions count)
open WhirHonestProducerRisk (pool)
open WhirHonestCompletionLimit (formula)
noncomputable section

variable {ι : Type} [Fintype ι] (t : Table ι) (l : Layout)
variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)

def extra (j : ι) :=
  (positions (left (recipe (t.seed j)))).card + (positions (right (recipe (t.seed j)))).card

def maximum := WhirLookupLayout.length t.c.br.keys + WhirLookupLayout.length t.c.ks.keys + 1 +
  Finset.univ.sup (extra t)

/-- Two entries with the same padding count. This checks the arithmetic only. -/
example :
    fits 9 (2^48) (1 + max (2^79) (2^79)) (2^48 + 2^20) (2^48 + 2^30) 4 = true ∧
    fits 9 (2^48) (1 + (2^79 + 2^79)) (2^48 + 2^20) (2^48 + 2^30) 4 = false := by
  decide +kernel

theorem previousSize : maximum t ≤ candidates t := by
  apply Nat.add_le_add_left
  exact Finset.sup_le fun j hj => Finset.single_le_sum (f := extra t) (fun _ _ => Nat.zero_le _) hj

def test := decide (0 < t.c.fuel ∧ 0 < t.c.attempts ∧ WhirHonestCheckedRoutes.test t.c = true ∧
  seedRows t = true ∧ (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
  fits t.c.fuel (initial t l) (maximum t) (preCost t l) (total t l g) (profiles aux).card = true)

theorem previous (ok : WhirHonestCompletionTradeoff.test t l aux = true) :
    test t l aux = true := by
  have hf := WhirHonestCompletionTradeoff.fuel t l aux ok
  simp only [WhirHonestCompletionTradeoff.test,decide_eq_true_eq] at ok
  obtain ⟨tries,checked,seed,grind,w0,w3,pass⟩ := ok
  refine decide_eq_true ⟨by omega,tries,checked,seed,grind,w0,w3,?_⟩
  rw [exactTest] at pass ⊢
  refine le_trans ?_ pass
  unfold WhirHonestCompletionScore.price WhirHonestRetryRisk.risk
  have := previousSize t
  gcongr

variable (route : Digest → ι) (wires : Digest → Wiring t.c.m t.claim.n)
    (ok : ∀ r, check (design t route wires) r = true)
    (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)

theorem selected (r : Digest) :
    let i := build (design t route wires) ok
    (pool (plans i r)).card ≤ maximum t := by
  intro i
  rw [routed,Function.comp_apply,item]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (WhirHonestQueryCover.common_size _) ?_)
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (count _) (count _)).trans ?_)
  exact Finset.le_sup (f := extra t) (Finset.mem_univ (route r))

theorem table (pass : test t l aux = true) :
    law (failure (build (design t route wires) ok) aux l fields v) ≤ 1 / 2^128 := by
  let i := build (design t route wires) ok
  let items := recipes route t wires ok
  simp only [test,decide_eq_true_eq] at pass
  obtain ⟨hf,tries,routes,valid,grind,w0,w3,cost⟩ := pass
  have rows : WhirHonestGateCover.rowTest (fixed i) items = true := valid
  have same : plans i = items ∘ route := routed route t wires ok
  have seed (r : Digest) : WhirHonestSeedRows.test (fixed i) (plans i r) = true := by
    rw [same]
    unfold WhirHonestGateCover.rowTest at rows
    exact (of_decide_eq_true rows) (route r)
  refine WhirHonestSelectedEstimate.calibrated i aux l fields v tries routes seed hf grind
    w0 w3 (maximum t) (selected t route wires ok) ?_
  rw [formula]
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
end FormalProof4FHE.HasteBoots.WhirHonestSelectedTable

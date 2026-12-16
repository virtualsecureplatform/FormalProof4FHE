module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionPrice
public import FormalProof4FHE.HasteBoots.WhirHonestGateCover

@[expose] public section
/-! A single completion bound for the computed output, including the nonce and sampler tails. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletionLimit
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQueryInputs (Inputs fixed plans)
open WhirHonestQueryBounds (failure sampling completion)
open WhirHonestQueryCover (cover)
open WhirHonestFixedSampling (commands)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestPostRisk (profiles)
open WhirHonestGateCover (capacity eligible recipes routed isolation)
open WhirHonestGateTable (Table design)
open WhirHonestGateInputs (build check)
open WhirPbsHonest (Wiring)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)

def through (u : Fixed) :=
  WhirHonestDrawRisk.limit u.base.fuel (commands l u + WhirHonestFourRoots.budget l) u.base.k

def limit (u : Fixed) (bits : ℕ) := WhirHonestPostRisk.commands u.base.fuel
  (commands l u + WhirHonestEtaSelector.limit l (compiled u)) bits

theorem ledger (u : Fixed) (bits : ℕ) :
    limit l u bits = through l u + 4 + WhirHonestPostChain.budget u.base.fuel 267 bits := by
  unfold limit through WhirHonestPostRisk.commands WhirHonestEtaSelector.limit
    WhirHonestEtaProgram.cost WhirHonestDrawRisk.limit WhirHonestDrawSelector.cost
  change commands l u + (WhirHonestFourRoots.budget l + ((2^16-1) +
    (7 + WhirHonestDrawCost.budget u.base.fuel u.base.k + 4 + 0))) + _ = _
  omega

theorem formula (u : Fixed) (bits : ℕ) :
    limit l u bits = commands l u + WhirHonestFourRoots.budget l + 106517 +
      (2*u.base.k + 20)*(u.base.fuel+3) + 4*(2^bits * 267) := by
  rw [ledger]
  unfold through WhirHonestDrawRisk.limit WhirHonestDrawSelector.cost
    WhirHonestDrawCost.budget WhirHonestPostChain.budget WhirHonestPostStage.cost
    WhirHonestMining.cap
  simp only [show (2^16-1 : ℕ) = 65535 from rfl,
    show (2^14-1 : ℕ) = 16383 from rfl,show (2^13-1 : ℕ) = 8191 from rfl]
  ring

theorem distinct : (profiles aux).card ≤ 4 := by
  unfold profiles
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))))

theorem aggregate (i : Inputs) (hf : 9 ≤ i.c.fuel)
    (he : commands l (fixed i) * (cover (fixed i) (plans i)).card ≤ 2^127)
    (ht : limit l (fixed i) g ≤ 2^47) :
    sampling i l + WhirHonestAdaptiveRisk.risk aux l (fixed i) ≤ 1 / 2^128 := by
  have pre : commands l (fixed i) ≤ through l (fixed i) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have post : through l (fixed i) ≤ limit l (fixed i) g := by
    rw [ledger]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact WhirHonestCompletionPrice.numeric i.c.fuel _ _ _ _ _ hf he
    (pre.trans post) post ht (distinct aux)

variable {ι : Type} [Fintype ι] (route : Digest → ι) (t : Table ι)
    (wires : Digest → Wiring t.c.m t.claim.n)
    (ok : ∀ r, check (design t route wires) r = true)

def calibrated (bits : ℕ) := eligible route t wires ok l bits &&
  decide (9 ≤ t.c.fuel ∧ limit l (fixed (build (design t route wires) ok)) bits ≤ 2^47)

theorem table (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)
    (pass : calibrated l route t wires ok g = true) :
    law (failure (build (design t route wires) ok) aux l fields v) ≤ 1 / 2^128 := by
  let i := build (design t route wires) ok
  let items := recipes route t wires ok
  simp only [calibrated,Bool.and_eq_true,eligible,decide_eq_true_eq] at pass
  obtain ⟨⟨tries,routes,rows,fuel,le,grind,widths⟩,hf,ht⟩ := pass
  obtain ⟨first,sep⟩ := (isolation l).mpr widths
  have same : plans i = items ∘ route := routed route t wires ok
  have seed (r : Digest) : WhirHonestSeedRows.test (fixed i) (plans i r) = true := by
    rw [same]
    unfold WhirHonestGateCover.rowTest at rows
    exact (of_decide_eq_true rows) (route r)
  refine (completion i aux l fields v tries routes seed fuel grind first sep).trans
    (aggregate aux l i hf ?_ ht)
  rw [same]
  exact (Nat.mul_le_mul_left _ ((Finset.card_le_card
    (WhirHonestGateCover.upper (fixed i) items route)).trans
    (WhirHonestGateCover.bound (fixed i) items))).trans le

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletionLimit

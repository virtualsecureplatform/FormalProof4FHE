module
public import FormalProof4FHE.HasteBoots.WhirNonceRisk

@[expose] public section
/-! Group posterior selection probabilities by the case returned.
A threshold for each case lets its existing risk bound cover the
ordinary contribution while charging the excess on all accepting logs. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceGrouping
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace seen)
open WhirAuxFinish (cell)
open WhirJointQueries (Seed)
open WhirPowRetries (cycle)
open WhirNonceSelector (step)
open WhirCompactSelection (charge)
open WhirForcedLifetime (uncertified joint)
open WhirNonceSparse (score)
open WhirNonceRisk (total term)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (pick : ℕ → Case) (q : ℕ)

def choices := (Finset.range q).image pick

def indices (c : Case) := (Finset.range q).filter fun i => pick i = c

def mass (r : Trace) := (256 : ENNReal)⁻¹ ^ (seen r).card

def probability (c : Case) (r : Trace) :=
  ∑ i ∈ indices pick q c, score b s r i

theorem group :
    total b s pick q =
      ∑ c ∈ choices pick q, ∑ r ∈ joint c, probability b s pick q c r * mass r := by
  have sub : ∀ i ∈ Finset.range q, pick i ∈ choices pick q :=
    fun _ m => Finset.mem_image_of_mem pick m
  rw [total,← Finset.sum_fiberwise_of_maps_to sub]
  apply Finset.sum_congr rfl
  intro c _
  simp only [probability,Finset.sum_mul]
  rw [Finset.sum_comm (s := joint c)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [term,(Finset.mem_filter.mp hi).2]
  rfl

def excess (c : Case) (t : ENNReal) :=
  ∑ r ∈ logs (c.withMode true).verifier,
    (probability b s pick q c r - t) * mass r

def cost (c : Case) (t : ENNReal) :=
  t * (charge c / (2 : ENNReal)^92) + excess b s pick q c t

theorem bound (c : Case) (t : ENNReal) :
    ∑ r ∈ joint c, probability b s pick q c r * mass r ≤ cost b s pick q c t := by
  have cap : ∑ r ∈ joint c, mass r ≤ charge c / (2 : ENNReal)^92 := by
    have h := WhirCompactSelection.one c
    rw [WhirCompactSelection.event,Case.mass] at h
    simp only [cell,assignment_mass] at h
    exact h
  have sub : joint c ⊆ logs (c.withMode true).verifier := Finset.filter_subset _ _
  unfold cost excess
  refine le_trans ?_ (add_le_add (mul_le_mul_right cap t)
    (Finset.sum_le_sum_of_subset sub))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← add_mul,add_comm]
  exact mul_le_mul_left le_tsub_add _

def budget (threshold : Case → ENNReal) :=
  ∑ c ∈ choices pick q, cost b s pick q c (threshold c)

theorem transfer (threshold : Case → ENNReal) :
    total b s pick q ≤ budget b s pick q threshold := by
  rw [group]
  exact Finset.sum_le_sum fun c _ => bound b s pick q c (threshold c)

theorem risk (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) (threshold : Case → ENNReal)
    (ok : budget b s pick q threshold + WhirPowRetries.miss b ^ q ≤ 1 / 2^80) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 :=
  (WhirNonceRisk.interval b s pick grind fit).2.trans
    ((add_le_add (transfer b s pick q threshold) le_rfl).trans ok)

theorem cycle_risk (grind : b = 17 ∨ b = 18) (threshold : Case → ENNReal)
    (ok : budget b s pick (2^64) threshold ≤ 1 / 2^80) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 := by
  rw [WhirNonceRisk.exact b s pick grind]
  exact (transfer b s pick _ threshold).trans ok

end
end FormalProof4FHE.HasteBoots.WhirNonceGrouping

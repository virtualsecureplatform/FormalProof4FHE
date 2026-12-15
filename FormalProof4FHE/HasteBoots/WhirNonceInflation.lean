module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget
public import FormalProof4FHE.HasteBoots.WhirScaledPool

@[expose] public section
/-! Bound adaptive selection by the increase in selection probabilities
after observing an accepting verifier trace. Different cases can attain
their largest increases on different traces. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceInflation
open InputIndexedOracle MeasureTheory
open OracleProgram (Program)
open WhirLogSelection (Case Trace chosen record)
open WhirPreludeCases (logs)
open WhirAuxFinish (cell)
open WhirAdaptiveNonce (Plan grind)
open WhirAdaptiveNonceBudget (choices portion posterior best budget)
open WhirScaledSelection (fee)
open WhirScaledPool (eligible capacity)
open scoped Classical
noncomputable section

variable {A : Type} (p : Program A) (plan : A → Plan) (q : Trace → ℕ)

theorem normalized (r : Trace) : ∑ c ∈ choices p plan q, posterior p plan q c r ≤ 1 := by
  have pos : law (cell r) ≠ 0 := by
    rw [cell,assignment_mass]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  rw [← ENNReal.mul_le_mul_iff_left pos (measure_ne_top _ _),one_mul,Finset.sum_mul]
  simp only [WhirAdaptiveNonceBudget.split]
  rw [Finset.sum_comm]
  conv_rhs => rw [WhirAdaptiveSearch.partition p]
  apply Finset.sum_le_sum
  intro l hl
  let a := plan (chosen p l)
  let n := min (q l) (2^64)
  have sub : ∀ i ∈ Finset.range n, a.pick i ∈ choices p plan q :=
    fun _ m => Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image_of_mem a.pick m⟩
  rw [WhirCertificateInterval.pair]
  unfold portion
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left zero_le
  have all := WhirNonceBudget.at_most_one a.bits a.seed (fun _ => a.pick 0) n
    (grind a) (min_le_right _ _) (a.pick 0) (l ++ r)
  simp [WhirNonceGrouping.probability,WhirNonceGrouping.indices] at all
  rw [← Finset.sum_fiberwise_of_maps_to sub] at all
  exact all

def prior (c : Case) := posterior p plan q c []

theorem capped (c : Case) (t : ENNReal)
    (h : ∀ r ∈ logs (c.withMode true).verifier, posterior p plan q c r ≤ t) :
    best p plan q c ≤ t * ((fee c : ENNReal) / 2^138) := by
  refine (WhirAdaptiveNonceBudget.optimal p plan q c t).trans_eq ?_
  unfold WhirAdaptiveNonceBudget.cost WhirNonceBudget.curve
  rw [Finset.sum_eq_zero (fun r hr => by rw [tsub_eq_zero_of_le (h r hr),zero_mul]),add_zero]

/-- Each case may use a different multiplier. -/
theorem weighted (k : Case → ℕ)
    (price : ∀ c ∈ choices p plan q, k c * fee c ≤ 2^58)
    (bias : ∀ c ∈ choices p plan q, ∀ r ∈ logs (c.withMode true).verifier,
      posterior p plan q c r ≤ prior p plan q c * k c) :
    budget p plan q ≤ 1 / 2^80 := by
  have unit (c : Case) (m : c ∈ choices p plan q) :
      (k c : ENNReal) * (fee c / (2 : ENNReal)^138) ≤ 1 / 2^80 := by
    rw [← mul_div_assoc,← Nat.cast_mul]
    refine (ENNReal.div_le_div_right (Nat.cast_le.mpr (price c m)) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  refine le_trans (b := (∑ c ∈ choices p plan q, posterior p plan q c []) * (1 / 2^80))
    ?_ (mul_le_of_le_one_left zero_le (normalized p plan q []))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c m => (capped p plan q c _ (bias c m)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (unit c m) _

theorem uniform (commands : ℕ) (hard : Bool)
    (size : ∀ c ∈ choices p plan q, eligible commands hard c)
    (bias : ∀ c ∈ choices p plan q, ∀ r ∈ logs (c.withMode true).verifier,
      posterior p plan q c r ≤ prior p plan q c * capacity commands hard) :
    budget p plan q ≤ 1 / 2^80 := by
  apply weighted p plan q (fun _ => capacity commands hard) _ bias
  intro c m
  exact (Nat.mul_le_mul_left _ (WhirScaledPool.each (size c m))).trans
    (Nat.div_mul_le_self _ _)

end
end FormalProof4FHE.HasteBoots.WhirNonceInflation

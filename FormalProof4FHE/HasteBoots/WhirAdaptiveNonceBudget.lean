module
public import FormalProof4FHE.HasteBoots.WhirScaledSelection
public import FormalProof4FHE.HasteBoots.WhirAdaptiveNonce

@[expose] public section
/-! Optimize a single allowance per distinct case across all seed
histories and all first hits. Only accepting verifier logs are needed
to state the upper bound. -/
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget
open InputIndexedOracle MeasureTheory
open OracleProgram (Program)
open WhirLogSelection (Trace Case chosen record)
open WhirPreludeCases (logs)
open WhirAdaptiveNonce (Plan lower gap failure grind)
open WhirNonceGrouping (probability mass)
open WhirNonceBudget (curve knots)
open WhirCertificateInterval (weight)
open WhirCompactSelection (charge)
open WhirScaledSelection (fee)
open WhirForcedLifetime (joint)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {A : Type} (p : Program A) (plan : A → Plan) (q : Trace → ℕ)

def choices := (logs (record p)).biUnion fun l =>
  WhirNonceGrouping.choices (plan (chosen p l)).pick (min (q l) (2^64))

def portion (l : Trace) (c : Case) (r : Trace) :=
  let a := plan (chosen p l)
  probability a.bits a.seed a.pick (min (q l) (2^64)) c (l ++ r) * weight l r

def posterior (c : Case) (r : Trace) :=
  (∑ l ∈ logs (record p), portion p plan q l c r) / law (cell r)

theorem split (c : Case) (r : Trace) :
    posterior p plan q c r * law (cell r) = ∑ l ∈ logs (record p), portion p plan q l c r := by
  have pos : law (cell r) ≠ 0 := by
    rw [cell,assignment_mass]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  exact ENNReal.div_mul_cancel pos (measure_ne_top _ _)

theorem bounded (c : Case) (r : Trace) : posterior p plan q c r ≤ 1 := by
  have pos : law (cell r) ≠ 0 := by
    rw [cell,assignment_mass]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  rw [← ENNReal.mul_le_mul_iff_left pos (measure_ne_top _ _),split,one_mul]
  conv_rhs => rw [WhirAdaptiveSearch.partition p]
  apply Finset.sum_le_sum
  intro l _
  let a := plan (chosen p l)
  rw [WhirCertificateInterval.pair]
  exact mul_le_of_le_one_left zero_le
    (WhirNonceBudget.at_most_one a.bits a.seed a.pick _ (grind a) (min_le_right _ _) c (l ++ r))

theorem group :
    lower p plan q =
      ∑ c ∈ choices p plan q, ∑ r ∈ joint c, posterior p plan q c r * law (cell r) := by
  simp only [split]
  conv_rhs =>
    arg 2
    ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := choices p plan q)]
  apply Finset.sum_congr rfl
  intro l hl
  let a := plan (chosen p l)
  let n := min (q l) (2^64)
  have sub : ∀ i ∈ Finset.range n, a.pick i ∈ choices p plan q :=
    fun _ m => Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image_of_mem a.pick m⟩
  change (∑ i ∈ Finset.range n, WhirNonceJoin.term a.bits a.seed l (a.pick i) i) = _
  rw [← Finset.sum_fiberwise_of_maps_to sub]
  apply Finset.sum_congr rfl
  intro c _
  simp only [portion,probability,Finset.sum_mul]
  rw [Finset.sum_comm (s := joint c)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [WhirNonceJoin.term,(Finset.mem_filter.mp hi).2]

def candidates (c : Case) :=
  knots (logs (c.withMode true).verifier) (posterior p plan q c)

def cost (c : Case) := curve (logs (c.withMode true).verifier) (posterior p plan q c)
    (fun r => law (cell r)) (fee c / (2 : ENNReal)^138)

def best (c : Case) :=
  (candidates p plan q c).inf' ⟨0,Finset.mem_insert_self _ _⟩ (cost p plan q c)

def budget := ∑ c ∈ choices p plan q, best p plan q c

theorem optimal (c : Case) (t : ENNReal) :
    best p plan q c ≤ cost p plan q c t := by
  obtain ⟨z,h,le⟩ := WhirNonceBudget.endpoint (logs (c.withMode true).verifier)
    (posterior p plan q c) (fun r => law (cell r)) (fee c / (2 : ENNReal)^138) t
  exact (Finset.inf'_le (cost p plan q c) h).trans le

theorem priced (c : Case) : best p plan q c ≤ fee c / (2 : ENNReal)^138 := by
  have zero : ∑ r ∈ logs (c.withMode true).verifier,
      (posterior p plan q c r - 1) * law (cell r) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [tsub_eq_zero_of_le (bounded p plan q c r),zero_mul]
  simpa only [cost,curve,zero,one_mul,add_zero] using optimal p plan q c 1

theorem previous_price (c : Case) :
    (fee c : ENNReal) / 2^138 ≤ charge c / (2 : ENNReal)^92 := by
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr (WhirScaledSelection.old c)) _).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show 138 = 92 + 46 by decide,pow_add,
    ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

theorem charged (c : Case) : best p plan q c ≤ charge c / (2 : ENNReal)^92 :=
  (priced p plan q c).trans (previous_price c)

theorem previous_curve (c : Case) (t : ENNReal) :
    best p plan q c ≤ curve (logs (c.withMode true).verifier) (posterior p plan q c)
      (fun r => law (cell r)) (charge c / (2 : ENNReal)^92) t :=
  (optimal p plan q c t).trans (add_le_add (mul_le_mul_right (previous_price c) t) le_rfl)

theorem bound : lower p plan q ≤ budget p plan q := by
  rw [group]
  apply Finset.sum_le_sum
  intro c _
  apply Finset.le_inf'
  intro t _
  have cap : ∑ r ∈ joint c, law (cell r) ≤ fee c / (2 : ENNReal)^138 := by
    have h := WhirScaledSelection.one c
    rw [WhirCompactSelection.event,Case.mass] at h
    exact h
  have sub : joint c ⊆ logs (c.withMode true).verifier := Finset.filter_subset _ _
  unfold cost curve
  refine le_trans ?_ (add_le_add (mul_le_mul_right cap t) (Finset.sum_le_sum_of_subset sub))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← add_mul,add_comm]
  exact mul_le_mul_left le_tsub_add _

theorem risk (ok : budget p plan q + gap p plan q ≤ 1 / 2^80) :
    law (failure p plan) ≤ 1 / 2^80 :=
  WhirAdaptiveNonce.risk p plan q ((add_le_add (bound p plan q) le_rfl).trans ok)

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget

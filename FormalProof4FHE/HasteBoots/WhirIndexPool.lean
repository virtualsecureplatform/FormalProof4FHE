module
public import FormalProof4FHE.HasteBoots.WhirNonceEnvelope

@[expose] public section
/-! A different pool at each nonce index, with no separation assumptions
between preparation, mining and verification. -/
namespace FormalProof4FHE.HasteBoots.WhirIndexPool
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case record chosen)
open WhirPreludeCases (logs)
open WhirAuxFinish (cell)
open WhirAdaptiveNonce (Plan failure)
open WhirNonceEnvelope (weight)
open WhirCompactSelection (event)
open WhirScaledSelection (fee)
open scoped Classical
noncomputable section

variable {A : Type} (p : OracleProgram.Program A) (plan : A → Plan)

theorem index_bound (i m : ℕ) (pool : Finset Case)
    (inside : ∀ l ∈ logs (record p), (plan (chosen p l)).pick i ∈ pool)
    (size : ∀ l ∈ logs (record p), l.length + 2 * ((plan (chosen p l)).pick i).budget ≤ m) :
    (∑ l ∈ logs (record p), let a := plan (chosen p l); WhirNonceJoin.term a.bits a.seed l (a.pick i) i) ≤
      weight m i * law (⋃ c ∈ pool, event c) := by
  rw [WhirAdaptiveSearch.partition p,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  refine (WhirNonceEnvelope.term _ l i m (size l hl)).trans (mul_le_mul_right (measure_mono ?_) _)
  exact fun w h => ⟨h.1,Set.mem_iUnion₂.mpr ⟨_,inside l hl,h.2⟩⟩

theorem uniform (pool : ℕ → Finset Case) (m price : ℕ)
    (inside : ∀ i < 2^64, ∀ l ∈ logs (record p), (plan (chosen p l)).pick i ∈ pool i)
    (size : ∀ i < 2^64, ∀ l ∈ logs (record p),
      l.length + 2 * ((plan (chosen p l)).pick i).budget ≤ m)
    (cost : ∀ i < 2^64, ∑ c ∈ pool i, fee c ≤ price) :
    law (failure p plan) ≤ (((m + 2^18) * price : ℕ) : ENNReal) / 2^138 := by
  rw [WhirAdaptiveNonce.exact,WhirAdaptiveNonce.lower]
  simp only [min_self,WhirAdaptiveNonce.prefixRisk]
  rw [Finset.sum_comm,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_left (WhirNonceEnvelope.total m (2^64)) _)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have lt := Finset.mem_range.mp hi
  refine (index_bound p plan i m (pool i) (inside i lt) (size i lt)).trans ?_
  exact mul_le_mul_right ((WhirScaledSelection.total _).trans
    (ENNReal.div_le_div_right (Nat.cast_le.mpr (cost i lt)) _)) _

theorem risk (pool : ℕ → Finset Case) (m price : ℕ)
    (inside : ∀ i < 2^64, ∀ l ∈ logs (record p), (plan (chosen p l)).pick i ∈ pool i)
    (size : ∀ i < 2^64, ∀ l ∈ logs (record p),
      l.length + 2 * ((plan (chosen p l)).pick i).budget ≤ m)
    (cost : ∀ i < 2^64, ∑ c ∈ pool i, fee c ≤ price)
    (ok : (m + 2^18) * price ≤ 2^58) :
    law (failure p plan) ≤ 1 / 2^80 := by
  refine (uniform p plan pool m price inside size cost).trans
    ((ENNReal.div_le_div_right (Nat.cast_le.mpr ok) _).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirIndexPool

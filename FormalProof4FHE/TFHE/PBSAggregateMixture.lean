module
public import FormalProof4FHE.TFHE.PBSAggregateWeights
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

open Circuit
variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem slice (P : Secret → Prop) (F : Secret × Ω → Prop) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ k, P k → μ.real {w | F (k,w)} ≤ q) :
    ((uniform Secret).prod μ).real {w | P w.1 ∧ F w} ≤
      q * (uniform Secret).real (Set.ofPred P) := by
  let S := Set.ofPred P
  let ρ := uniform Secret
  have hm : MeasurableSet S := (Set.to_countable _).measurableSet
  have he : (∫⁻ k, S.indicator (fun _ => ENNReal.ofReal q) k ∂ρ) =
      ENNReal.ofReal q * ρ S := by
    rw [lintegral_indicator hm,setLIntegral_const]
  rw [measureReal_def,Measure.prod_apply ((Set.to_countable _).measurableSet)]
  have hb : ENNReal.ofReal q * ρ S ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_mono hb ?_).trans ?_
  · rw [← he]
    apply lintegral_mono
    intro k
    by_cases hk : P k
    · rw [Set.indicator_of_mem (show k ∈ S from hk)]
      apply (ENNReal.le_ofReal_iff_toReal_le (by finiteness) hq).mpr
      refine (measureReal_mono ?_).trans (h k hk)
      exact fun _ hw => hw.2
    rw [Set.indicator_of_notMem (show k ∉ S from hk)]
    simp [Set.preimage,hk]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hq]
  exact le_rfl

theorem positive_cost (c : Certificate) : 0 ≤ c.probability := by
  unfold Certificate.probability
  positivity

/-- The choice of the certificate only inspects the original secret.
The calculation can be used for a single gate, a list or a weighted
subevent. In particular no success-conditioned independence is used. -/
theorem mixture (F : Secret × Ω → Prop) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ k, ¬exceptional k → ∀ c : Certificate, c.accepts → c.limits.d = 48 →
      FitsKey c.limits (secret k) → μ.real {w | F (k,w)} ≤ m * c.probability) :
    ((uniform Secret).prod μ).real {w | ¬exceptional w.1 ∧ F w} ≤ m * (1/2^45) := by
  let A (c : Certificate) (k : Secret) := ¬exceptional k ∧ FitsKey c.limits (secret k)
  have first (c : Certificate) (hc : c.accepts) (hd : c.limits.d = 48) :
      ((uniform Secret).prod μ).real {w | A c w.1 ∧ F w} ≤ m * c.probability := by
    have hp := mul_nonneg hm (positive_cost c)
    apply Gates.average _ _ hp
    intro k
    by_cases hk : A c k
    · refine (measureReal_mono ?_).trans (h k hk.1 c hc hd hk.2)
      exact fun _ hw => hw.2
    simpa [hk] using hp
  have later (b c : Certificate) (k : ℕ) (hc : c.accepts) (hd : c.limits.d = 48)
      (hb : checkWeight b.limits k) :
      ((uniform Secret).prod μ).real
        {w | (A c w.1 ∧ exceedsLimit b.limits w.1) ∧ F w} ≤
          m * c.probability * (1/2^k) := by
    have hp := mul_nonneg hm (positive_cost c)
    refine (slice μ (fun x => A c x ∧ exceedsLimit b.limits x) F hp (fun x hx => h x hx.1.1 c hc hd hx.1.2)).trans ?_
    refine mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans (weight_tail b.limits k hb)) hp
    exact fun _ hw => hw.2
  obtain ⟨_,ht,hi,hu,ho⟩ := accepts
  obtain ⟨ht',hi',hu'⟩ := weight_checks
  have h₁ := (measureReal_union_le _ _).trans (add_le_add (first typical ht rfl)
    (later typical middle 4 hi rfl ht'))
  have h₂ := (measureReal_union_le _ _).trans (add_le_add h₁ (later middle upper 10 hu rfl hi'))
  have h₃ := (measureReal_union_le _ _).trans (add_le_add h₂ (later upper outer 20 ho rfl hu'))
  refine (measureReal_mono ?_).trans (h₃.trans ?_)
  · rintro ⟨k,w⟩ ⟨hk,hf⟩
    have good := not_or.mp hk
    by_cases ht : FitsKey typical.limits (secret k)
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hk,ht⟩,hf⟩))
    by_cases hi : FitsKey middle.limits (secret k)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hk,hi⟩,ht⟩,hf⟩))
    by_cases hu : FitsKey upper.limits (secret k)
    · exact Or.inl (Or.inr ⟨⟨⟨hk,hu⟩,hi⟩,hf⟩)
    have hj := not_not.mp good.1
    exact Or.inr ⟨⟨⟨hk,⟨hj.low,hj.high⟩⟩,hu⟩,hf⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost48 hm)
  exact le_of_eq (by ring)

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

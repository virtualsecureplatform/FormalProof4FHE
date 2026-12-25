module
public import FormalProof4FHE.TFHE.PBSFourStepGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Coupled (Certificate band1 band2 band3 band4 band5 band6 validBands valid55 bands55)
open Circuit

theorem cost_nonneg (c : Certificate) : 0 ≤ cost c := by unfold cost;positivity

def total (z : Certificate) : List (Certificate × ℕ) → ℝ → ℝ
  | [],m => cost z * m
  | (q,k)::qs,m => cost q * m + total z qs (1/2^k)

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem mixed (F : Secret × Ω → Prop) (d : ℕ)
    (h : ∀ k, ¬exceptional k → ∀ c : Certificate, Coupled.accepts c → c.limits.d = d →
      FitsKey c.limits (secret k) → μ.real {w | F (k,w)} ≤ cost c)
    (z : Certificate) (qs : List (Certificate × ℕ)) (hc : validBands d z qs)
    (P : Secret → Prop) (r : ℝ) (hp : (uniform Secret).real (Set.ofPred P) ≤ r) :
    ((uniform Secret).prod μ).real {w | (¬exceptional w.1 ∧ P w.1) ∧ F w} ≤ total z qs r := by
  have take (c : Certificate) (ha : Coupled.accepts c) (hd : c.limits.d = d)
      (A : Secret → Prop) (b : ℝ) (hb : (uniform Secret).real (Set.ofPred A) ≤ b) :
      ((uniform Secret).prod μ).real
        {w | ((¬exceptional w.1 ∧ A w.1) ∧ FitsKey c.limits (secret w.1)) ∧ F w} ≤
          cost c * b := by
    let B := fun k => (¬exceptional k ∧ A k) ∧ FitsKey c.limits (secret k)
    have hu := cost_nonneg c
    refine (Aggregate.slice μ B F hu (fun k hk => h k hk.1.1 c ha hd hk.2)).trans ?_
    refine mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans hb) hu
    exact fun _ hw => hw.1.2
  induction qs generalizing P r with
  | nil =>
    obtain ⟨ha,hd,hz⟩ := hc
    refine (measureReal_mono ?_).trans (take z ha hd P r hp)
    intro w hw
    exact ⟨⟨hw.1,hz _ (not_not.mp (not_or.mp hw.1.1).1)⟩,hw.2⟩
  | cons p qs ih =>
    obtain ⟨q,k⟩ := p
    obtain ⟨ha,hd,hb,ht⟩ := hc
    rw [total]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
      (take q ha hd P r hp) (ih ht _ _ (Aggregate.weight_tail _ _ hb))))
    intro w hw
    by_cases hz : FitsKey q.limits (secret w.1)
    · exact .inl ⟨⟨hw.1,hz⟩,hw.2⟩
    exact .inr ⟨⟨hw.1.1,hz⟩,hw.2⟩


theorem amount55 : total band6 bands55 1 ≤ 113/2^50 := by
  norm_num [bands55,total,cost,band1,band2,band3,band4,band5,band6]

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

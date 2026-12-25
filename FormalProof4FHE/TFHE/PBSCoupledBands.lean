module
public import FormalProof4FHE.TFHE.PBSCoupledGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open Circuit
def validBands (d : ℕ) (z : Certificate) : List (Certificate × ℕ) → Prop
  | [] => accepts z ∧ z.limits.d = d ∧ (∀ s, FitsKey joint s → FitsKey z.limits s)
  | (q,k)::qs => accepts q ∧ q.limits.d = d ∧ Aggregate.checkWeight q.limits k ∧ validBands d z qs

def bill (z : Certificate) : List (Certificate × ℕ) → ℝ → ℝ
  | [],m => probability z * m
  | (q,k)::qs,m => probability q * m + bill z qs (1/2^k)

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem mix (F : Secret × Ω → Prop) (d : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ k, ¬exceptional k → ∀ c : Certificate, accepts c → c.limits.d = d →
      FitsKey c.limits (secret k) → μ.real {w | F (k,w)} ≤ m * probability c)
    (z : Certificate) (qs : List (Certificate × ℕ)) (hc : validBands d z qs)
    (P : Secret → Prop) (r : ℝ) (hp : (uniform Secret).real (Set.ofPred P) ≤ r) :
    ((uniform Secret).prod μ).real {w | (¬exceptional w.1 ∧ P w.1) ∧ F w} ≤ m * bill z qs r := by
  have take (c : Certificate) (ha : accepts c) (hd : c.limits.d = d)
      (A : Secret → Prop) (b : ℝ) (hb : (uniform Secret).real (Set.ofPred A) ≤ b) :
      ((uniform Secret).prod μ).real
        {w | ((¬exceptional w.1 ∧ A w.1) ∧ FitsKey c.limits (secret w.1)) ∧ F w} ≤
          m * (probability c * b) := by
    let B := fun k => (¬exceptional k ∧ A k) ∧ FitsKey c.limits (secret k)
    have hu := mul_nonneg hm (positive_cost c)
    rw [← mul_assoc]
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
    rw [bill,mul_add]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
      (take q ha hd P r hp) (ih ht _ _ (Aggregate.weight_tail _ _ hb))))
    intro w hw
    by_cases hz : FitsKey q.limits (secret w.1)
    · exact .inl ⟨⟨hw.1,hz⟩,hw.2⟩
    exact .inr ⟨⟨hw.1.1,hz⟩,hw.2⟩

def bands55 := [(band1,5),(band2,9),(band3,14),(band4,20),(band5,29)]

theorem valid55 : validBands 55 band6 bands55 := by
  obtain ⟨a,b,c,d,e,f⟩ := accepted55
  obtain ⟨u,v,x,y,z⟩ := weights55
  exact ⟨a,rfl,u,b,rfl,v,c,rfl,x,d,rfl,y,e,rfl,z,f,rfl,fun _ h => ⟨h.low,h.high⟩⟩

theorem mixture55 (F : Secret × Ω → Prop) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ k, ¬exceptional k → ∀ c : Certificate, accepts c → c.limits.d = 55 →
      FitsKey c.limits (secret k) → μ.real {w | F (k,w)} ≤ m * probability c) :
    ((uniform Secret).prod μ).real {w | ¬exceptional w.1 ∧ F w} ≤ m * (84/2^50) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left costs55 hm)
  refine le_trans ?_ ((mix μ F 55 hm h _ _ valid55 (fun _ => True) 1 (by simp)).trans_eq ?_)
  · exact measureReal_mono fun _ hw => ⟨⟨hw.1,trivial⟩,hw.2⟩
  simp only [bands55,bill]
  ring

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

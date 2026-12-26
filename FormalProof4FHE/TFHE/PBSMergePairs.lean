module
public import FormalProof4FHE.TFHE.PBSVerifierExamples
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
/-! Two input draws are used only to compute a second moment. -/

variable {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Countable X] [Fintype Y] (ν : Measure X) [IsProbabilityMeasure ν]

def together (P : X → Prop) (f : X → Y) (w : X × X) :=
  P w.1 ∧ P w.2 ∧ f w.1 = f w.2

theorem pairs (P : X → Prop) (f : X → Y) :
    (ν.prod ν).real (Set.ofPred (together P f)) =
      ∑ y, (Transport.mass ν P f y)^2 := by
  rw [Transport.partition _ _ (fun w => f w.1)]
  apply Finset.sum_congr rfl
  intro y _
  have he : {w | together P f w ∧ f w.1 = y} =
      {x | P x ∧ f x = y} ×ˢ {x | P x ∧ f x = y} := by
    ext w
    exact ⟨fun ⟨⟨h,k,e⟩,r⟩ => ⟨⟨h,r⟩,k,e.symm.trans r⟩,
      fun ⟨⟨h,r⟩,k,s⟩ => ⟨⟨h,k,r.trans s.symm⟩,r⟩⟩
  rw [Transport.mass,he,measureReal_prod_prod,sq]
  rfl

theorem unit [Nonempty Y] (P : X → Prop) (f : X → Y) (Q : Y → Prop) (a : ℝ) :
    2*a * ν.real {x | P x ∧ Q (f x)} ≤
      (Fintype.card Y:ℝ) * (ν.prod ν).real (Set.ofPred (together P f)) +
      a^2 * (𝔼 y, flag (Q y)) := by
  classical
  have hn : 0 < (Fintype.card Y:ℝ) := by positivity
  rw [Transport.partition ν (fun x => P x ∧ Q (f x)) f,pairs,Fintype.expect_eq_sum_div_card,
    Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : Q y
  · have he : Transport.mass ν (fun x => P x ∧ Q (f x)) f y = Transport.mass ν P f y := by
      unfold Transport.mass
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hp,_⟩,e⟩ => ⟨hp,e⟩,fun ⟨hp,e⟩ => ⟨⟨hp,e.symm ▸ h⟩,e⟩⟩
    rw [he,flag_true h,← mul_div_assoc,mul_one,← sub_le_iff_le_add',le_div_iff₀ hn]
    nlinarith only [sq_nonneg ((Fintype.card Y:ℝ)*Transport.mass ν P f y-a)]
  have hm : Transport.mass ν (fun x => P x ∧ Q (f x)) f y = 0 := by
    unfold Transport.mass
    convert measureReal_empty (μ := ν) using 2
    exact Set.eq_empty_of_forall_notMem fun x ⟨⟨_,hq⟩,e⟩ => h (e ▸ hq)
  rw [hm,mul_zero,flag_false h,zero_div,mul_zero,add_zero]
  positivity
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSTentCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (ready high low)
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
  (s : Finset Op) (a l : ℕ)

theorem abnormal (hv : Grouped.ready v s) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ ¬regular v (high s a) a l R z)) ≤
      (high s a).card * (2^39/2^l) := by
  let I := high s a
  let P := fun (e : ↥I) R z => v.ok R z e.val.2 ∧
    thick v e.val.2 l R (v.get R z e.val.2)
  have he (e : ↥I) : (𝔼 R, 𝔼 z, flag (P e R z)) ≤ 2^39/2^l :=
    (normal v _ _ (hv e.val (Finset.mem_filter.mp e.property).1).2).1
  refine le_trans (b := 𝔼 R, 𝔼 z, ∑ e, flag (P e R z)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      le_trans (monoFlag ?_) (union_flags _)
    rintro ⟨hp,hn⟩
    by_contra h
    exact hn fun e he ha he' => h ⟨⟨e,he⟩,v.earlier R z a _ ha hp,he'⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun e _ => he e).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

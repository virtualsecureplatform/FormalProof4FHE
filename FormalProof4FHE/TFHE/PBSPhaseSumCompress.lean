module
public import FormalProof4FHE.TFHE.PBSPhaseSumProduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

variable {H : Type} [AddCommGroup H]

omit [Fintype A] in
theorem compress (u : B → H) (D : ℕ) (h : fibres u r D)
    (he : ∀ a b, displacement v r a = displacement v r b →
      displacement u r a = displacement u r b) :
    fibres v r D := by
  intro z
  change (preimage v r z).card ≤ D
  rcases (preimage v r z).eq_empty_or_nonempty with hz|⟨b,hb⟩
  · simp [hz]
  refine le_trans ?_ (h (displacement u r b))
  refine Finset.card_le_card (fun a ha => ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    he _ _ ((read _ _ ha).trans (read _ _ hb).symm)⟩

omit [Fintype A] in
theorem counts (u : A) :
    (preimage v (r+1) u).card = ∑ b, (preimage v r (u - v b)).card := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => B)
  have hh (r : ℕ) (a : A) : (preimage v r a).card =
      ∑ t, if displacement v r t = a then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  simp only [hh]
  rw [← Fintype.sum_equiv e (fun t => if displacement v (r+1) (e t) = u then (1:ℕ) else 0)
    _ (fun _ => rfl),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  have he : e (b,t) = Fin.cons b t := rfl
  rw [he,displacement,Fin.sum_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero,displacement,eq_sub_iff_add_eq,add_comm]
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

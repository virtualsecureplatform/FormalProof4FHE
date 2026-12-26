module
public import FormalProof4FHE.TFHE.PBSShuffleSumFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {r : ℕ} (V : Fin r → B → A) (f : A → ℝ) (D : ℝ)

variable {H : Type} [AddCommGroup H]

theorem compress {M : ℕ} (U : Fin r → B → H) (h : fibres U M)
    (he : ∀ a b, disp V a = disp V b → disp U a = disp U b) :
    fibres V M := by
  intro z
  change (preimage V z).card ≤ M
  rcases (preimage V z).eq_empty_or_nonempty with hz|⟨b,hb⟩
  · simp [hz]
  refine le_trans ?_ (h (disp U b))
  refine Finset.card_le_card (fun a ha => ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    he _ _ ((read _ ha).trans (read _ hb).symm)⟩

theorem counts (v : B → A) (u : A) :
    (preimage (Fin.cons v V) u).card = ∑ b, (preimage V (u - v b)).card := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => B)
  have hh {l : ℕ} (W : Fin l → B → A) (a : A) : (preimage W a).card =
      ∑ t, if disp W t = a then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  simp only [hh]
  rw [← Fintype.sum_equiv e
    (fun t => if disp (Fin.cons v V) (e t) = u then (1:ℕ) else 0) _
    (fun _ => rfl),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  have he : e (b,t) = Fin.cons b t := rfl
  rw [he,disp,Fin.sum_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero,disp,eq_sub_iff_add_eq,add_comm]
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

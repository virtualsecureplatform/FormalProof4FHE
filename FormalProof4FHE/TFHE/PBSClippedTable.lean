module
public import FormalProof4FHE.TFHE.PBSClippedAtoms
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
open scoped Classical
variable {Y Z : Type} [Fintype Y] [Fintype Z]

def risk (a b : ℝ) (P : Y → Prop) (Q : Z → Prop) (J : Y × Z → Prop) :=
  a * (𝔼 y, flag (P y)) + b * (𝔼 z, flag (Q z)) + a*b * (𝔼 v, flag (J v))

theorem table (u : Y → ℝ) (v : Z → ℝ)
    (hu : ∀ y, 0 ≤ u y) (hv : ∀ z, 0 ≤ v z)
    (su : ∑ y, u y = 1) (sv : ∑ z, v z = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P : Y → Prop) (Q : Z → Prop) (J : Y × Z → Prop) :
    Profile.portion (fun w => P w.1 ∨ Q w.2 ∨ J w) (fun w => u w.1 * v w.2) ≤
      Profile.excess u (fun _ => 1/Fintype.card Y) a +
      Profile.excess v (fun _ => 1/Fintype.card Z) b + risk a b P Q J := by
  rw [Profile.portion,Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
    atom (P y) (Q z) (J (y,z)) (hu y) (hv z)
      (show 0 ≤ a*(1/Fintype.card Y) by positivity)
      (show 0 ≤ b*(1/Fintype.card Z) by positivity)) ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    su,sv,mul_one,one_mul,Profile.excess,risk,Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  exact le_of_eq (by ring)
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

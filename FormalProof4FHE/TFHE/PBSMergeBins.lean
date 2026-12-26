module
public import FormalProof4FHE.TFHE.PBSMergeDetect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
abbrev Slice := RoundIdx → Fin 16

/-- Every bin, including the two end bins, has at least 16 representatives. -/
def embed (p : Transport.Angles × Slice) : Vector := fun i =>
  ⟨32 * (p.1 i).val - 16 + (p.2 i).val,by
    have h := (p.1 i).isLt
    have g := (p.2 i).isLt
    omega⟩

theorem inverse (p : Transport.Angles × Slice) : Transport.angles (embed p) = p.1 := by
  funext i
  apply Fin.ext
  simp only [Transport.angles,embed]
  have h := (p.2 i).isLt
  omega

theorem injective : Function.Injective embed := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  have hab : a = b := (inverse _).symm.trans ((congrArg Transport.angles he).trans (inverse _))
  subst b
  refine Prod.ext rfl ?_
  change x = y
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val (congrFun he i))

theorem expand (P : Transport.Angles → Prop) :
    (∑ x : Transport.Angles × Slice, flag (P x.1)) ≤
      ∑ v, flag (P (Transport.angles v)) := by
  classical
  let A := (Finset.univ.image embed)
  refine le_trans (b := ∑ v ∈ A, flag (P (Transport.angles v))) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => flag_nonneg _)
  rw [Finset.sum_image injective.injOn]
  simp only [inverse,le_refl]

theorem ratio :
    Fintype.card Vector ≤ 2^630 * Fintype.card (Transport.Angles × Slice) := by
  simp only [Vector,Slice,Z,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

theorem expand_mean (P : Transport.Angles → Prop) :
    (𝔼 a, flag (P a)) ≤ 2^630 * (𝔼 v, flag (P (Transport.angles v))) := by
  have he : (𝔼 x : Transport.Angles × Slice, flag (P x.1)) = 𝔼 a, flag (P a) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp only [Fintype.expect_const]
  rw [← he,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm ((2:ℝ)^630),mul_assoc]
  exact mul_le_mul (expand P) (by exact_mod_cast ratio) (by positivity)
    (Finset.sum_nonneg fun _ _ => flag_nonneg _)
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

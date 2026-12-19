module
public import FormalProof4FHE.TFHE.PBSFiveAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
  (t : Twiddles) (r : RowWords)
local notation "s" => secret k

theorem average_odd :
    (𝔼 x, 𝔼 w, 𝔼 v, 𝔼 u, 𝔼 R, flag (anyOdd s t r u v w x R)) ≤ 1/2^45 := by
  rw [swap_four]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => any_odd_bound s t r _ _ _

theorem reference_five :
    (𝔼 x, 𝔼 w, 𝔼 v, 𝔼 u, 𝔼 R, 𝔼 m, flag (possible5 k bits e t r u v w x R m)) ≤ 1/2^43 := by
  refine le_trans (Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun w _ =>
    Finset.expect_le_expect fun v _ => Finset.expect_le_expect fun u _ =>
    Finset.expect_le_expect fun R _ => average k bits e t r u v w x R) ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  have h := sparse_cells s t r
  have g := pair_cells s t r
  have j := average_odd k t r
  linarith

theorem swap_six {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] (f : A → B → C → D → E → F → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, 𝔼 g, f a b c d e g) =
      𝔼 c, 𝔼 d, 𝔼 e, 𝔼 g, 𝔼 b, 𝔼 a, f a b c d e g := by
  rw [swap_five]
  apply Finset.expect_congr rfl
  intro c _
  apply Finset.expect_congr rfl
  intro d _
  apply Finset.expect_congr rfl
  intro e _
  have inner (b : B) : (𝔼 a, 𝔼 g, f a b c d e g) = 𝔼 g, 𝔼 a, f a b c d e g :=
    Finset.expect_comm _ _ _
  simp only [inner]
  rw [Finset.expect_comm]

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

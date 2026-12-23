import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMaskFamily

/-! # Isolation under a polynomial list of public mask shifts -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



def isolatedAt {α : Type} [AddCommGroup α] (P : α → Prop) (z : α) (l : ℕ) (x : α) :=
  P x ∧ ∀ j : Fin l, ¬P (x + (j.val+1) • z)

theorem isolated_density {α : Type} [Fintype α] [AddCommGroup α]
    (P : α → Prop) (z : α) (l : ℕ) :
    (𝔼 x, if isolatedAt P z l x then (1:ℝ) else 0) ≤ 1/((l:ℝ)+1) := by
  let G := fun x ↦ if isolatedAt P z l x then (1:ℝ) else 0
  have h (i : Fin (l+1)) : (𝔼 x, G x) = 𝔼 x, G (x + i.val • z) :=
    (Fintype.expect_equiv (Equiv.addRight (i.val • z)) _ G (fun _ ↦ rfl)).symm
  have hs (x : α) (i j : Fin (l+1)) (hi' : isolatedAt P z l (x + i.val • z))
      (hj : isolatedAt P z l (x + j.val • z)) : j ≤ i := by
    by_contra! he
    apply hi'.2 ⟨j.val-i.val-1, by omega⟩
    simp only [add_assoc,← add_smul,show i.val+(j.val-i.val-1+1) = j.val by omega]
    exact hj.1
  change (𝔼 x, G x) ≤ _
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he : ((l:ℝ)+1)*(𝔼 x, G x) =
      ∑ i : Fin (l+1), 𝔼 x, G (x + i.val • z) := by
    simp_rw [← h]
    simp
  rw [he,← Finset.expect_sum_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := α)) (1:ℝ)]
  apply Finset.expect_le_expect
  intro x _
  unfold G
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  apply Finset.card_le_one.mpr
  intro i hi' j hj
  exact le_antisymm (hs x j i (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi').2)
    (hs x i j (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hj).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

module
public import FormalProof4FHE.TFHE.PBSNarrowInside
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {ρ α β : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Fintype β]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (R : RingTape) (x x' : Space) (s w : Finset Op)

open Grouped (many targets)
variable [Nonempty α] (F : RingTape → α → Space)

theorem first (hb : b < a) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ retains v b t R z ∧ retains v c t R z ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z)))^2 ≤
    2^w.card * 𝔼 R, 𝔼 z, 𝔼 u, 𝔼 j, flag (v.ok R z b ∧ retains v b t R z ∧ retains v c t R z ∧
      applied s a (v.get R z) (F R u) = applied s a (v.get R z) (F R j)) := by
  rw [Finset.mul_expect]
  refine (Smooth.square _).trans (Finset.expect_le_expect ?_)
  intro R _
  rw [Finset.mul_expect]
  refine (Smooth.square _).trans (Finset.expect_le_expect ?_)
  intro z _
  by_cases h : v.ok R z a ∧ retains v b t R z ∧ retains v c t R z
  · simp only [h.1,h.2.1,h.2.2,v.earlier R z a b hb h.1,true_and]
    refine (many (targets w (v.get R z)) (fun u => applied s a (v.get R z) (F R u))).trans ?_
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _) (Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => flag_nonneg _)
  have hh : ∀ P, ¬(v.ok R z a ∧ retains v b t R z ∧ retains v c t R z ∧ P) :=
    fun _ hu => h ⟨hu.1,hu.2.1,hu.2.2.1⟩
  simp only [flag_false (hh _),Fintype.expect_const]
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _)

set_option exponentiation.threshold 8192 in
theorem price {g h : ℕ} (hg : g+2*t+2*h ≤ 2719) :
    2^g * ((2^(t+1))^2 * (1/(2:ℝ)^2721)) ≤ (1/2^h)^2 := by
  rw [←mul_assoc,←pow_mul,←pow_add,mul_one_div,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

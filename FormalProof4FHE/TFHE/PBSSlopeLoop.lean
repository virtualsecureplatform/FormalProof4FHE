module
public import FormalProof4FHE.TFHE.PBSSlopeNeighbor
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (targets)
set_option exponentiation.threshold 4096
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α]
  (v : Exposure.Trace ρ) (a b : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)

theorem single_loop (hf : Light F) (g : RingTape → ℕ → Space) {h : ℕ}
    (hc : w.card ≤ 2*h) :
    (𝔼 R, 𝔼 u, flag (label (F R u) (F R u) ∈ targets w (g R))) ≤ 2^h/2^901 := by
  let P := fun R u => label (F R u) (F R u) ∈ targets w (g R)
  let Q := fun R x => ∃ m : ↥(targets w (g R)), ∃ s, strip (Rectangle.center m.val s) x x
  have he (R u) (hp : P R u) (d) : Q R (F R u + widen d) := by
    obtain ⟨s,hs⟩ := signs _ _ (show label (F R u) (F R u) = label (F R u) (F R u) from rfl)
    exact ⟨⟨_,hp⟩,s,in_strip _ _ _ _ _ hs⟩
  have hu (R) : (𝔼 x, flag (Q R x)) ≤ 2^w.card * (1/2^2668) := by
    refine (Four.sum_bound (fun m : ↥(targets w (g R)) =>
      fun x => ∃ s, strip (Rectangle.center m.val s) x x) (fun m => all_signs m.val)).trans ?_
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (transfer_sq F P Q he hu).trans ?_
  have hn := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    (by positivity : (0:ℝ) ≤ 1/2^2668)
  refine (mul_le_mul hf hn (by positivity) (by positivity)).trans ?_
  rw [div_pow,←pow_mul,←pow_mul,mul_comm h,mul_left_comm,←mul_one_div (2^(2*h):ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem loop (hf : Light F) {h : ℕ} (hc : w.card ≤ 2*h)
    (hs : ∀ e ∈ s, e.1 = a) (h₁ : (a,a) ∈ s)
    (hl : ∀ e ∈ s.erase (a,a), e.1 < a) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 2^h/2^901 := by
  have he : s = {(a,a)} := by
    ext e
    rw [Finset.mem_singleton]
    exact ⟨fun he => Classical.byContradiction fun hn =>
      (hl e (Finset.mem_erase.mpr ⟨hn,he⟩)).ne (hs e he),fun h => h.symm ▸ h₁⟩
  subst s
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ => le_trans ?_
    (single_loop F w hf (fun R => v.get R z) hc)
  simp only [applied,edgesum,Finset.sum_singleton,replaceAt,ite_true]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => monoFlag And.right
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

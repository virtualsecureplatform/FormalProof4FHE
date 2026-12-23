module
public import FormalProof4FHE.TFHE.PBSGroupedNeighbor
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α]
  (v : Exposure.Trace ρ) (a b : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)

theorem single_loop (hf : Light F) (g : RingTape → ℕ → Space) {h : ℕ}
    (hc : w.card ≤ h+678) :
    (𝔼 R, 𝔼 u, flag (label (F R u) (F R u) ∈ targets w (g R))) ≤ 2^h/2^648 := by
  let T := w.powerset
  let P := fun (j : ↥T) R u => label (F R u) (F R u) = -edgesum j.val (g R)
  refine le_trans (b := 𝔼 R, 𝔼 u, ∑ j, flag (P j R u)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun u _ =>
      le_trans (monoFlag ?_) (union_flags _)
    intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact ⟨⟨j,hj⟩,he.symm⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun (j : ↥T) _ => loop_fixed F hf (fun R => -edgesum j.val (g R))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,show T.card = 2^w.card from
    Finset.card_powerset _,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
  refine (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    (by positivity : (0:ℝ) ≤ 2^1326)).trans_eq ?_
  rw [pow_add]
  ring

theorem loop (hf : Light F) {h : ℕ} (hc : w.card ≤ h+678)
    (hs : ∀ e ∈ s, e.1 = a) (h₁ : (a,a) ∈ s)
    (hl : ∀ e ∈ s.erase (a,a), e.1 < a) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 2^h/2^648 := by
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
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

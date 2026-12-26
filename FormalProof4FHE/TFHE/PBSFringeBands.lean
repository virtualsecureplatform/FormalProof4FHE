module
public import FormalProof4FHE.TFHE.PBSFringeTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (many targets)
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (s w : Finset Op) (F : RingTape → α → Space)
set_option exponentiation.threshold 8192

theorem price {g h : ℕ} (hg : g+(t+2)+2*h ≤ 2693) :
    2^22/2^t * (2^g * ((2^(t+2+1))^2 * (1/(2:ℝ)^2721))) ≤ (1/2^(h+1))^2 := by
  rw [← mul_assoc (2^g:ℝ),←pow_mul,←pow_add,mul_one_div,div_mul_div_comm,
    ←pow_add,←pow_add,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem band (hs : orderedEdges s) (hl : lastAt s a)
    (hb : witnessAt s a b) (hc : witnessAt (s.erase (a,b)) a c)
    (h₁ : Seam.ready v b) (h₂ : Seam.ready v c) (hf : Narrow.Fine F)
    {h : ℕ} (hu : w.card+(t+2)+2*h ≤ 2693) :
    (𝔼 R, 𝔼 z, flag (outside v a b c t R z) * chance v a b c (t+2) s w F R z) ≤
      1/2^(h+1) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (Strata.restrict _ _).trans (le_trans ?_ (price t hu))
  exact mul_le_mul (tail v a b c t hb.1.2 hc.1.2 h₁ h₂)
    (neighbors v a b c (t+2) s w F hs hl hb hc h₁ h₂ hf)
    (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _)
    (by positivity)

/-- Increase the cutoff two bits at a time. Only the newly admitted histories
need a second moment estimate, with the probability of missing the old cutoff
as a factor. No independence of the neighbors is required. -/
theorem stratified (hs : orderedEdges s) (hl : lastAt s a)
    (hb : witnessAt s a b) (hc : witnessAt (s.erase (a,b)) a c)
    (h₁ : Seam.ready v b) (h₂ : Seam.ready v c) (hf : Narrow.Fine F)
    {h : ℕ} (hu : w.card+t+2*h ≤ 2693) :
    (𝔼 R, 𝔼 z, chance v a b c t s w F R z) ≤ 1/2^h := by
  induction t using Nat.strong_induction_on generalizing h with
  | ind t ih =>
  by_cases ht : t ≤ 26
  · apply le_of_sq_le_sq _ (by positivity)
    refine (Smooth.square _).trans ?_
    refine le_trans (Finset.expect_le_expect fun R _ => Smooth.square (chance v a b c t s w F R)) ?_
    exact (neighbors v a b c t s w F hs hl hb hc h₁ h₂ hf).trans
      (Narrow.price t (by omega))
  obtain ⟨m,rfl⟩ : ∃ m, t = m+2 := ⟨t-2,by omega⟩
  have he := ih m (by omega) (h := h+1) (by omega)
  have hp := band v a b c m s w F hs hl hb hc h₁ h₂ hf hu
  refine le_trans (Finset.expect_le_expect fun R _ =>
    Finset.expect_le_expect fun z _ => step v a b c m s w F R z) ?_
  simp only [Finset.expect_add_distrib]
  refine (add_le_add he hp).trans_eq ?_
  rw [pow_succ]
  field_simp
  norm_num
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

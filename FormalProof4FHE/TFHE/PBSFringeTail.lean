module
public import FormalProof4FHE.TFHE.PBSFringeSecond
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

/-- Missing either of the two previous cutoffs along a live history. -/
def outside (R : RingTape) (z : ρ) : Prop :=
  v.ok R z a ∧ ¬ (retains v b t R z ∧ retains v c t R z)

theorem tail (hb : b < a) (hc : c < a)
    (h₁ : Seam.ready v b) (h₂ : Seam.ready v c) :
    (𝔼 R, 𝔼 z, flag (outside v a b c t R z)) ≤ 2^22/2^t := by
  have H := add_le_add (normal v b t h₁) (normal v c t h₂)
  rw [← add_div,show (2:ℝ)^21+2^21 = 2^22 by norm_num] at H
  refine le_trans ?_ H
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => flag_union ?_
  rintro ⟨hg,hh⟩
  by_cases hp : thick v b t R (v.get R z b)
  · exact .inl ⟨v.earlier R z a b hb hg,hp⟩
  exact .inr ⟨v.earlier R z a c hc hg,Classical.byContradiction fun hn => hh ⟨hp,hn⟩⟩

omit [Nonempty ρ] [Nonempty α] in
theorem step (R : RingTape) (z : ρ) :
    chance v a b c (t+2) s w F R z ≤ chance v a b c t s w F R z +
      flag (outside v a b c t R z) * chance v a b c (t+2) s w F R z := by
  by_cases h : outside v a b c t R z
  · rw [flag_true h,one_mul]
    exact le_add_of_nonneg_left (Finset.expect_nonneg fun _ _ => flag_nonneg _)
  rw [flag_false h,zero_mul,add_zero]
  refine Finset.expect_le_expect fun u _ => monoFlag ?_
  rintro ⟨ha,_,_,hm⟩
  have hk : retains v b t R z ∧ retains v c t R z := Classical.byContradiction fun hn => h ⟨ha,hn⟩
  exact ⟨ha,hk.1,hk.2,hm⟩
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

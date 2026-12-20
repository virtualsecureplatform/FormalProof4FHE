module
public import FormalProof4FHE.TFHE.PBSDoubleViewCut
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {ρ α β : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Fintype β]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (R : RingTape) (x x' : Space) (s w : Finset Op)

def retains (z : ρ) := ¬thick v b t R (v.get R z b)

def test (B : ρ → Marks) (z : ρ) :=
  v.ok R z b ∧ retains v b t R z ∧ retains v c t R z ∧
    diff x x' (v.get R z b) + (diff x x' (v.get R z c) + B z) = 0

theorem inside (hb : Available v b) (hc : Available v c) (hl : c < b)
    (B : ρ → Marks)
    (hs : ∀ z z', (∀ j < c, v.get R z j = v.get R z' j) → B z = B z') :
    (𝔼 z, flag (test v b c t R x x' B z)) ≤ (2^(t+1))^2 * allowance x x' := by
  let P := fun (z : ρ) y w => ¬thick v b t R y ∧ ¬thick v c t R w ∧
    diff x x' y + (diff x x' w + B z) = 0
  obtain ⟨σ,_,_,J,hj,he⟩ := chosen v b t hb
  obtain ⟨τ,_,_,K,hk,hf⟩ := chosen v c t hc
  refine expose v b c J K R hj hk hl P ?_ ?_
  · intro z z' y w h
    simp only [P,hs z z' h,imp_self]
  intro z
  simp only [P,he,hf]
  exact fixed J K t R x x' (B z)

variable (F : RingTape → α → Space)
set_option exponentiation.threshold 8192

theorem mean (hb : Available v b) (hc : Available v c) (hl : c < b) (hf : Light F)
    (B : RingTape → Space → Space → ρ → Marks)
    (hs : ∀ R x x' z z', (∀ j < c, v.get R z j = v.get R z' j) → B R x x' z = B R x x' z') :
    (𝔼 R, 𝔼 z, 𝔼 u, 𝔼 w, flag (test v b c t R (F R u) (F R w)
      (B R (F R u) (F R w)) z)) ≤ (2^(t+1))^2 * (1/2^2578) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area_bound F hf) (by positivity))
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun R _ => ?_
  rw [Exposure.reorder]
  exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun w _ =>
    inside v b c t R _ _ hb hc hl _ (hs R _ _)
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

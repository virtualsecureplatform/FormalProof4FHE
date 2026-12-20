module
public import FormalProof4FHE.TFHE.PBSNarrowChoose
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

def retains (z : ρ) := ¬thick v b t R (v.get R z b)

def matchPair (B : ρ → Marks) (z : ρ) :=
  v.ok R z b ∧ retains v b t R z ∧ retains v c t R z ∧
    DoubleView.diff x x' (v.get R z b) + (DoubleView.diff x x' (v.get R z c) + B z) = 0

theorem inside (hb : sourceAt v b) (hc : sourceAt v c) (hl : c < b)
    (B : ρ → Marks)
    (hs : ∀ z z', (∀ j < c, v.get R z j = v.get R z' j) → B z = B z') :
    (𝔼 z, flag (matchPair v b c t R x x' B z)) ≤ (2^(t+1))^2 * area x x' := by
  let P := fun (z : ρ) y w => ¬thick v b t R y ∧ ¬thick v c t R w ∧
    DoubleView.diff x x' y + (DoubleView.diff x x' w + B z) = 0
  obtain ⟨σ,_,_,J,hj,_,he⟩ := chosen v b t hb
  obtain ⟨τ,_,_,K,hk,_,hf⟩ := chosen v c t hc
  refine DoubleView.expose v b c J K R hj hk hl P ?_ ?_
  · intro z z' y w h
    simp only [P,hs z z' h,imp_self]
  intro z
  simp only [P,he,hf]
  exact relation J K t R x x' (B z)

variable (F : RingTape → α → Space)
set_option exponentiation.threshold 8192

theorem mean (hb : sourceAt v b) (hc : sourceAt v c) (hl : c < b) (hf : Fine F)
    (B : RingTape → Space → Space → ρ → Marks)
    (hs : ∀ R x x' z z', (∀ j < c, v.get R z j = v.get R z' j) → B R x x' z = B R x x' z') :
    (𝔼 R, 𝔼 z, 𝔼 u, 𝔼 w, flag (matchPair v b c t R (F R u) (F R w)
      (B R (F R u) (F R w)) z)) ≤ (2^(t+1))^2 * (1/2^2721) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun R _ => ?_
  rw [Exposure.reorder]
  exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun w _ =>
    inside v b c t R _ _ hb hc hl _ (hs R _ _)
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

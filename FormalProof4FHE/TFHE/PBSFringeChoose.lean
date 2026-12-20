module
public import FormalProof4FHE.TFHE.PBSFringeRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {ρ α β : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Fintype β]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (R : RingTape) (x x' : Space) (s w : Finset Op)

def source (P : RingTape → Space → Prop) :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (J : Cell → RingTape → σ → Space),
    Seam.offers v b J ∧ (∀ i, Narrow.Quality (J i)) ∧ P = heavy J (t+3)

omit [Nonempty ρ] in
theorem exist_source (h : Seam.ready v b) :
    ∃ P, source v b t P := by
  obtain ⟨σ,fi,ne,J,hj,_,hk⟩ := h
  exact ⟨_,σ,fi,ne,J,hj,hk,rfl⟩

open scoped Classical in
def thick := if h : Seam.ready v b then (exist_source v b t h).choose else fun _ _ => False

omit [Nonempty ρ] in
theorem chosen (h : Seam.ready v b) :
    source v b t (thick v b t) := by
  rw [thick,dite_eq_left h]
  exact (exist_source v b t h).choose_spec


theorem normal (h : Seam.ready v b) :
    (𝔼 R, 𝔼 z, flag (v.ok R z b ∧ thick v b t R (v.get R z b))) ≤ 2^21/2^t := by
  obtain ⟨σ,_,_,J,hj,hk,he⟩ := chosen v b t h
  rw [he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (Narrow.unusual J (t+3) hk)
    (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_)
  case refine_2 => rw [pow_add];exact le_of_eq (by ring)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun R _ => ?_
  refine (hj R (fun _ y => heavy J (t+3) R y) (fun _ _ _ _ h => h)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.expect_le Finset.univ_nonempty fun z _ => ?_
  exact Finset.expect_le_expect fun _ _ => monoFlag And.right
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

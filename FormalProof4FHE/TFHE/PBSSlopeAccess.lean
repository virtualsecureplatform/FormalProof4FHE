module
public import FormalProof4FHE.TFHE.PBSSlopeInside
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {ρ β : Type} [Fintype ρ] [Nonempty ρ] [Fintype β]
  (v : Exposure.Trace ρ) (b t : ℕ)

def valid (A : RingTape → Space → Prop) :=
  (𝔼 R, 𝔼 z, flag (v.ok R z b ∧ A R (v.get R z b))) ≤ 2^39/2^t ∧
    ∀ (R : RingTape) (P : ρ → Space → Prop) (x x' : Space),
      (∀ z z' y, (∀ j < b, v.get R z j = v.get R z' j) → P z y → P z' y) →
      (∀ z y w, P z y → P z w → rect x x' y w) →
      (𝔼 z, flag (v.ok R z b ∧ ¬A R (v.get R z b) ∧ P z (v.get R z b))) ≤
        2^(t+1) * allowance x x'

theorem usable (G : Cell → RingTape → β → Space) (hg : Supplies v b G) :
    valid v b t (heavy G t) := by
  constructor
  · refine le_trans ?_ (unusual G t hg.1)
    refine Finset.expect_le_expect fun R _ => ?_
    refine (hg.2 R (fun _ y => heavy G t R y) (fun _ _ _ _ h => h)).trans ?_
    refine Finset.sum_le_sum fun i _ => Finset.expect_le Finset.univ_nonempty fun z _ => ?_
    exact Finset.expect_le_expect fun _ _ => monoFlag And.right
  intro R P x x' hp hr
  let Q := fun z y => ¬heavy G t R y ∧ P z y
  refine (hg.2 R Q (fun z z' y hz h => ⟨h.1,hp z z' y hz h.2⟩)).trans ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ => ?_
  refine le_trans ?_ ((truncate G t R (P z)).trans
    (mul_le_mul_of_nonneg_left (fixed x x' (P z) (hr z)) (by positivity)))
  exact Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun _ _ => monoFlag And.right

theorem supplied (h : Available v b) :
    ∃ A, valid v b t A := by
  obtain ⟨β,_,_,G,hg⟩ := h
  exact ⟨_,usable v b t G hg⟩

open scoped Classical in
def excluded :=
  if h : Available v b then (supplied v b t h).choose else fun _ _ => False

theorem qualified (h : Available v b) :
    valid v b t (excluded v b t) := by
  rw [excluded,dite_eq_left h]
  exact (supplied v b t h).choose_spec
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

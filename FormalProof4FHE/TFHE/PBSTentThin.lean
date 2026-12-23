module
public import FormalProof4FHE.TFHE.PBSTentNorm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy unusual truncate)
variable {ρ β : Type} [Fintype ρ] [Nonempty ρ] [Fintype β]
  (v : Exposure.Trace ρ) (b t : ℕ)

def GoodCut (A : RingTape → Space → Prop) :=
  (𝔼 R, 𝔼 z, flag (v.ok R z b ∧ A R (v.get R z b))) ≤ 2^39/2^t ∧
    ∀ (R : RingTape) (P : ρ → Space → Prop) (x x' : Space),
      (∀ z z' y, (∀ j < b, v.get R z j = v.get R z' j) → P z y → P z' y) →
      (∀ z y w, P z y → P z w → rect x x' y w) →
      (𝔼 z, flag (v.ok R z b ∧ ¬A R (v.get R z b) ∧ P z (v.get R z b))) ≤
        2^(t+1) * Tent.allowance x x'

theorem usable (G : Cell → RingTape → β → Space) (hg : Supplies v b G) :
    GoodCut v b t (heavy G t) := by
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
    (mul_le_mul_of_nonneg_left (Tent.fixed x x' (P z) (hr z)) (by positivity)))
  exact Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun _ _ => monoFlag And.right

theorem hasCut (h : Available v b) :
    ∃ A, GoodCut v b t A := by
  obtain ⟨β,_,_,G,hg⟩ := h
  exact ⟨_,usable v b t G hg⟩

open scoped Classical in
def thick :=
  if h : Available v b then (hasCut v b t h).choose else fun _ _ => False

theorem normal (h : Available v b) :
    GoodCut v b t (thick v b t) := by
  rw [thick,dite_eq_left h]
  exact (hasCut v b t h).choose_spec
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

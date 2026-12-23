module
public import FormalProof4FHE.TFHE.PBSParityWalkPattern
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (k : Tuple n) (I : Finset (Fin n))
set_option exponentiation.threshold 18000

def small (n b : ℕ) := (Finset.univ : Finset (Fin n)).powerset.filter fun I => I.card ≤ b
def tails (n b : ℕ) := small n b ∪ (small n b).image (fun I => Iᶜ)
def menu (n b : ℕ) := ((tails n b).image pattern).filter repeated

theorem listed (b : ℕ) (h : I.card ≤ b ∨ n-I.card ≤ b) (hl : 11 ≤ I.card) :
    pattern I ∈ menu n b := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I,?_,rfl⟩,(many I).mpr hl⟩
  rcases h with h|h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨Iᶜ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      by rwa [Finset.card_compl,Fintype.card_fin]⟩,compl_compl I⟩)

theorem allowance (n b : ℕ) :
    (menu n b).card ≤ 2*(small n b).card := by
  rw [two_mul]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)))
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
